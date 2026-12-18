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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C042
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
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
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
# A126302: a(n) = Sum of peak heights of the n-th Dyck-path encoded by A014486(n).

The programs for A126302, there is no canonical definition to state claims against.
-/

/-! ## A126302.P9620643292933562217

`A196048(A127301(n))`
-/

namespace A126302.P9620643292933562217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196048 (A127301 n).toNat

end

end A126302.P9620643292933562217

/-! ## A126302.P14003539918072773878

`A064097(A127301(n)%A050414(3*n+4))`
-/

namespace A126302.P14003539918072773878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064097 (Int.tmod (A127301 n) (A050414 (3 * n + 4))).toNat

end

end A126302.P14003539918072773878

/-! ## A126302.P2972142709704039846

`A003434(A290822(n+1)%A258616(n+3))`
-/

namespace A126302.P2972142709704039846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003434 (Int.tmod (A290822 (n + 1)) (A258616 (n + 3))).toNat

end

end A126302.P2972142709704039846

/-!
# A126303: a(n) = number of nodes with odd distance to the root in the n-th plane general tree encoded by A014486(n). Both internal and terminal nodes (leaves) are counted.

The programs for A126303, there is no canonical definition to state claims against.
-/

/-! ## A126303.P16435401802422530725

`∑{digits}[A085185(n), floor(#/2)]`
-/

namespace A126303.P16435401802422530725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085185 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => ⌊(x : ℚ) / 2⌋).sum

end

end A126303.P16435401802422530725

/-! ## A126303.P13181804693713530762

`round(log(log(2*(2*n+1)²))²)-(A126305(n)-1)`
-/

namespace A126303.P13181804693713530762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (Real.log (2 * (2 * n + 1) ^ 2 : ℝ)) ^ 2) - (A126305 n - 1)

end

end A126303.P13181804693713530762

/-! ## A126303.P13513628407629612888

`A057514(A057117(n))`
-/

namespace A126303.P13513628407629612888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057514 (A057117 n).toNat

end

end A126303.P13513628407629612888

/-! ## A126303.P8367618432124462116

`A139352(A014486(n))`
-/

namespace A126303.P8367618432124462116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139352 (A014486 n).toNat

end

end A126303.P8367618432124462116

/-! ## A126303.P3682142753332389357

`A139351(A057520(n))`
-/

namespace A126303.P3682142753332389357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139351 (A057520 n).toNat

end

end A126303.P3682142753332389357

/-! ## A126303.P14781140055716707146

`A072643(n)-A126304(n)`
-/

namespace A126303.P14781140055716707146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072643 n - A126304 n

end

end A126303.P14781140055716707146

/-! ## A126303.P17739581335952092938

`dr(A063171(n)-A126304(n))`
-/

namespace A126303.P17739581335952092938
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A063171 n - A126304 n)

end

end A126303.P17739581335952092938

/-! ## A126303.P17473846065932112065

`A358551(n+1)-A126305(n)`
-/

namespace A126303.P17473846065932112065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358551 (n + 1) - A126305 n

end

end A126303.P17473846065932112065

/-! ## A126303.P2987402516211227360

`A126306(A122237(n))`
-/

namespace A126303.P2987402516211227360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126306 (A122237 n).toNat

end

end A126303.P2987402516211227360

/-!
# A126304: a(n) = number of nodes with nonzero even distance to the root in the n-th plane general tree encoded by A014486(n).

The programs for A126304, there is no canonical definition to state claims against.
-/

/-! ## A126304.P10818745947516228028

`A126305(n)-1`
-/

namespace A126304.P10818745947516228028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126305 n - 1

end

end A126304.P10818745947516228028

/-! ## A126304.P5494729234487861903

`∑{digits}[A085185(n), #%2]`
-/

namespace A126304.P5494729234487861903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085185 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x % 2).sum

end

end A126304.P5494729234487861903

/-! ## A126304.P5459526612037475981

`A139351(A014486(n))`
-/

namespace A126304.P5459526612037475981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139351 (A014486 n).toNat

end

end A126304.P5459526612037475981

/-! ## A126304.P9564211477932302055

`A126306(A057117(n))`
-/

namespace A126304.P9564211477932302055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126306 (A057117 n).toNat

end

end A126304.P9564211477932302055

/-! ## A126304.P11163089635252485309

`A139352(A057520(n))`
-/

namespace A126304.P11163089635252485309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139352 (A057520 n).toNat

end

end A126304.P11163089635252485309

/-! ## A126304.P764923818239707658

`A127284(A074684(n))`
-/

namespace A126304.P764923818239707658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127284 (A074684 n).toNat

end

end A126304.P764923818239707658

/-! ## A126304.P16110584758091942425

`A072643(n)-A126303(n)`
-/

namespace A126304.P16110584758091942425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072643 n - A126303 n

end

end A126304.P16110584758091942425

/-! ## A126304.P3784112869666924122

`A070198(n)%A126305(n)`
-/

namespace A126304.P3784112869666924122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A126305 n)

end

end A126304.P3784112869666924122

/-! ## A126304.P14303117251975976858

`A153823(n)%A126305(n)`
-/

namespace A126304.P14303117251975976858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A153823 n) (A126305 n)

end

end A126304.P14303117251975976858

/-! ## A126304.P3836559858196640471

`A196305(n)%A126305(n)`
-/

namespace A126304.P3836559858196640471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A196305 n) (A126305 n)

end

end A126304.P3836559858196640471

/-! ## A126304.P11538694851731556614

`A198277(n)%A126305(n)`
-/

namespace A126304.P11538694851731556614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A198277 n) (A126305 n)

end

end A126304.P11538694851731556614

/-! ## A126304.P2968918602789050309

`A200748(n)%A126305(n)`
-/

namespace A126304.P2968918602789050309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A200748 n) (A126305 n)

end

end A126304.P2968918602789050309

/-! ## A126304.P5725407389425927051

`A005385(n+1)%A126305(n)`
-/

namespace A126304.P5725407389425927051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005385 (n + 1)) (A126305 n)

end

end A126304.P5725407389425927051

/-! ## A126304.P6289370768277913906

`A030494(n+1)%A126305(n)`
-/

namespace A126304.P6289370768277913906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030494 (n + 1)) (A126305 n)

end

end A126304.P6289370768277913906

/-! ## A126304.P3514302254126508470

`A037074(n+1)%A126305(n)`
-/

namespace A126304.P3514302254126508470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037074 (n + 1)) (A126305 n)

end

end A126304.P3514302254126508470

/-! ## A126304.P2140165282204698529

`A044494(n+1)%A126305(n)`
-/

namespace A126304.P2140165282204698529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A044494 (n + 1)) (A126305 n)

end

end A126304.P2140165282204698529

/-! ## A126304.P8986691854347461297

`A058197(n+1)%A126305(n)`
-/

namespace A126304.P8986691854347461297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A058197 (n + 1)) (A126305 n)

end

end A126304.P8986691854347461297

/-! ## A126304.P13149567705146595617

`A072828(n+1)%A126305(n)`
-/

namespace A126304.P13149567705146595617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A126305 n)

end

end A126304.P13149567705146595617

/-! ## A126304.P84099158397413682

`A079782(n+1)%A126305(n)`
-/

namespace A126304.P84099158397413682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A126305 n)

end

end A126304.P84099158397413682

/-! ## A126304.P934760195517536271

`A083685(n+1)%A126305(n)`
-/

namespace A126304.P934760195517536271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A126305 n)

end

end A126304.P934760195517536271

/-!
# A126305: a(n) = number of nodes with even distance to the root in the n-th plane general tree encoded by A014486(n). The root node itself is also included.

The programs for A126305, there is no canonical definition to state claims against.
-/

/-! ## A126305.P13950133922512143182

`1+A126304(n)`
-/

namespace A126305.P13950133922512143182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A126304 n

end

end A126305.P13950133922512143182

/-! ## A126305.P17363049100203161047

`∑{digits}[A085185(n), #%2]+1`
-/

namespace A126305.P17363049100203161047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085185 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x % 2).sum + 1

end

end A126305.P17363049100203161047

/-! ## A126305.P5517742191371949218

`A139351(A014486(n)+1)`
-/

namespace A126305.P5517742191371949218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139351 (A014486 n + 1).toNat

end

end A126305.P5517742191371949218

/-! ## A126305.P11772291756145333626

`A126306(A057117(n))+1`
-/

namespace A126305.P11772291756145333626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126306 (A057117 n).toNat + 1

end

end A126305.P11772291756145333626

/-! ## A126305.P14530201770876404600

`A139352(A057520(n))+1`
-/

namespace A126305.P14530201770876404600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139352 (A057520 n).toNat + 1

end

end A126305.P14530201770876404600

/-! ## A126305.P4864823932963499961

`A127284(A074684(n))+1`
-/

namespace A126305.P4864823932963499961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127284 (A074684 n).toNat + 1

end

end A126305.P4864823932963499961

/-! ## A126305.P5833847881909600867

`A139352(A072800(n))+1`
-/

namespace A126305.P5833847881909600867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139352 (A072800 n).toNat + 1

end

end A126305.P5833847881909600867

/-! ## A126305.P16206132815133957880

`A127284(A125982(n))+1`
-/

namespace A126305.P16206132815133957880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127284 (A125982 n).toNat + 1

end

end A126305.P16206132815133957880

/-! ## A126305.P18398629077858949805

`A139352(A194045(n))+1`
-/

namespace A126305.P18398629077858949805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139352 (A194045 n).toNat + 1

end

end A126305.P18398629077858949805

/-! ## A126305.P10962837994627173966

`A139352(2*(A014486(n)+1))`
-/

namespace A126305.P10962837994627173966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139352 (2 * (A014486 n + 1)).toNat

end

end A126305.P10962837994627173966

/-! ## A126305.P14233278040192080581

`A139352(A014486(n)/2)+1`
-/

namespace A126305.P14233278040192080581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139352 (SequenceMachineLib.roundAway ((A014486 n : ℚ) / 2)).toNat + 1

end

end A126305.P14233278040192080581

/-! ## A126305.P2054962171613011301

`A072643(n)+1-A126303(n)`
-/

namespace A126305.P2054962171613011301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072643 n + (1 - A126303 n)

end

end A126305.P2054962171613011301

/-! ## A126305.P14153306234490447358

`A358551(n+1)-A126303(n)`
-/

namespace A126305.P14153306234490447358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358551 (n + 1) - A126303 n

end

end A126305.P14153306234490447358

/-! ## A126305.P8697384891343457702

`∑{digits}[A085185(n)+1, A000035(#)]`
-/

namespace A126305.P8697384891343457702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085185 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000035 x).sum

end

end A126305.P8697384891343457702

/-!
# A126306: a(n) = number of double-rises (UU-subsequences) in the n-th Dyck path encoded by A014486(n).

The programs for A126306, there is no canonical definition to state claims against.
-/

/-! ## A126306.P16291477845527983784

`A014081(A014486(n))`
-/

namespace A126306.P16291477845527983784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014081 (A014486 n).toNat

end

end A126306.P16291477845527983784

/-! ## A126306.P13320905426874535492

`A000120(A048735(A014486(n)))`
-/

namespace A126306.P13320905426874535492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A048735 (A014486 n).toNat).toNat

end

end A126306.P13320905426874535492

/-! ## A126306.P17556345318441746939

`A072643(n)-A057514(n)`
-/

namespace A126306.P17556345318441746939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072643 n - A057514 n

end

end A126306.P17556345318441746939

/-! ## A126306.P4950782440319752360

`∑[char[A014137(n)]]-A057514(n)`
-/

namespace A126306.P4950782440319752360
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014137 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A057514 n

end

end A126306.P4950782440319752360

/-! ## A126306.P13683373146550686756

`A127284(A057163(n))`
-/

namespace A126306.P13683373146550686756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127284 (A057163 n).toNat

end

end A126306.P13683373146550686756

/-! ## A126306.P4128311792373048627

`A366388(A127301(n))`
-/

namespace A126306.P4128311792373048627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366388 (A127301 n).toNat

end

end A126306.P4128311792373048627

/-! ## A126306.P2530157697634497533

`A252735(A129593(n))`
-/

namespace A126306.P2530157697634497533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252735 (A129593 n).toNat

end

end A126306.P2530157697634497533

/-! ## A126306.P6184690881036687601

`A275849(A071155(n))`
-/

namespace A126306.P6184690881036687601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275849 (A071155 n).toNat

end

end A126306.P6184690881036687601

/-! ## A126306.P2152414572228385134

`A000120(A014486(n))-A057514(n)`
-/

namespace A126306.P2152414572228385134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A014486 n).toNat - A057514 n

end

end A126306.P2152414572228385134

/-! ## A126306.P10353859369640205178

`A072643(A126309(n))`
-/

namespace A126306.P10353859369640205178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072643 (A126309 n).toNat

end

end A126306.P10353859369640205178

/-! ## A126306.P1234521897550192427

`A126304(n)+A126303(n)-A057514(n)`
-/

namespace A126306.P1234521897550192427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126304 n + A126303 n - A057514 n

end

end A126306.P1234521897550192427

/-!
# A126307: a(n) is the length of the leftmost ascent (i.e., height of the first peak) in the n-th Dyck path encoded by A014486(n).

The programs for A126307, there is no canonical definition to state claims against.
-/

/-! ## A126307.P15691173524911552131

`A090996(A014486(n))`
-/

namespace A126307.P15691173524911552131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090996 (A014486 n).toNat

end

end A126307.P15691173524911552131

/-! ## A126307.P5890971071036974139

`∑{e}[A395051(n), #]`
-/

namespace A126307.P5890971071036974139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395051 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A126307.P5890971071036974139

/-! ## A126307.P18366460105331954395

`val(A072800(n)+1, 2)`
-/

namespace A126307.P18366460105331954395
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A072800 n + 1).toNat 2

end

end A126307.P18366460105331954395

/-! ## A126307.P9431882458257369953

`a(A072771(n))+1` with `a(0)=0`
-/

namespace A126307.P9431882458257369953
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (A072771 n).toNat + 1

end

end A126307.P9431882458257369953

/-! ## A126307.P9369310541483815930

`A057515(A057161(n))`
-/

namespace A126307.P9369310541483815930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057515 (A057161 n).toNat

end

end A126307.P9369310541483815930

/-! ## A126307.P4764532863209547067

`A099563(A059985(n))`
-/

namespace A126307.P4764532863209547067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099563 (A059985 n).toNat

end

end A126307.P4764532863209547067

/-! ## A126307.P17397245509416130155

`A089309(A072800(n))`
-/

namespace A126307.P17397245509416130155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 (A072800 n).toNat

end

end A126307.P17397245509416130155

/-! ## A126307.P765129988720836172

`A236859(A057549(n))`
-/

namespace A126307.P765129988720836172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236859 (A057549 n).toNat

end

end A126307.P765129988720836172

/-! ## A126307.P14834306271998114251

`A001222(A395051(n))`
-/

namespace A126307.P14834306271998114251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A395051 n).toNat

end

end A126307.P14834306271998114251

/-! ## A126307.P14083631140824678843

`A007814(A072800(n)+1)`
-/

namespace A126307.P14083631140824678843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A072800 n + 1).toNat

end

end A126307.P14083631140824678843

/-!
# A126308: Delete '10'-substrings in the binary expansion of n.

The programs for A126308, there is no canonical definition to state claims against.
-/

/-! ## A126308.P6367391040017048102

`A318921(Δ[n²])`
-/

namespace A126308.P6367391040017048102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318921 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A126308.P6367391040017048102

/-! ## A126308.P11215500114270034451

`A318921(8*n+4)/2`
-/

namespace A126308.P11215500114270034451
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A318921 (8 * n + 4) : ℚ) / 2

end

end A126308.P11215500114270034451

/-! ## A126308.P5751517427618782200

`n-A319409(and(n, n+1))`
-/

namespace A126308.P5751517427618782200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A319409 (Nat.land n (n + 1))

end

end A126308.P5751517427618782200

/-! ## A126308.P8319554457677172423

`Δ[n²]-A319409(Δ[n²])`
-/

namespace A126308.P8319554457677172423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A319409 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

end

end A126308.P8319554457677172423

/-! ## A126308.P12313551671217579654

`A319419(32*(2*n+1))/16`
-/

namespace A126308.P12313551671217579654
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A319419 (32 * (2 * n + 1)) : ℚ) / 16

end

end A126308.P12313551671217579654

/-!
# A126309: A014486-index for the Dyck path "compressed" from the n-th Dyck path encoded by A014486(n).

The programs for A126309, there is no canonical definition to state claims against.
-/

/-! ## A126309.P5314331272377644092

`A125985(A126310(A125986(n)))`
-/

namespace A126309.P5314331272377644092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125985 (A126310 (A125986 n).toNat).toNat

end

end A126309.P5314331272377644092

/-! ## A126309.P9881410647943841620

`A126302(A126306(n)^A055177(n+1))`
-/

namespace A126309.P9881410647943841620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126302 (SequenceMachineLib.roundAway ((A126306 n : ℚ) ^ (A055177 (n + 1) : ℤ))).toNat

end

end A126309.P9881410647943841620

/-!
# A126310: A014486-index for the Dyck path "derived" from the n-th Dyck path encoded by A014486(n).

The programs for A126310, there is no canonical definition to state claims against.
-/

/-! ## A126310.P1707506418523545772

`A125986(A126309(A125985(n)))`
-/

namespace A126310.P1707506418523545772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125986 (A126309 (A125985 n).toNat).toNat

end

end A126310.P1707506418523545772

/-! ## A126310.P6608671708628922719

`A127284(n)+A055641(A017914(n))`
-/

namespace A126310.P6608671708628922719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127284 n + A055641 (A017914 n).toNat

end

end A126310.P6608671708628922719

/-! ## A126310.P11952036589698090232

`A057514(n)-A267683(A200204(n+1))`
-/

namespace A126310.P11952036589698090232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057514 n - A267683 (A200204 (n + 1)).toNat

end

end A126310.P11952036589698090232

/-!
# A126312: Fixed points of permutation A071661/A071662.

The programs for A126312, there is no canonical definition to state claims against.
-/

/-! ## A126312.P1236486731334065458

`∩[A061856(n), A243490(n)]`
-/

namespace A126312.P1236486731334065458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061856 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243490 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126312.P1236486731334065458

/-! ## A126312.P8823187930736953216

`eq[n, A057506(A057506(n))]`
-/

namespace A126312.P8823187930736953216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057506 (A057506 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A126312.P8823187930736953216

/-! ## A126312.P15843846387754985225

`eq[n, A071661(n)]`
-/

namespace A126312.P15843846387754985225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071661 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A126312.P15843846387754985225

/-! ## A126312.P17785872993294546888

`eq[n, A071662(n)]`
-/

namespace A126312.P17785872993294546888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071662 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A126312.P17785872993294546888

/-! ## A126312.P12083513193951699129

`eq[A057505(n), A057506(n)]`
-/

namespace A126312.P12083513193951699129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057505 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057506 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A126312.P12083513193951699129

/-!
# A126313: Signature-permutation of a Catalan automorphism: composition of A069772 and A125976.

The programs for A126313, there is no canonical definition to state claims against.
-/

/-! ## A126313.P11765125001450587501

`A126315(A057164(n))`
-/

namespace A126313.P11765125001450587501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126315 (A057164 n).toNat

end

end A126313.P11765125001450587501

/-! ## A126313.P8351634840820170374

`A069772(A125976(n))`
-/

namespace A126313.P8351634840820170374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069772 (A125976 n).toNat

end

end A126313.P8351634840820170374

/-! ## A126313.P15240047111538668916

`A069771(A069772(A126315(n)))`
-/

namespace A126313.P15240047111538668916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069771 (A069772 (A126315 n).toNat).toNat

end

end A126313.P15240047111538668916

/-! ## A126313.P16367487209410333640

`A069771(A125979(n))`
-/

namespace A126313.P16367487209410333640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069771 (A125979 n).toNat

end

end A126313.P16367487209410333640

/-! ## A126313.P4344127045775421899

`A126290(A069772(n))`
-/

namespace A126313.P4344127045775421899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126290 (A069772 n).toNat

end

end A126313.P4344127045775421899

/-! ## A126313.P17461622753529269978

`A057164(A126290(A069771(n)))`
-/

namespace A126313.P17461622753529269978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057164 (A126290 (A069771 n).toNat).toNat

end

end A126313.P17461622753529269978

/-! ## A126313.P13181633965602607464

`A126314(A126315(A126315(A126315(A126316(n)))))`
-/

namespace A126313.P13181633965602607464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126314 (A126315 (A126315 (A126315 (A126316 n).toNat).toNat).toNat).toNat

end

end A126313.P13181633965602607464

/-! ## A126313.P14585683431680568328

`fo[A126314(n)]`
-/

namespace A126313.P14585683431680568328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126314 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A126313.P14585683431680568328

/-!
# A126314: Signature-permutation of a Catalan automorphism: composition of A125976 and A069772.

The programs for A126314, there is no canonical definition to state claims against.
-/

/-! ## A126314.P13622245741650158690

`fo[A126313(n)]`
-/

namespace A126314.P13622245741650158690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126313 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A126314.P13622245741650158690

/-! ## A126314.P13070932162838934842

`A057164(A126316(n))`
-/

namespace A126314.P13070932162838934842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057164 (A126316 n).toNat

end

end A126314.P13070932162838934842

/-! ## A126314.P8721667655620207923

`A125976(A069772(n))`
-/

namespace A126314.P8721667655620207923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125976 (A069772 n).toNat

end

end A126314.P8721667655620207923

/-! ## A126314.P2979648115843188553

`A069772(A126290(n))`
-/

namespace A126314.P2979648115843188553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069772 (A126290 n).toNat

end

end A126314.P2979648115843188553

/-! ## A126314.P9864531536191906221

`A069771(A126313(A069771(n)))`
-/

namespace A126314.P9864531536191906221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069771 (A126313 (A069771 n).toNat).toNat

end

end A126314.P9864531536191906221

/-! ## A126314.P17752873089940818817

`A057163(A125977(A126313(A057163(A125977(n)))))`
-/

namespace A126314.P17752873089940818817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057163 (A125977 (A126313 (A057163 (A125977 n).toNat).toNat).toNat).toNat

end

end A126314.P17752873089940818817

/-! ## A126314.P203127558286241261

`A126316(A057164(n))`
-/

namespace A126314.P203127558286241261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126316 (A057164 n).toNat

end

end A126314.P203127558286241261

/-! ## A126314.P3372250272325773961

`A125979(A126315(A125976(n)))`
-/

namespace A126314.P3372250272325773961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125979 (A126315 (A125976 n).toNat).toNat

end

end A126314.P3372250272325773961

/-! ## A126314.P9384972143741557853

`A126290(A126313(A126290(A069766(A069766(n)))))`
-/

namespace A126314.P9384972143741557853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126290 (A126313 (A126290 (A069766 (A069766 n).toNat).toNat).toNat).toNat

end

end A126314.P9384972143741557853

/-!
# A126315: Signature-permutation of a Catalan automorphism: composition of A069771 and A125976.

The programs for A126315, there is no canonical definition to state claims against.
-/

/-! ## A126315.P11737757731615946373

`A126313(A057164(n))`
-/

namespace A126315.P11737757731615946373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126313 (A057164 n).toNat

end

end A126315.P11737757731615946373

/-! ## A126315.P1792103412464664050

`A069771(A125976(n))`
-/

namespace A126315.P1792103412464664050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069771 (A125976 n).toNat

end

end A126315.P1792103412464664050

/-! ## A126315.P15026096782451223219

`A069888(A057501(A126313(n)))`
-/

namespace A126315.P15026096782451223219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069888 (A057501 (A126313 n).toNat).toNat

end

end A126315.P15026096782451223219

/-! ## A126315.P15581568259143317208

`A069772(A125979(n))`
-/

namespace A126315.P15581568259143317208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069772 (A125979 n).toNat

end

end A126315.P15581568259143317208

/-! ## A126315.P6109332227236437332

`A057164(A126290(A069772(n)))`
-/

namespace A126315.P6109332227236437332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057164 (A126290 (A069772 n).toNat).toNat

end

end A126315.P6109332227236437332

/-! ## A126315.P11121065715733662745

`A126290(A069771(n))`
-/

namespace A126315.P11121065715733662745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126290 (A069771 n).toNat

end

end A126315.P11121065715733662745

/-! ## A126315.P13718724940551844748

`fo[A126316(n)]`
-/

namespace A126315.P13718724940551844748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126316 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A126315.P13718724940551844748

/-! ## A126315.P12432531943207427110

`A125976(A126316(A057163(A125977(n))))`
-/

namespace A126315.P12432531943207427110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125976 (A126316 (A057163 (A125977 n).toNat).toNat).toNat

end

end A126315.P12432531943207427110

/-! ## A126315.P12354111104332888014

`A126316(A126290(A125976(A126290(A126290(n)))))`
-/

namespace A126315.P12354111104332888014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126316 (A126290 (A125976 (A126290 (A126290 n).toNat).toNat).toNat).toNat

end

end A126315.P12354111104332888014

/-!
# A126316: Signature-permutation of a Catalan automorphism: composition of A125976 and A069771.

The programs for A126316, there is no canonical definition to state claims against.
-/

/-! ## A126316.P10603358071842392120

`fo[A126315(n)]`
-/

namespace A126316.P10603358071842392120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126315 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A126316.P10603358071842392120

/-! ## A126316.P6749304531487752891

`A057164(A126314(n))`
-/

namespace A126316.P6749304531487752891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057164 (A126314 n).toNat

end

end A126316.P6749304531487752891

/-! ## A126316.P6305434056711672745

`A125976(A069771(n))`
-/

namespace A126316.P6305434056711672745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125976 (A069771 n).toNat

end

end A126316.P6305434056711672745

/-! ## A126316.P16817078486712118882

`A125979(A069772(n))`
-/

namespace A126316.P16817078486712118882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125979 (A069772 n).toNat

end

end A126316.P16817078486712118882

/-! ## A126316.P18260542825560241766

`A069771(A126290(n))`
-/

namespace A126316.P18260542825560241766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069771 (A126290 n).toNat

end

end A126316.P18260542825560241766

/-! ## A126316.P5788792086367682518

`A069772(A126315(A126313(A125976(n))))`
-/

namespace A126316.P5788792086367682518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069772 (A126315 (A126313 (A125976 n).toNat).toNat).toNat

end

end A126316.P5788792086367682518

/-! ## A126316.P5070638930522182419

`A126314(A057164(n))`
-/

namespace A126316.P5070638930522182419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126314 (A057164 n).toNat

end

end A126316.P5070638930522182419

/-!
# A126317: Number of cycles in range [A014137(n-1)..A014138(n-1)] of permutation A125977/A125978.

The programs for A126317, there is no canonical definition to state claims against.
-/

/-! ## A126317.P15449096890525966293

`A296659(A000024(n))+A290447(n+1)`
-/

namespace A126317.P15449096890525966293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296659 (A000024 n).toNat + A290447 (n + 1)

end

end A126317.P15449096890525966293

/-! ## A126317.P3012557930535890231

`abs(A216960(2*n+3)-A093371(A014491(3^n+1)+n))`
-/

namespace A126317.P3012557930535890231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A216960 (2 * n + 3) - A093371 (A014491 (3 ^ n + 1) + (n : ℤ)).toNat|

end

end A126317.P3012557930535890231

/-!
# A126320: Signature-permutation of a self-inverse Catalan automorphism: A057163 conjugated by A057164.

The programs for A126320, there is no canonical definition to state claims against.
-/

/-! ## A126320.P11932850901481363287

`A057505(A057164(n))`
-/

namespace A126320.P11932850901481363287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057505 (A057164 n).toNat

end

end A126320.P11932850901481363287

/-! ## A126320.P6715207027733100535

`A057164(A057506(n))`
-/

namespace A126320.P6715207027733100535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057164 (A057506 n).toNat

end

end A126320.P6715207027733100535

/-! ## A126320.P13486642318691407292

`A071661(A057163(n))`
-/

namespace A126320.P13486642318691407292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071661 (A057163 n).toNat

end

end A126320.P13486642318691407292

/-! ## A126320.P1279305104991998084

`A057163(A071662(n))`
-/

namespace A126320.P1279305104991998084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057163 (A071662 n).toNat

end

end A126320.P1279305104991998084

/-! ## A126320.P9178603285172055633

`A071663(A069787(n))`
-/

namespace A126320.P9178603285172055633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071663 (A069787 n).toNat

end

end A126320.P9178603285172055633

/-! ## A126320.P14013010344989771403

`A069787(A071664(n))`
-/

namespace A126320.P14013010344989771403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069787 (A071664 n).toNat

end

end A126320.P14013010344989771403

/-! ## A126320.P4340340671207318664

`A085161(A085173(n))`
-/

namespace A126320.P4340340671207318664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085161 (A085173 n).toNat

end

end A126320.P4340340671207318664

/-! ## A126320.P6920491161278185179

`A085174(A085161(n))`
-/

namespace A126320.P6920491161278185179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085174 (A085161 n).toNat

end

end A126320.P6920491161278185179

/-! ## A126320.P5327677135316927008

`A085173(A085175(n))`
-/

namespace A126320.P5327677135316927008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085173 (A085175 n).toNat

end

end A126320.P5327677135316927008

/-! ## A126320.P16912630034565752802

`A085175(A085174(n))`
-/

namespace A126320.P16912630034565752802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085175 (A085174 n).toNat

end

end A126320.P16912630034565752802

/-!
# A126322: Number of hex trees with n edges and no branches of length 1.

The programs for A126322, there is no canonical definition to state claims against.
-/

/-! ## A126322.P18435355562513528821

`A126321(∑[n])`
-/

namespace A126322.P18435355562513528821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126321 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A126322.P18435355562513528821

/-! ## A126322.P15369163577492335526

`record[A126321(n)]*A060576(n)`
-/

namespace A126322.P15369163577492335526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126321 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A060576 n

end

end A126322.P15369163577492335526

/-! ## A126322.P14190259576581007186

`record[A126321(n)]%Δ[A126323(n)]`
-/

namespace A126322.P14190259576581007186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126321 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126323 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (f2 (n + 1) - f2 n)

end

end A126322.P14190259576581007186

/-!
# A126323: Number of branches of length 1 in all hex trees with n edges.

The programs for A126323, there is no canonical definition to state claims against.
-/

/-! ## A126323.P10577780034731108944

`∑{#}[n, #*A126321(C(n+1, 2)+#)]`
-/

namespace A126323.P10577780034731108944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k : ℤ) * A126321 (Nat.choose (n + 1) 2 + k)

end

end A126323.P10577780034731108944

/-! ## A126323.P5588766823289166834

`A004525(n)*A124459(A000135(n+1))`
-/

namespace A126323.P5588766823289166834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 n * A124459 (A000135 (n + 1)).toNat

end

end A126323.P5588766823289166834

/-!
# A126324: a(2n) = Cat(n), a(2n+1) = 3*Cat(n), where Cat(n) = binomial(2n,n)/(n+1) are the Catalan numbers (A000108).

The programs for A126324, the canonical program `A126324.P3611906249858251984` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126324 has offset 0).

The definition of A126324 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 345 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126324.P7272287526853324251

`A126321(C(n+1, 2)+n)`
-/

namespace A126324.P7272287526853324251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126321 (Nat.choose (n + 1) 2 + n)

end

end A126324.P7272287526853324251

namespace A126324

/-- `A126321(C(n+1, 2)+n)` -/
def P7272287526853324251.Spec : Prop :=
  ∀ n, P7272287526853324251.a n = A126324 n

end A126324

/-! ## A126324.P11649680074757544187

`3^(n%2)*A000108(floor(n/2))`
-/

namespace A126324.P11649680074757544187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n % 2) : ℤ) * A000108 ⌊(n : ℚ) / 2⌋.toNat

end

end A126324.P11649680074757544187

namespace A126324

/-- `3^(n%2)*A000108(floor(n/2))` -/
def P11649680074757544187.Spec : Prop :=
  ∀ n, P11649680074757544187.a n = A126324 n

end A126324

/-! ## A126324.P8460825845100991488

`gcd(3*A090192(n), A090192(n+1))`
-/

namespace A126324.P8460825845100991488
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (3 * A090192 n) (A090192 (n + 1))

end

end A126324.P8460825845100991488

namespace A126324

/-- `gcd(3*A090192(n), A090192(n+1))` -/
def P8460825845100991488.Spec : Prop :=
  ∀ n, (P8460825845100991488.a n : ℤ) = A126324 n

end A126324

/-! ## A126324.P3611906249858251984

`gcd(3*A097331(n), A097331(n+1))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A126324

/-- `gcd(3*A097331(n), A097331(n+1))` -/
def P3611906249858251984.Spec : Prop :=
  ∀ n, (P3611906249858251984.a n : ℤ) = A126324 n

theorem P3611906249858251984.correct : P3611906249858251984.Spec := by
  intro n
  simp only [A126324]

end A126324

/-! ## A126324.P1610361200522728159

`gcd(3*A105523(n), A105523(n+1))`
-/

namespace A126324.P1610361200522728159
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (3 * A105523 n) (A105523 (n + 1))

end

end A126324.P1610361200522728159

namespace A126324

/-- `gcd(3*A105523(n), A105523(n+1))` -/
def P1610361200522728159.Spec : Prop :=
  ∀ n, (P1610361200522728159.a n : ℤ) = A126324 n

end A126324

/-! ## A126324.P1180650319920245080

`A126120(A004442(n))+A089408(n+1)`
-/

namespace A126324.P1180650319920245080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126120 (A004442 n).toNat + A089408 (n + 1)

end

end A126324.P1180650319920245080

namespace A126324

/-- `A126120(A004442(n))+A089408(n+1)` -/
def P1180650319920245080.Spec : Prop :=
  ∀ n, P1180650319920245080.a n = A126324 n

end A126324

/-! ## A126324.P1839269553359800793

`A089408(n+1)+A097331(n)-A000007(n)`
-/

namespace A126324.P1839269553359800793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089408 (n + 1) + (A097331 n - A000007 n)

end

end A126324.P1839269553359800793

namespace A126324

/-- `A089408(n+1)+A097331(n)-A000007(n)` -/
def P1839269553359800793.Spec : Prop :=
  ∀ n, P1839269553359800793.a n = A126324 n

end A126324

/-! ## A126324.P4641242651342286727

`gcd(3*A063886(n), A050168(n+1))`
-/

namespace A126324.P4641242651342286727
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (3 * A063886 n) (A050168 (n + 1))

end

end A126324.P4641242651342286727

namespace A126324

/-- `gcd(3*A063886(n), A050168(n+1))` -/
def P4641242651342286727.Spec : Prop :=
  ∀ n, (P4641242651342286727.a n : ℤ) = A126324 n

end A126324

/-! ## A126324.P5219818246293748852

`A141811(A117142(n+1))`
-/

namespace A126324.P5219818246293748852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141811 (A117142 (n + 1)).toNat

end

end A126324.P5219818246293748852

namespace A126324

/-- `A141811(A117142(n+1))` -/
def P5219818246293748852.Spec : Prop :=
  ∀ n, P5219818246293748852.a n = A126324 n

end A126324

/-!
# A126325: Triangle read by rows: T(n,k) = binomial(2*n+1, n-k) (1 <= k <= n).

The programs for A126325, the canonical program `A126325.P17287246843163374612` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126325 has offset 1).

The definition of A126325 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(2*(row(n)+1)+1, row(n)+1-(col(n)+1))` (program `A126325.P17287246843163374612`, by `A126325.P17287246843163374612.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A126325.P17287246843163374612

`C(2*(row(n)+1)+1, row(n)+1-(col(n)+1))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126325

/-- `C(2*(row(n)+1)+1, row(n)+1-(col(n)+1))` -/
def P17287246843163374612.Spec : Prop :=
  ∀ n, (P17287246843163374612.a n : ℤ) = A126325 (n + 1)

theorem P17287246843163374612.correct : P17287246843163374612.Spec := by
  intro n
  simp only [A126325, Nat.add_sub_cancel]

end A126325

/-! ## A126325.P7042037435883600941

`C(2*(row(n)+1)+1, row(n)+1-(col(n)+1))*1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A126325.P7042037435883600941
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * (SequenceMachineLib.triRow n + 1) + 1) ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ)).toNat * 1

end

end A126325.P7042037435883600941

namespace A126325

/-- `C(2*(row(n)+1)+1, row(n)+1-(col(n)+1))*1` -/
def P7042037435883600941.Spec : Prop :=
  ∀ n, (P7042037435883600941.a n : ℤ) = A126325 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P7042037435883600941.correct : P7042037435883600941.Spec := by
  intro n
  simp only [A126325, Nat.add_sub_cancel, A126325.P7042037435883600941.a, A126325.P17287246843163374612.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A126325

/-! ## A126325.P5784178458865642924

`A111418(comp[∑[n]])`
-/

namespace A126325.P5784178458865642924
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111418 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A126325.P5784178458865642924

namespace A126325

/-- `A111418(comp[∑[n]])` -/
def P5784178458865642924.Spec : Prop :=
  ∀ n, P5784178458865642924.a n = A126325 (n + 1)

end A126325

/-! ## A126325.P1707860323115498746

`A122366((row(n)+1)²-(n-floor(sqrt(2*n+1)-1/2)))`
-/

namespace A126325.P1707860323115498746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122366 (((SequenceMachineLib.triRow n + 1) ^ 2 : ℤ) - ((n : ℤ) - ⌊Real.sqrt (2 * n + 1 : ℝ) - ((1 : ℚ) / 2 : ℝ)⌋)).toNat

end

end A126325.P1707860323115498746

namespace A126325

/-- `A122366((row(n)+1)²-(n-floor(sqrt(2*n+1)-1/2)))` -/
def P1707860323115498746.Spec : Prop :=
  ∀ n, P1707860323115498746.a n = A126325 (n + 1)

end A126325

/-! ## A126325.P3312003219821599772

`C(A005408(A003056(n)+1), A025581(n))`
-/

namespace A126325.P3312003219821599772
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A005408 (A003056 n + 1).toNat).toNat (A025581 n).toNat

end

end A126325.P3312003219821599772

namespace A126325

/-- `C(A005408(A003056(n)+1), A025581(n))` -/
def P3312003219821599772.Spec : Prop :=
  ∀ n, (P3312003219821599772.a n : ℤ) = A126325 (n + 1)

end A126325

/-! ## A126325.P1593138290363672881

`C(A099375(A127739(n+1)), A025581(n))`
-/

namespace A126325.P1593138290363672881
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A099375 (A127739 (n + 1)).toNat).toNat (A025581 n).toNat

end

end A126325.P1593138290363672881

namespace A126325

/-- `C(A099375(A127739(n+1)), A025581(n))` -/
def P1593138290363672881.Spec : Prop :=
  ∀ n, (P1593138290363672881.a n : ℤ) = A126325 (n + 1)

end A126325

/-! ## A126325.P15419884153156215090

`A014413(A063657(n+1)+1)`
-/

namespace A126325.P15419884153156215090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014413 (A063657 (n + 1) + 1).toNat

end

end A126325.P15419884153156215090

namespace A126325

/-- `A014413(A063657(n+1)+1)` -/
def P15419884153156215090.Spec : Prop :=
  ∀ n, P15419884153156215090.a n = A126325 (n + 1)

end A126325

/-! ## A126325.P11921980299377719833

`A008311(A189151(n+1))`
-/

namespace A126325.P11921980299377719833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008311 (A189151 (n + 1)).toNat

end

end A126325.P11921980299377719833

namespace A126325

/-- `A008311(A189151(n+1))` -/
def P11921980299377719833.Spec : Prop :=
  ∀ n, P11921980299377719833.a n = A126325 (n + 1)

end A126325

/-! ## A126325.P14505940532218575492

`A117178(A185871(n+1))`
-/

namespace A126325.P14505940532218575492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117178 (A185871 (n + 1)).toNat

end

end A126325.P14505940532218575492

namespace A126325

/-- `A117178(A185871(n+1))` -/
def P14505940532218575492.Spec : Prop :=
  ∀ n, P14505940532218575492.a n = A126325 (n + 1)

end A126325

/-! ## A126325.P3774646303200652173

`A077228(A292565(n+1))`
-/

namespace A126325.P3774646303200652173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077228 (A292565 (n + 1)).toNat

end

end A126325.P3774646303200652173

namespace A126325

/-- `A077228(A292565(n+1))` -/
def P3774646303200652173.Spec : Prop :=
  ∀ n, P3774646303200652173.a n = A126325 (n + 1)

end A126325

/-! ## A126325.P6836021381935641968

`A007318(lt[A056011(n+1), n])`
-/

namespace A126325.P6836021381935641968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056011 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A126325.P6836021381935641968

namespace A126325

/-- `A007318(lt[A056011(n+1), n])` -/
def P6836021381935641968.Spec : Prop :=
  ∀ n, P6836021381935641968.a n = A126325 (n + 1)

end A126325

/-!
# A126326: a(1) = 1; for n>1, a(n) = smallest number which is not a sum or product or power of any subset of the numbers a(1) to a(n-1).

The programs for A126326, the canonical program `A126326.P2050769861611594527` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126326 has offset 1).

The definition of A126326 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 408 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126326.P2050769861611594527

`ogf((1+2x+3x^2+5x^3-x^4+5x^5-9x^6-2x^7+6x^8-10x^9+166x^10-114x^11+184x^12-472x^13+26x^14+210x^15)/(1-2x^2-4x^4+2x^6))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126326

/-- `ogf((1+2x+3x^2+5x^3-x^4+5x^5-9x^6-2x^7+6x^8-10x^9+166x^10-114x^11+184x^12-472x^13+26x^14+210x^15)/(1-2x^2-4x^4+2x^6))` -/
def P2050769861611594527.Spec : Prop :=
  ∀ n, P2050769861611594527.a n = A126326 (n + 1)

theorem P2050769861611594527.correct : P2050769861611594527.Spec := by
  intro n
  simp only [A126326, Nat.add_sub_cancel]

end A126326

/-! ## A126326.P6173585022441800825

`A331809(A043315(n+1))`
-/

namespace A126326.P6173585022441800825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331809 (A043315 (n + 1)).toNat

end

end A126326.P6173585022441800825

namespace A126326

/-- `A331809(A043315(n+1))` -/
def P6173585022441800825.Spec : Prop :=
  ∀ n, P6173585022441800825.a n = A126326 (n + 1)

end A126326

/-!
# A126328: Rounded value of n!/(n(n+1)/2); A000142(n)/A000217(n).

The programs for A126328, there is no canonical definition to state claims against.
-/

/-! ## A126328.P7587355897647893267

`A061370(n+1)+char[1]`
-/

namespace A126328.P7587355897647893267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061370 (n + 1) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A126328.P7587355897647893267

/-! ## A126328.P2287227621293237747

`round(2/(2+n)*n!)`
-/

namespace A126328.P2287227621293237747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (2 / (2 + n : ℚ) * (Nat.factorial n : ℚ))

end

end A126328.P2287227621293237747

/-! ## A126328.P8287113314985816977

`round(n!/(n/2+1))`
-/

namespace A126328.P8287113314985816977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.factorial n : ℚ) / ((n : ℚ) / 2 + 1))

end

end A126328.P8287113314985816977

/-! ## A126328.P13109309032348580891

`char[1]+floor(2*n!/(n+2))`
-/

namespace A126328.P13109309032348580891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + ⌊2 * ((Nat.factorial n : ℚ) / (n + 2 : ℚ))⌋

end

end A126328.P13109309032348580891

/-! ## A126328.P14264924464978182648

`round(2/(n+2)*A000142(n))`
-/

namespace A126328.P14264924464978182648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (2 / (n + 2 : ℚ) * (A000142 n : ℚ))

end

end A126328.P14264924464978182648

/-! ## A126328.P7125763651017536091

`floor(((n+1)!+n)/∑[n+1])`
-/

namespace A126328.P7125763651017536091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.factorial (n + 1) + n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)⌋

end

end A126328.P7125763651017536091

/-! ## A126328.P4674340313967290011

`round(record[A047920(n)]/∑[n+1])`
-/

namespace A126328.P4674340313967290011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047920 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ))

end

end A126328.P4674340313967290011

/-!
# A126329: Primes of the form 6p+5 where p is a prime.

The programs for A126329, the canonical program `A126329.P10461060411431134265` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126329 has offset 1).

The definition of A126329 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2919 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126329.P10461060411431134265

`p?[6*A008864(n+1)-1]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A126329

/-- `p?[6*A008864(n+1)-1]` -/
def P10461060411431134265.Spec : Prop :=
  ∀ n, P10461060411431134265.a n = A126329 (n + 1)

theorem P10461060411431134265.correct : P10461060411431134265.Spec := by
  intro n
  simp only [A126329, Nat.add_sub_cancel]

end A126329

/-! ## A126329.P15906614266895596837

`p?[6*A000040(n+1)+5]`
-/

namespace A126329.P15906614266895596837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A000040 (n + 1) + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A126329.P15906614266895596837

namespace A126329

/-- `p?[6*A000040(n+1)+5]` -/
def P15906614266895596837.Spec : Prop :=
  ∀ n, P15906614266895596837.a n = A126329 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15906614266895596837.correct : P15906614266895596837.Spec := by
  intro n
  simp only [A126329, Nat.add_sub_cancel, A126329.P15906614266895596837.f1, A126329.P15906614266895596837.a, A126329.P10461060411431134265.f1, A126329.P10461060411431134265.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A126329

/-! ## A126329.P5347192984039651512

`p?[6*A008578(n+2)+5]`
-/

namespace A126329.P5347192984039651512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A008578 (n + 2) + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A126329.P5347192984039651512

namespace A126329

/-- `p?[6*A008578(n+2)+5]` -/
def P5347192984039651512.Spec : Prop :=
  ∀ n, P5347192984039651512.a n = A126329 (n + 1)

end A126329

/-! ## A126329.P7062688799404348776

`∩[A003627(n+1), A168447(n+1)]`
-/

namespace A126329.P7062688799404348776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003627 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126329.P7062688799404348776

namespace A126329

/-- `∩[A003627(n+1), A168447(n+1)]` -/
def P7062688799404348776.Spec : Prop :=
  ∀ n, (P7062688799404348776.a n : ℤ) = A126329 (n + 1)

end A126329

/-! ## A126329.P13988254563730853753

`∩[A007528(n+1), A168447(n+1)]`
-/

namespace A126329.P13988254563730853753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007528 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126329.P13988254563730853753

namespace A126329

/-- `∩[A007528(n+1), A168447(n+1)]` -/
def P13988254563730853753.Spec : Prop :=
  ∀ n, (P13988254563730853753.a n : ℤ) = A126329 (n + 1)

end A126329

/-! ## A126329.P11431419482202690016

`∩[A045309(n+1), A168447(n+1)]`
-/

namespace A126329.P11431419482202690016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045309 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126329.P11431419482202690016

namespace A126329

/-- `∩[A045309(n+1), A168447(n+1)]` -/
def P11431419482202690016.Spec : Prop :=
  ∀ n, (P11431419482202690016.a n : ℤ) = A126329 (n + 1)

end A126329

/-! ## A126329.P17382207709286263049

`∩[A045410(n+1), A168447(n+1)]`
-/

namespace A126329.P17382207709286263049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045410 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126329.P17382207709286263049

namespace A126329

/-- `∩[A045410(n+1), A168447(n+1)]` -/
def P17382207709286263049.Spec : Prop :=
  ∀ n, (P17382207709286263049.a n : ℤ) = A126329 (n + 1)

end A126329

/-! ## A126329.P2935078924567994834

`∩[A056955(n+1), A168447(n+1)]`
-/

namespace A126329.P2935078924567994834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126329.P2935078924567994834

namespace A126329

/-- `∩[A056955(n+1), A168447(n+1)]` -/
def P2935078924567994834.Spec : Prop :=
  ∀ n, (P2935078924567994834.a n : ℤ) = A126329 (n + 1)

end A126329

/-! ## A126329.P8188790854343507066

`∩[A066501(n+1), A168447(n+1)]`
-/

namespace A126329.P8188790854343507066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066501 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126329.P8188790854343507066

namespace A126329

/-- `∩[A066501(n+1), A168447(n+1)]` -/
def P8188790854343507066.Spec : Prop :=
  ∀ n, (P8188790854343507066.a n : ℤ) = A126329 (n + 1)

end A126329

/-! ## A126329.P15069467352763869033

`∩[A168447(n+1), A259548(n+1)]`
-/

namespace A126329.P15069467352763869033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259548 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126329.P15069467352763869033

namespace A126329

/-- `∩[A168447(n+1), A259548(n+1)]` -/
def P15069467352763869033.Spec : Prop :=
  ∀ n, (P15069467352763869033.a n : ℤ) = A126329 (n + 1)

end A126329

/-! ## A126329.P17543855972113656668

`∩[A082406(n+1), A168447(n+1)]`
-/

namespace A126329.P17543855972113656668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082406 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126329.P17543855972113656668

namespace A126329

/-- `∩[A082406(n+1), A168447(n+1)]` -/
def P17543855972113656668.Spec : Prop :=
  ∀ n, (P17543855972113656668.a n : ℤ) = A126329 (n + 1)

end A126329

/-! ## A126329.P4412721268593671170

`record[A006530(6*A000040(n+1)+5)]`
-/

namespace A126329.P4412721268593671170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (6 * A000040 (n + 1) + 5).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A126329.P4412721268593671170

namespace A126329

/-- `record[A006530(6*A000040(n+1)+5)]` -/
def P4412721268593671170.Spec : Prop :=
  ∀ n, P4412721268593671170.a n = A126329 (n + 1)

end A126329

/-! ## A126329.P6405935171751968235

`∩[A167409(n+1), A168447(n+1)]`
-/

namespace A126329.P6405935171751968235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167409 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126329.P6405935171751968235

namespace A126329

/-- `∩[A167409(n+1), A168447(n+1)]` -/
def P6405935171751968235.Spec : Prop :=
  ∀ n, (P6405935171751968235.a n : ℤ) = A126329 (n + 1)

end A126329

/-! ## A126329.P15135018161344507777

`p?[6*(n+1)-A105700(n)]`
-/

namespace A126329.P15135018161344507777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * (n + 1) : ℤ) - A105700 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A126329.P15135018161344507777

namespace A126329

/-- `p?[6*(n+1)-A105700(n)]` -/
def P15135018161344507777.Spec : Prop :=
  ∀ n, P15135018161344507777.a n = A126329 (n + 1)

end A126329

/-! ## A126329.P854778449828776358

`A016969(A023221(n+1))`
-/

namespace A126329.P854778449828776358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016969 (A023221 (n + 1)).toNat

end

end A126329.P854778449828776358

namespace A126329

/-- `A016969(A023221(n+1))` -/
def P854778449828776358.Spec : Prop :=
  ∀ n, P854778449828776358.a n = A126329 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P854778449828776358.correct : P854778449828776358.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126329] [A126329.P854778449828776358.a, A126329.P10461060411431134265.f1, A126329.P10461060411431134265.a] [A008864, A008864.P9177617808325052279.a, A016969, A016969.P9377817521032485226.a, A023221, A023221.P12133187674117297177.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A126329

/-! ## A126329.P6477850995140926461

`p?[A016969(A000040(n+1))]`
-/

namespace A126329.P6477850995140926461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016969 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A126329.P6477850995140926461

namespace A126329

/-- `p?[A016969(A000040(n+1))]` -/
def P6477850995140926461.Spec : Prop :=
  ∀ n, P6477850995140926461.a n = A126329 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6477850995140926461.correct : P6477850995140926461.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126329] [A126329.P6477850995140926461.f1, A126329.P6477850995140926461.a, A126329.P10461060411431134265.f1, A126329.P10461060411431134265.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A016969, A016969.P9377817521032485226.a]

end A126329

/-! ## A126329.P12622431236316942619

`∩[A168447(n+1), A016969(n)]`
-/

namespace A126329.P12622431236316942619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016969 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126329.P12622431236316942619

namespace A126329

/-- `∩[A168447(n+1), A016969(n)]` -/
def P12622431236316942619.Spec : Prop :=
  ∀ n, (P12622431236316942619.a n : ℤ) = A126329 (n + 1)

end A126329

/-! ## A126329.P14945868200518600500

`p?[A016969(record[A006530(n+2)])]`
-/

namespace A126329.P14945868200518600500
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016969 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A126329.P14945868200518600500

namespace A126329

/-- `p?[A016969(record[A006530(n+2)])]` -/
def P14945868200518600500.Spec : Prop :=
  ∀ n, P14945868200518600500.a n = A126329 (n + 1)

end A126329

/-! ## A126329.P17687328219978476352

`∩[A168447(n+1), A101328(n+2)]`
-/

namespace A126329.P17687328219978476352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101328 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126329.P17687328219978476352

namespace A126329

/-- `∩[A168447(n+1), A101328(n+2)]` -/
def P17687328219978476352.Spec : Prop :=
  ∀ n, (P17687328219978476352.a n : ℤ) = A126329 (n + 1)

end A126329

/-! ## A126329.P15029730778311160143

`∩[A168447(n+1), A277571(n+1)]`
-/

namespace A126329.P15029730778311160143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277571 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126329.P15029730778311160143

namespace A126329

/-- `∩[A168447(n+1), A277571(n+1)]` -/
def P15029730778311160143.Spec : Prop :=
  ∀ n, (P15029730778311160143.a n : ℤ) = A126329 (n + 1)

end A126329

/-!
# A126330: Primes of the form 4p+3 where p is a prime.

The programs for A126330, there is no canonical definition to state claims against.
-/

/-! ## A126330.P12145549127661733847

`1+2*A372113(n+1)`
-/

namespace A126330.P12145549127661733847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A372113 (n + 1)

end

end A126330.P12145549127661733847

/-! ## A126330.P14205874901302906331

`3+4*A023213(n+1)`
-/

namespace A126330.P14205874901302906331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 + 4 * A023213 (n + 1)

end

end A126330.P14205874901302906331

/-! ## A126330.P13420252346112887525

`∩[A075519(n+1), A266233(n+1)]`
-/

namespace A126330.P13420252346112887525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126330.P13420252346112887525

/-! ## A126330.P10693762282060216662

`p?[2*A072055(n+1)+1]`
-/

namespace A126330.P10693762282060216662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A072055 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A126330.P10693762282060216662

/-! ## A126330.P8858348596433868083

`p?[2*A089241(n+1)-1]`
-/

namespace A126330.P8858348596433868083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A089241 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A126330.P8858348596433868083

/-! ## A126330.P9500610141665108376

`p?[2*A100484(n+1)+3]`
-/

namespace A126330.P9500610141665108376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A100484 (n + 1) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A126330.P9500610141665108376

/-! ## A126330.P15275509876492985054

`p?[4*A000040(n+1)+3]`
-/

namespace A126330.P15275509876492985054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000040 (n + 1) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A126330.P15275509876492985054

/-! ## A126330.P955803251079444736

`p?[A001748(n+1)+A052147(n+1)+1]`
-/

namespace A126330.P955803251079444736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001748 (n + 1) + (A052147 (n + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A126330.P955803251079444736

/-! ## A126330.P6479849763761759188

`p?[A001748(n+1)+A008864(n+1)+2]`
-/

namespace A126330.P6479849763761759188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001748 (n + 1) + (A008864 (n + 1) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A126330.P6479849763761759188

/-! ## A126330.P17992185394316899350

`p?[A001750(n+1)+2-A006093(n+1)]`
-/

namespace A126330.P17992185394316899350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001750 (n + 1) + (2 - A006093 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A126330.P17992185394316899350

/-! ## A126330.P6382161163011721784

`p?[A008864(n+1)+A072055(n+1)+A008864(n+1)]`
-/

namespace A126330.P6382161163011721784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) + (A072055 (n + 1) + A008864 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A126330.P6382161163011721784

/-! ## A126330.P9513049731153657471

`p?[2*A033945(n+1)+5]`
-/

namespace A126330.P9513049731153657471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A033945 (n + 1) + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A126330.P9513049731153657471

/-! ## A126330.P11316357923235596192

`4*p?[A095278(n+1)]+3`
-/

namespace A126330.P11316357923235596192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095278 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 3

end

end A126330.P11316357923235596192

/-! ## A126330.P5150132017092892282

`∩[A002145(n+1), A075519(n+1)]`
-/

namespace A126330.P5150132017092892282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075519 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126330.P5150132017092892282

/-! ## A126330.P14620291535832642767

`∩[A045326(n+1), A075519(n+1)]`
-/

namespace A126330.P14620291535832642767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045326 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075519 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126330.P14620291535832642767

/-! ## A126330.P5274985977997516222

`∩[A075519(n+1), A085760(n+1)]`
-/

namespace A126330.P5274985977997516222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126330.P5274985977997516222

/-! ## A126330.P5001459003473799519

`∩[A075519(n+1), A197504(n+1)]`
-/

namespace A126330.P5001459003473799519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197504 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126330.P5001459003473799519

/-! ## A126330.P4572889368859983269

`∩[A075519(n+1), A332555(n+1)]`
-/

namespace A126330.P4572889368859983269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332555 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126330.P4572889368859983269

/-! ## A126330.P2676654813681314130

`∩[A075519(n+1), A292762(n+1)]`
-/

namespace A126330.P2676654813681314130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292762 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126330.P2676654813681314130

/-! ## A126330.P14434024677293099071

`∩[A075519(n+1), A385221(n+1)]`
-/

namespace A126330.P14434024677293099071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126330.P14434024677293099071

/-!
# A126332: Numbers k such that 10k + 13 is prime.

The programs for A126332, the canonical program `A126332.P1973723424677393430` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126332 has offset 1).

The definition of A126332 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126332.P1973723424677393430

`floor(A111225(n+1)/2)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A126332

/-- `floor(A111225(n+1)/2)` -/
def P1973723424677393430.Spec : Prop :=
  ∀ n, P1973723424677393430.a n = A126332 (n + 1)

theorem P1973723424677393430.correct : P1973723424677393430.Spec := by
  intro n
  simp only [A126332, Nat.add_sub_cancel]

end A126332

/-! ## A126332.P18298206840491555072

`A102338(2+n)-1`
-/

namespace A126332.P18298206840491555072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102338 (2 + n) - 1

end

end A126332.P18298206840491555072

namespace A126332

/-- `A102338(2+n)-1` -/
def P18298206840491555072.Spec : Prop :=
  ∀ n, P18298206840491555072.a n = A126332 (n + 1)

end A126332

/-! ## A126332.P9666832169756847676

`A024913(2+n)-2`
-/

namespace A126332.P9666832169756847676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024913 (2 + n) - 2

end

end A126332.P9666832169756847676

namespace A126332

/-- `A024913(2+n)-2` -/
def P9666832169756847676.Spec : Prop :=
  ∀ n, P9666832169756847676.a n = A126332 (n + 1)

end A126332

/-! ## A126332.P15266989832699322496

`A108584(n+2)-11`
-/

namespace A126332.P15266989832699322496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108584 (n + 2) - 11

end

end A126332.P15266989832699322496

namespace A126332

/-- `A108584(n+2)-11` -/
def P15266989832699322496.Spec : Prop :=
  ∀ n, P15266989832699322496.a n = A126332 (n + 1)

end A126332

/-! ## A126332.P14037659109544421208

`A087505(n+2)/2-1`
-/

namespace A126332.P14037659109544421208
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087505 (n + 2) : ℚ) / 2 - 1

end

end A126332.P14037659109544421208

namespace A126332

/-- `A087505(n+2)/2-1` -/
def P14037659109544421208.Spec : Prop :=
  ∀ n, P14037659109544421208.a n = (A126332 (n + 1) : ℚ)

end A126332

/-! ## A126332.P5891277657063931035

`A107304(n+2)/2-2`
-/

namespace A126332.P5891277657063931035
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107304 (n + 2) : ℚ) / 2 - 2

end

end A126332.P5891277657063931035

namespace A126332

/-- `A107304(n+2)/2-2` -/
def P5891277657063931035.Spec : Prop :=
  ∀ n, P5891277657063931035.a n = (A126332 (n + 1) : ℚ)

end A126332

/-! ## A126332.P10718613732853708151

`(A024896(n+2)-3)/2`
-/

namespace A126332.P10718613732853708151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024896 (n + 2) - 3 : ℚ) / 2

end

end A126332.P10718613732853708151

namespace A126332

/-- `(A024896(n+2)-3)/2` -/
def P10718613732853708151.Spec : Prop :=
  ∀ n, P10718613732853708151.a n = (A126332 (n + 1) : ℚ)

end A126332

/-! ## A126332.P8955499658353692257

`A185322(A049508(n+2))-2`
-/

namespace A126332.P8955499658353692257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185322 (A049508 (n + 2)).toNat - 2

end

end A126332.P8955499658353692257

namespace A126332

/-- `A185322(A049508(n+2))-2` -/
def P8955499658353692257.Spec : Prop :=
  ∀ n, P8955499658353692257.a n = A126332 (n + 1)

end A126332

/-! ## A126332.P11538747296295474372

`eq[3, A096915(1+n)]`
-/

namespace A126332.P11538747296295474372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096915 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A126332.P11538747296295474372

namespace A126332

/-- `eq[3, A096915(1+n)]` -/
def P11538747296295474372.Spec : Prop :=
  ∀ n, (P11538747296295474372.a n : ℤ) = A126332 (n + 1)

end A126332

/-! ## A126332.P18039356196910640060

`lt[A096915(n+1), 4]`
-/

namespace A126332.P18039356196910640060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096915 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A126332.P18039356196910640060

namespace A126332

/-- `lt[A096915(n+1), 4]` -/
def P18039356196910640060.Spec : Prop :=
  ∀ n, (P18039356196910640060.a n : ℤ) = A126332 (n + 1)

end A126332

/-! ## A126332.P9604731707153842727

`A004483(A102338(n+2))`
-/

namespace A126332.P9604731707153842727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004483 (A102338 (n + 2)).toNat

end

end A126332.P9604731707153842727

namespace A126332

/-- `A004483(A102338(n+2))` -/
def P9604731707153842727.Spec : Prop :=
  ∀ n, P9604731707153842727.a n = A126332 (n + 1)

end A126332

/-! ## A126332.P16440230166604454418

`eq[1, A001222(10*n+13)]`
-/

namespace A126332.P16440230166604454418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (10 * n + 13)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A126332.P16440230166604454418

namespace A126332

/-- `eq[1, A001222(10*n+13)]` -/
def P16440230166604454418.Spec : Prop :=
  ∀ n, (P16440230166604454418.a n : ℤ) = A126332 (n + 1)

end A126332

/-! ## A126332.P9286814256653668336

`eq[2, A000005(10*n+13)]`
-/

namespace A126332.P9286814256653668336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (10 * n + 13)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A126332.P9286814256653668336

namespace A126332

/-- `eq[2, A000005(10*n+13)]` -/
def P9286814256653668336.Spec : Prop :=
  ∀ n, (P9286814256653668336.a n : ℤ) = A126332 (n + 1)

end A126332

/-! ## A126332.P495228558813013456

`record[n/A001222(10*(n+1)+3)]`
-/

namespace A126332.P495228558813013456
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A001222 (10 * (n + 1) + 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A126332.P495228558813013456

namespace A126332

/-- `record[n/A001222(10*(n+1)+3)]` -/
def P495228558813013456.Spec : Prop :=
  ∀ n, P495228558813013456.a n = (A126332 (n + 1) : ℚ)

end A126332

/-! ## A126332.P18426780174420028882

`A023444(A024913(n+2))`
-/

namespace A126332.P18426780174420028882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A024913 (n + 2)).toNat

end

end A126332.P18426780174420028882

namespace A126332

/-- `A023444(A024913(n+2))` -/
def P18426780174420028882.Spec : Prop :=
  ∀ n, P18426780174420028882.a n = A126332 (n + 1)

end A126332

/-! ## A126332.P3787828701863057705

`lt[2, A020639(A008592(n+1)+3)-n]`
-/

namespace A126332.P3787828701863057705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A008592 (n + 1) + 3).toNat - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A126332.P3787828701863057705

namespace A126332

/-- `lt[2, A020639(A008592(n+1)+3)-n]` -/
def P3787828701863057705.Spec : Prop :=
  ∀ n, (P3787828701863057705.a n : ℤ) = A126332 (n + 1)

end A126332

/-! ## A126332.P11158597924013949888

`lt[A016969(n), A020639(10*n+3)]-1`
-/

namespace A126332.P11158597924013949888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016969 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (10 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < f2 j) n : ℤ) - 1

end

end A126332.P11158597924013949888

namespace A126332

/-- `lt[A016969(n), A020639(10*n+3)]-1` -/
def P11158597924013949888.Spec : Prop :=
  ∀ n, P11158597924013949888.a n = A126332 (n + 1)

end A126332

/-! ## A126332.P15484718418293048685

`A023453(A108584(n+2))`
-/

namespace A126332.P15484718418293048685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023453 (A108584 (n + 2)).toNat

end

end A126332.P15484718418293048685

namespace A126332

/-- `A023453(A108584(n+2))` -/
def P15484718418293048685.Spec : Prop :=
  ∀ n, P15484718418293048685.a n = A126332 (n + 1)

end A126332

/-! ## A126332.P600967656775940413

`A023456(A108854(n+2))`
-/

namespace A126332.P600967656775940413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023456 (A108854 (n + 2)).toNat

end

end A126332.P600967656775940413

namespace A126332

/-- `A023456(A108854(n+2))` -/
def P600967656775940413.Spec : Prop :=
  ∀ n, P600967656775940413.a n = A126332 (n + 1)

end A126332

/-! ## A126332.P8688281512949987852

`A004524(A111225(n+1))`
-/

namespace A126332.P8688281512949987852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A111225 (n + 1)).toNat

end

end A126332.P8688281512949987852

namespace A126332

/-- `A004524(A111225(n+1))` -/
def P8688281512949987852.Spec : Prop :=
  ∀ n, P8688281512949987852.a n = A126332 (n + 1)

end A126332

/-!
# A126333: Ackermann's function A(n,0).

The programs for A126333, there is no canonical definition to state claims against.
-/

/-! ## A126333.P12392947656057533219

`2*(8^n+1)-a(n-2)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=5, a(4)=13`
-/

namespace A126333.P12392947656057533219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 5, 13] fun n a =>
  (2 * (8 ^ n + 1) : ℤ) - a (n - 2)

end

end A126333.P12392947656057533219

/-!
# A126334: Lesser of twin primes (p,q=p+2) such that p*q-p-q and p*q+p+q are primes.

The programs for A126334, there is no canonical definition to state claims against.
-/

/-! ## A126334.P16585233754208520544

`∩[A054799(n+1), A128548(n+1)]`
-/

namespace A126334.P16585233754208520544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128548 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126334.P16585233754208520544

/-! ## A126334.P13081053146635562590

`∩[A128548(n+1), A280590(n+1)]`
-/

namespace A126334.P13081053146635562590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128548 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280590 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126334.P13081053146635562590

/-! ## A126334.P10249815233844724116

`∩[A128548(n+1), A128550(n+1)]`
-/

namespace A126334.P10249815233844724116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128548 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128550 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126334.P10249815233844724116

/-! ## A126334.P4807089089809571766

`∩[A128548(n+1), A128551(n+1)]`
-/

namespace A126334.P4807089089809571766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128548 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128551 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126334.P4807089089809571766

/-! ## A126334.P15922339045572199681

`∩[A128550(n+1), A128551(n+1)]`
-/

namespace A126334.P15922339045572199681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128550 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128551 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126334.P15922339045572199681

/-! ## A126334.P15082746184981161360

`∩[A001838(n+1), A128548(n+1)]`
-/

namespace A126334.P15082746184981161360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128548 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A126334.P15082746184981161360

/-!
# A126335: a(n) = n*(4*n^2+5*n-3)/2.

The programs for A126335, the canonical program `A126335.P1242209479722622000` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126335 has offset 1).

The definition of A126335 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*(4*(n+1)²+5*(n+1)-3)/2` (program `A126335.P10520645972313677138`, by `A126335.P10520645972313677138.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A126335.P15860828918707053959

`ogf((3+11x-2x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A126335.P15860828918707053959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 11, -2] [1, -4, 6, -4, 1] n

end

end A126335.P15860828918707053959

namespace A126335

/-- `ogf((3+11x-2x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P15860828918707053959.Spec : Prop :=
  ∀ n, P15860828918707053959.a n = A126335 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15860828918707053959.correct : P15860828918707053959.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126335, Nat.add_sub_cancel, A126335.P15860828918707053959.a, A126335.P1242209479722622000.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A126335

/-! ## A126335.P10520645972313677138

`(n+1)*(4*(n+1)²+5*(n+1)-3)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A126335.P10520645972313677138
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * ((4 * (n + 1) ^ 2 + 5 * (n + 1) : ℤ) - 3) : ℚ) / 2

end

end A126335.P10520645972313677138

namespace A126335

/-- `(n+1)*(4*(n+1)²+5*(n+1)-3)/2` -/
def P10520645972313677138.Spec : Prop :=
  ∀ n, P10520645972313677138.a n = (A126335 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10520645972313677138.correct : P10520645972313677138.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A126335, Nat.add_sub_cancel, A126335.P10520645972313677138.a, A126335.P1242209479722622000.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A126335, Nat.add_sub_cancel, A126335.P10520645972313677138.a, A126335.P1242209479722622000.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A126335

/-! ## A126335.P1242209479722622000

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=3, a(1)=23, a(2)=72, a(3)=162`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126335

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P1242209479722622000.Spec : Prop :=
  ∀ n, P1242209479722622000.a n = A126335 (n + 1)

theorem P1242209479722622000.correct : P1242209479722622000.Spec := by
  intro n
  simp only [A126335, Nat.add_sub_cancel]

end A126335

/-! ## A126335.P18027763492532400961

`∑[∑[a(n-1)+12]]` with `a(0)=3, a(1)=17`
-/

namespace A126335.P18027763492532400961
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3, 17] fun n f2 =>
  f2 (n - 1) + 12

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126335.P18027763492532400961

namespace A126335

/-- `∑[∑[a(n-1)+12]]` -/
def P18027763492532400961.Spec : Prop :=
  ∀ n, (P18027763492532400961.a n : ℤ) = A126335 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P18027763492532400961.correct : P18027763492532400961.Spec := by
  sequence_tactic Tactics.keepers_merged [A126335] [A126335.P18027763492532400961.f2, A126335.P18027763492532400961.f1, A126335.P18027763492532400961.a, A126335.P1242209479722622000.a] []

end A126335

/-! ## A126335.P2308602705711593829

`Δ[C((n+1)², 2)]-∑[n+3]`
-/

namespace A126335.P2308602705711593829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n + 1) ^ 2) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A126335.P2308602705711593829

namespace A126335

/-- `Δ[C((n+1)², 2)]-∑[n+3]` -/
def P2308602705711593829.Spec : Prop :=
  ∀ n, P2308602705711593829.a n = A126335 (n + 1)

end A126335

/-! ## A126335.P3747310186325939671

`(n+3)*lcm(2*n+1, n+1)-∑[n]`
-/

namespace A126335.P3747310186325939671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 3) * Nat.lcm (2 * n + 1) (n + 1) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A126335.P3747310186325939671

namespace A126335

/-- `(n+3)*lcm(2*n+1, n+1)-∑[n]` -/
def P3747310186325939671.Spec : Prop :=
  ∀ n, P3747310186325939671.a n = A126335 (n + 1)

end A126335

/-! ## A126335.P12712432763870154193

`(2*n+1)*(n+1)*(n+3)-C(n+1, 2)`
-/

namespace A126335.P12712432763870154193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) * ((n + 1) * (n + 3)) : ℤ) - (Nat.choose (n + 1) 2 : ℤ)

end

end A126335.P12712432763870154193

namespace A126335

/-- `(2*n+1)*(n+1)*(n+3)-C(n+1, 2)` -/
def P12712432763870154193.Spec : Prop :=
  ∀ n, P12712432763870154193.a n = A126335 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12712432763870154193.correct : P12712432763870154193.Spec := by
  sequence_tactic Tactics.keepers_merged [A126335] [A126335.P12712432763870154193.a, A126335.P1242209479722622000.a] []

end A126335

/-! ## A126335.P398101151518642668

`A048395(n+1)+∑[n-2]`
-/

namespace A126335.P398101151518642668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048395 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126335.P398101151518642668

namespace A126335

/-- `A048395(n+1)+∑[n-2]` -/
def P398101151518642668.Spec : Prop :=
  ∀ n, P398101151518642668.a n = A126335 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P398101151518642668.correct : P398101151518642668.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126335] [A126335.P398101151518642668.f1, A126335.P398101151518642668.a, A126335.P1242209479722622000.a] [A048395, A048395.P3571630861933578872.a]

end A126335

/-! ## A126335.P1397957038946553593

`∑[(2*n+3)*A016777(n)]`
-/

namespace A126335.P1397957038946553593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 3 : ℤ) * A016777 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126335.P1397957038946553593

namespace A126335

/-- `∑[(2*n+3)*A016777(n)]` -/
def P1397957038946553593.Spec : Prop :=
  ∀ n, P1397957038946553593.a n = A126335 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1397957038946553593.correct : P1397957038946553593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126335] [A126335.P1397957038946553593.f1, A126335.P1397957038946553593.a, A126335.P1242209479722622000.a] [A016777, A016777.P9931792138852554157.a]

end A126335

/-! ## A126335.P15109440714452444654

`A162256(n+1)+(n+1)^3`
-/

namespace A126335.P15109440714452444654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162256 (n + 1) + ((n + 1) ^ 3 : ℤ)

end

end A126335.P15109440714452444654

namespace A126335

/-- `A162256(n+1)+(n+1)^3` -/
def P15109440714452444654.Spec : Prop :=
  ∀ n, P15109440714452444654.a n = A126335 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15109440714452444654.correct : P15109440714452444654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126335] [A126335.P15109440714452444654.a, A126335.P1242209479722622000.a] [A162256, A162256.P11135924603036935486.f1, A162256.P11135924603036935486.a]

end A126335

/-! ## A126335.P12661732551509581739

`A269342(n)-A016061(n)`
-/

namespace A126335.P12661732551509581739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269342 n - A016061 n

end

end A126335.P12661732551509581739

namespace A126335

/-- `A269342(n)-A016061(n)` -/
def P12661732551509581739.Spec : Prop :=
  ∀ n, P12661732551509581739.a n = A126335 (n + 1)

end A126335

/-! ## A126335.P2278688140424843555

`A024394(n+1)-A069778(n)`
-/

namespace A126335.P2278688140424843555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024394 (n + 1) - A069778 n

end

end A126335.P2278688140424843555

namespace A126335

/-- `A024394(n+1)-A069778(n)` -/
def P2278688140424843555.Spec : Prop :=
  ∀ n, P2278688140424843555.a n = A126335 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2278688140424843555.correct : P2278688140424843555.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126335] [A126335.P2278688140424843555.a, A126335.P1242209479722622000.a] [A024394, A024394.P10844495699878849543.a, A069778, A069778.P902300681639061686.a]

end A126335

/-! ## A126335.P458353200743969697

`A142962(n+1)-A064808(n)`
-/

namespace A126335.P458353200743969697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142962 (n + 1) - A064808 n

end

end A126335.P458353200743969697

namespace A126335

/-- `A142962(n+1)-A064808(n)` -/
def P458353200743969697.Spec : Prop :=
  ∀ n, P458353200743969697.a n = A126335 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P458353200743969697.correct : P458353200743969697.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126335] [A126335.P458353200743969697.a, A126335.P1242209479722622000.a] [A064808, A064808.P202906029436536577.a, A142962, A142962.P5533197204044902993.a]

end A126335

/-! ## A126335.P7707311768416122221

`A213823(n+1)-A139757(n)`
-/

namespace A126335.P7707311768416122221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213823 (n + 1) - A139757 n

end

end A126335.P7707311768416122221

namespace A126335

/-- `A213823(n+1)-A139757(n)` -/
def P7707311768416122221.Spec : Prop :=
  ∀ n, P7707311768416122221.a n = A126335 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7707311768416122221.correct : P7707311768416122221.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126335] [A126335.P7707311768416122221.a, A126335.P1242209479722622000.a] [A139757, A139757.P12680836282204562874.a, A213823, A213823.P6952519143968034220.a]

end A126335

/-! ## A126335.P13110507778698468972

`Δ[A000292(n)]+2*A081437(n)`
-/

namespace A126335.P13110507778698468972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2 * A081437 n

end

end A126335.P13110507778698468972

namespace A126335

/-- `Δ[A000292(n)]+2*A081437(n)` -/
def P13110507778698468972.Spec : Prop :=
  ∀ n, P13110507778698468972.a n = A126335 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13110507778698468972.correct : P13110507778698468972.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126335] [A126335.P13110507778698468972.f1, A126335.P13110507778698468972.a, A126335.P1242209479722622000.a] [A000292, A000292.P18322089543142633594.a, A081437, A081437.P14818767288704405254.a]

end A126335

/-! ## A126335.P2829152837858182884

`A290631(n+1)+A069099(n+1)`
-/

namespace A126335.P2829152837858182884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290631 (n + 1) + A069099 (n + 1)

end

end A126335.P2829152837858182884

namespace A126335

/-- `A290631(n+1)+A069099(n+1)` -/
def P2829152837858182884.Spec : Prop :=
  ∀ n, P2829152837858182884.a n = A126335 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2829152837858182884.correct : P2829152837858182884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126335] [A126335.P2829152837858182884.a, A126335.P1242209479722622000.a] [A069099, A069099.P12335597801895064299.a, A290631, A290631.P11423547765437551985.a]

end A126335

/-! ## A126335.P7927078018134296157

`A219054(n+1)+A192023(n+1)`
-/

namespace A126335.P7927078018134296157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219054 (n + 1) + A192023 (n + 1)

end

end A126335.P7927078018134296157

namespace A126335

/-- `A219054(n+1)+A192023(n+1)` -/
def P7927078018134296157.Spec : Prop :=
  ∀ n, P7927078018134296157.a n = A126335 (n + 1)

end A126335

/-! ## A126335.P15190291385771553971

`A363288(n+1)+A229013(n+1)`
-/

namespace A126335.P15190291385771553971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363288 (n + 1) + A229013 (n + 1)

end

end A126335.P15190291385771553971

namespace A126335

/-- `A363288(n+1)+A229013(n+1)` -/
def P15190291385771553971.Spec : Prop :=
  ∀ n, P15190291385771553971.a n = A126335 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15190291385771553971.correct : P15190291385771553971.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126335] [A126335.P15190291385771553971.a, A126335.P1242209479722622000.a] [A229013, A229013.P15057587921399642049.a, A363288, A363288.P8724485179439552269.a]

end A126335

/-! ## A126335.P11661181363682448728

`A228887(n+1)-A006564(n+1)`
-/

namespace A126335.P11661181363682448728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228887 (n + 1) - A006564 (n + 1)

end

end A126335.P11661181363682448728

namespace A126335

/-- `A228887(n+1)-A006564(n+1)` -/
def P11661181363682448728.Spec : Prop :=
  ∀ n, P11661181363682448728.a n = A126335 (n + 1)

end A126335

/-! ## A126335.P1350862418634878096

`A000217(n+1)+2*A081437(n)`
-/

namespace A126335.P1350862418634878096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + 2 * A081437 n

end

end A126335.P1350862418634878096

namespace A126335

/-- `A000217(n+1)+2*A081437(n)` -/
def P1350862418634878096.Spec : Prop :=
  ∀ n, P1350862418634878096.a n = A126335 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1350862418634878096.correct : P1350862418634878096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126335] [A126335.P1350862418634878096.a, A126335.P1242209479722622000.a] [A000217, A000217.P10269402890581615239.a, A081437, A081437.P14818767288704405254.a]

end A126335

/-!
# A126339: a(n) = denominator of sum of the reciprocals of all terms in rows 1 through n of table A126336.

The programs for A126339, there is no canonical definition to state claims against.
-/

/-! ## A126339.P17290802129108078336

`lcm(A000224(A090338(n)), A116417(n))`
-/

namespace A126339.P17290802129108078336
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000224 (A090338 n).toNat) (A116417 n)

end

end A126339.P17290802129108078336

/-! ## A126339.P14169109353079474401

`A000224(A099517(n)+A001253(n+1))`
-/

namespace A126339.P14169109353079474401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000224 (A099517 n + A001253 (n + 1)).toNat

end

end A126339.P14169109353079474401

/-! ## A126339.P9781161764562261613

`A110656(A052186(n))+floor(A238756(3*n+2)/2)`
-/

namespace A126339.P9781161764562261613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (A052186 n).toNat + ⌊(A238756 (3 * n + 2) : ℚ) / 2⌋

end

end A126339.P9781161764562261613

/-!
# A126340: Largest coefficient of q in { [x^n] W(x,q) } where W(x,q) = exp( q*x*W(q*x,q) ); largest term in rows of triangle A126265.

The programs for A126340, there is no canonical definition to state claims against.
-/

/-! ## A126340.P4655230040680959434

`A180348(a(n-1))*n` with `a(0)=1`
-/

namespace A126340.P4655230040680959434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A180348 (a (n - 1)).toNat * (n : ℤ)

end

end A126340.P4655230040680959434

/-! ## A126340.P15911537242204135432

`n*A267303(a(n-1))` with `a(0)=1`
-/

namespace A126340.P15911537242204135432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * A267303 (a (n - 1)).toNat

end

end A126340.P15911537242204135432

/-!
# A126341: Numerators of the limit of coefficients of q in { [x^n] W(x,q) } when read backward from [q^(n*(n-1)/2)] to [q^(n*(n-1)/2 - (n-1))], where W satisfies: W(x,q) = exp( q*x*W(q*x,q) ).

The programs for A126341, there is no canonical definition to state claims against.
-/

/-! ## A126341.P13202716813317506824

`A090395(A126343(n+1))%A126343(3*n+5)`
-/

namespace A126341.P13202716813317506824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A090395 (A126343 (n + 1)).toNat) (A126343 (3 * n + 5))

end

end A126341.P13202716813317506824

/-! ## A126341.P4357800682459060360

`A090395(A126343(n+1)%A090382(n+3))`
-/

namespace A126341.P4357800682459060360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090395 (Int.tmod (A126343 (n + 1)) (A090382 (n + 3))).toNat

end

end A126341.P4357800682459060360

/-!
# A126344: Column 1 of triangle A126343.

The programs for A126344, there is no canonical definition to state claims against.
-/

/-! ## A126344.P1854863424333460910

`A126343(∑[n]+1)`
-/

namespace A126344.P1854863424333460910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126343 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A126344.P1854863424333460910

/-!
# A126345: Main diagonal of triangle A126343.

The programs for A126345, there is no canonical definition to state claims against.
-/

/-! ## A126345.P5397109902182577234

`A126343(∑[1+n])`
-/

namespace A126345.P5397109902182577234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126343 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A126345.P5397109902182577234

/-! ## A126345.P17005120551182236206

`record[A126343(A038722(n+1))]`
-/

namespace A126345.P17005120551182236206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126343 (A038722 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A126345.P17005120551182236206

/-! ## A126345.P5046723209279978540

`record[A126343(A066182(n+1))]`
-/

namespace A126345.P5046723209279978540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126343 (A066182 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A126345.P5046723209279978540

/-! ## A126345.P7023985153964029593

`record[A126343(A115017(n+1))]`
-/

namespace A126345.P7023985153964029593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126343 (A115017 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A126345.P7023985153964029593

/-!
# A126346: Row sums of triangle A126343.

The programs for A126346, there is no canonical definition to state claims against.
-/

/-! ## A126346.P4701567431879422738

`A034934(A229078(n)+A000930(n))`
-/

namespace A126346.P4701567431879422738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034934 (A229078 n + A000930 n).toNat

end

end A126346.P4701567431879422738

/-!
# A126348: Limit of reversed rows of triangle A126347, in which row sums equal Bell numbers (A000110).

The programs for A126348, there is no canonical definition to state claims against.
-/

/-! ## A126348.P7872165690859325519

`A126347(∑[∑[n]]+1)`
-/

namespace A126348.P7872165690859325519
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126347 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A126348.P7872165690859325519

/-! ## A126348.P18440381069050395201

`A002865(2*n)-A108611(A000094(n+1))`
-/

namespace A126348.P18440381069050395201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (2 * n) - A108611 (A000094 (n + 1)).toNat

end

end A126348.P18440381069050395201

/-! ## A126348.P18074972619274491096

`A363743(A279710(n+1))`
-/

namespace A126348.P18074972619274491096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363743 (A279710 (n + 1)).toNat

end

end A126348.P18074972619274491096

/-! ## A126348.P4529188902800400432

`A088141(A081908(n))`
-/

namespace A126348.P4529188902800400432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088141 (A081908 n).toNat

end

end A126348.P4529188902800400432

/-! ## A126348.P4679062373922205684

`A295866(A048503(n))`
-/

namespace A126348.P4679062373922205684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295866 (A048503 n).toNat

end

end A126348.P4679062373922205684

/-!
# A126349: Largest term in rows of triangle A126347, in which row sums equal Bell numbers (A000110).

The programs for A126349, there is no canonical definition to state claims against.
-/

/-! ## A126349.P8792582832830179085

`A157271(floor(sqrt(A158095(n))))`
-/

namespace A126349.P8792582832830179085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157271 (Int.sqrt (A158095 n)).toNat

end

end A126349.P8792582832830179085

/-! ## A126349.P8130108379941697935

`A187184(A204064(n))+A111133(n)`
-/

namespace A126349.P8130108379941697935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187184 (A204064 n).toNat + A111133 n

end

end A126349.P8130108379941697935

/-! ## A126349.P2224556691228327934

`A341949(ceil(3*2^(n-3))+5)`
-/

namespace A126349.P2224556691228327934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341949 (⌈3 * (2 : ℚ) ^ ((n : ℤ) - 3 : ℤ)⌉ + 5).toNat

end

end A126349.P2224556691228327934

/-! ## A126349.P16505829452189067576

`A121528(a(n-1)+3)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=4`
-/

namespace A126349.P16505829452189067576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2, 4] fun n a =>
  A121528 (a (n - 1) + 3).toNat

end

end A126349.P16505829452189067576

/-!
# A126350: Triangle read by rows: matrix product of the binomial coefficients with the Stirling numbers of the second kind.

The programs for A126350, the canonical program `A126350.P6405120276023352200` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126350 has offset 1).

The definition of A126350 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3570 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126350.P6405120276023352200

`A137597(∑[char[∑[n]]]²-n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A126350

/-- `A137597(∑[char[∑[n]]]²-n)` -/
def P6405120276023352200.Spec : Prop :=
  ∀ n, P6405120276023352200.a n = A126350 (n + 1)

theorem P6405120276023352200.correct : P6405120276023352200.Spec := by
  intro n
  simp only [A126350, Nat.add_sub_cancel]

end A126350

/-!
# A126351: Triangle read by rows: matrix product of the Stirling numbers of the second kind with the binomial coefficients.

The programs for A126351, the canonical program `A126351.P13934918634032064803` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126351 has offset 1).

The definition of A126351 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3977 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126351.P13934918634032064803

`(2+row(n)-col(n))*T(n-1,k-1)+T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126351

/-- `(2+row(n)-col(n))*T(n-1,k-1)+T(n-1,k)` -/
def P13934918634032064803.Spec : Prop :=
  ∀ n, P13934918634032064803.a n = A126351 (n + 1)

theorem P13934918634032064803.correct : P13934918634032064803.Spec := by
  intro n
  simp only [A126351, Nat.add_sub_cancel]

end A126351

/-! ## A126351.P18257413590823627104

`T(n-1,k)+T(n-1,k-1)+A004736(n+1)*T(n-1,k-1)` with `a(0)=1, a(1)=1`
-/

namespace A126351.P18257413590823627104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + A004736 (n + 1) * SequenceMachineLib.triUpLeft a n

end

end A126351.P18257413590823627104

namespace A126351

/-- `T(n-1,k)+T(n-1,k-1)+A004736(n+1)*T(n-1,k-1)` -/
def P18257413590823627104.Spec : Prop :=
  ∀ n, P18257413590823627104.a n = A126351 (n + 1)

end A126351

/-! ## A126351.P12441425213740597825

`A143494(A061579(n)+2)`
-/

namespace A126351.P12441425213740597825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143494 (A061579 n + 2).toNat

end

end A126351.P12441425213740597825

namespace A126351

/-- `A143494(A061579(n)+2)` -/
def P12441425213740597825.Spec : Prop :=
  ∀ n, P12441425213740597825.a n = A126351 (n + 1)

end A126351

/-! ## A126351.P12613663408981687574

`A076564(A112358(n))`
-/

namespace A126351.P12613663408981687574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076564 (A112358 n).toNat

end

end A126351.P12613663408981687574

namespace A126351

/-- `A076564(A112358(n))` -/
def P12613663408981687574.Spec : Prop :=
  ∀ n, P12613663408981687574.a n = A126351 (n + 1)

end A126351

/-! ## A126351.P17323272598971446808

`A113219(A157011(n+1))`
-/

namespace A126351.P17323272598971446808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113219 (A157011 (n + 1)).toNat

end

end A126351.P17323272598971446808

namespace A126351

/-- `A113219(A157011(n+1))` -/
def P17323272598971446808.Spec : Prop :=
  ∀ n, P17323272598971446808.a n = A126351 (n + 1)

end A126351

/-!
# A126352: Denominator of z-sequence for the Sheffer (Appell type) triangle A134832 (circular succession numbers).

The programs for A126352, there is no canonical definition to state claims against.
-/

/-! ## A126352.P15879738617838870989

`A348173(n+1)%A095804(A004151(n+1))`
-/

namespace A126352.P15879738617838870989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A348173 (n + 1)) (A095804 (A004151 (n + 1)).toNat)

end

end A126352.P15879738617838870989

/-! ## A126352.P15966605563222019517

`(n+1)/gcd(n+1, A331711(n))`
-/

namespace A126352.P15966605563222019517
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (A331711 n) : ℚ)

end

end A126352.P15966605563222019517

/-! ## A126352.P16697673899740540539

`lcm(n+1, A331711(n))/A331711(n)`
-/

namespace A126352.P16697673899740540539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 1 : ℤ) (A331711 n) : ℚ) / (A331711 n : ℚ)

end

end A126352.P16697673899740540539

/-! ## A126352.P8245129519668185585

`gcd(A026741(A236364(n+1)), A199343(n))`
-/

namespace A126352.P8245129519668185585
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026741 (A236364 (n + 1)).toNat) (A199343 n)

end

end A126352.P8245129519668185585

/-! ## A126352.P2308564903171214796

`gcd(A178312(A071568(n)), A199343(n))`
-/

namespace A126352.P2308564903171214796
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A178312 (A071568 n).toNat) (A199343 n)

end

end A126352.P2308564903171214796

/-!
# A126353: Triangle read by rows: matrix product of the Stirling numbers of the first kind with the binomial coefficients.

The programs for A126353, there is no canonical definition to state claims against.
-/

/-! ## A126353.P141199323417251727

`T(n-1,k)+(1-row(n))*(T(n-1,k-1)-T(row(n)-2, col(n)-2))` with `a(0)=1`
-/

namespace A126353.P141199323417251727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (1 - (SequenceMachineLib.triRow n : ℤ)) * (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2))

end

end A126353.P141199323417251727

/-! ## A126353.P2035618680531801511

`T(n-1,k)-(1-row(n))*(T(row(n)-2, col(n)-2)-T(n-1,k-1))` with `a(0)=1`
-/

namespace A126353.P2035618680531801511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n - (1 - (SequenceMachineLib.triRow n : ℤ)) * (SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2) - SequenceMachineLib.triUpLeft a n)

end

end A126353.P2035618680531801511

/-! ## A126353.P13545520967864507117

`A015435(A002262(n))*A094791(n)`
-/

namespace A126353.P13545520967864507117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015435 (A002262 n).toNat * A094791 n

end

end A126353.P13545520967864507117

/-! ## A126353.P10570515825527362208

`A008836(A059268(n))*A094791(n)`
-/

namespace A126353.P10570515825527362208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (A059268 n).toNat * A094791 n

end

end A126353.P10570515825527362208

/-! ## A126353.P489215759774267649

`A016327(A060511(n))*A094791(n)`
-/

namespace A126353.P489215759774267649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016327 (A060511 n).toNat * A094791 n

end

end A126353.P489215759774267649

/-!
# A126354: a(n) = 6*a(n-2) - a(n-4) for n > 4, with a(1)=1, a(2)=0, a(3)=3, a(4)=2.

The programs for A126354, the canonical program `A126354.P1283488276151876874` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126354 has offset 1).

The definition of A126354 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-2)-a(n-4)` (program `A126354.P1283488276151876874`, by `A126354.P1283488276151876874.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A126354.P17065551412795938600

`ogf((1-3x^2+2x^3)/(1-6x^2+x^4))`
-/

namespace A126354.P17065551412795938600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -3, 2] [1, 0, -6, 0, 1] n

end

end A126354.P17065551412795938600

namespace A126354

/-- `ogf((1-3x^2+2x^3)/(1-6x^2+x^4))` -/
def P17065551412795938600.Spec : Prop :=
  ∀ n, P17065551412795938600.a n = A126354 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17065551412795938600.correct : P17065551412795938600.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126354, Nat.add_sub_cancel, A126354.P17065551412795938600.a, A126354.P1283488276151876874.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A126354

/-! ## A126354.P1283488276151876874

`6*a(n-2)-a(n-4)` with `a(0)=1, a(1)=0, a(2)=3, a(3)=2`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126354

/-- `6*a(n-2)-a(n-4)` -/
def P1283488276151876874.Spec : Prop :=
  ∀ n, P1283488276151876874.a n = A126354 (n + 1)

theorem P1283488276151876874.correct : P1283488276151876874.Spec := by
  intro n
  simp only [A126354, Nat.add_sub_cancel]

end A126354

/-! ## A126354.P13767313161061934443

`A002965(xor(1, 2*n-n%2))`
-/

namespace A126354.P13767313161061934443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002965 (Int.xor 1 ((2 * n : ℤ) - ((n % 2 : ℕ) : ℤ))).toNat

end

end A126354.P13767313161061934443

namespace A126354

/-- `A002965(xor(1, 2*n-n%2))` -/
def P13767313161061934443.Spec : Prop :=
  ∀ n, P13767313161061934443.a n = A126354 (n + 1)

end A126354

/-! ## A126354.P15587101854724146870

`A116560(A146512(n+1))`
-/

namespace A126354.P15587101854724146870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116560 (A146512 (n + 1)).toNat

end

end A126354.P15587101854724146870

namespace A126354

/-- `A116560(A146512(n+1))` -/
def P15587101854724146870.Spec : Prop :=
  ∀ n, P15587101854724146870.a n = A126354 (n + 1)

end A126354

/-! ## A126354.P6641505063315439078

`Δ[Δ[A204512(n+2)]]`
-/

namespace A126354.P6641505063315439078
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204512 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A126354.P6641505063315439078

namespace A126354

/-- `Δ[Δ[A204512(n+2)]]` -/
def P6641505063315439078.Spec : Prop :=
  ∀ n, P6641505063315439078.a n = A126354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6641505063315439078.correct : P6641505063315439078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126354] [A126354.P6641505063315439078.f2, A126354.P6641505063315439078.f1, A126354.P6641505063315439078.a, A126354.P1283488276151876874.a] [A204512, A204512.P17278535945258633689.a]

end A126354

/-! ## A126354.P8847930250241071731

`A104683(n)-A000129(n)`
-/

namespace A126354.P8847930250241071731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104683 n - A000129 n

end

end A126354.P8847930250241071731

namespace A126354

/-- `A104683(n)-A000129(n)` -/
def P8847930250241071731.Spec : Prop :=
  ∀ n, P8847930250241071731.a n = A126354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8847930250241071731.correct : P8847930250241071731.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126354] [A126354.P8847930250241071731.a, A126354.P1283488276151876874.a] [A000129, A000129.P3563729298025900801.a, A104683, A104683.P719930593187380657.a]

end A126354

/-! ## A126354.P16740749770520097136

`Δ[Δ[A002965(n)*A119016(n)]]`
-/

namespace A126354.P16740749770520097136
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002965 n * A119016 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A126354.P16740749770520097136

namespace A126354

/-- `Δ[Δ[A002965(n)*A119016(n)]]` -/
def P16740749770520097136.Spec : Prop :=
  ∀ n, P16740749770520097136.a n = A126354 (n + 1)

end A126354

/-! ## A126354.P4843850022408976803

`A084068(n+1)-A163271(n+1)`
-/

namespace A126354.P4843850022408976803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084068 (n + 1) - A163271 (n + 1)

end

end A126354.P4843850022408976803

namespace A126354

/-- `A084068(n+1)-A163271(n+1)` -/
def P4843850022408976803.Spec : Prop :=
  ∀ n, P4843850022408976803.a n = A126354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4843850022408976803.correct : P4843850022408976803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126354] [A126354.P4843850022408976803.a, A126354.P1283488276151876874.a] [A084068, A084068.P4389367764895456955.a, A163271, A163271.P2867311970684229473.a]

end A126354

/-! ## A126354.P371460409672597827

`A084068(n+1)-2*A000129(n)`
-/

namespace A126354.P371460409672597827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084068 (n + 1) - 2 * A000129 n

end

end A126354.P371460409672597827

namespace A126354

/-- `A084068(n+1)-2*A000129(n)` -/
def P371460409672597827.Spec : Prop :=
  ∀ n, P371460409672597827.a n = A126354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P371460409672597827.correct : P371460409672597827.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126354] [A126354.P371460409672597827.a, A126354.P1283488276151876874.a] [A000129, A000129.P3563729298025900801.a, A084068, A084068.P4389367764895456955.a]

end A126354

/-! ## A126354.P10348709999909468995

`(A041011(n)-A000129(n))*A000034(n)`
-/

namespace A126354.P10348709999909468995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A041011 n - A000129 n) * A000034 n

end

end A126354.P10348709999909468995

namespace A126354

/-- `(A041011(n)-A000129(n))*A000034(n)` -/
def P10348709999909468995.Spec : Prop :=
  ∀ n, P10348709999909468995.a n = A126354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10348709999909468995.correct : P10348709999909468995.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126354] [A126354.P10348709999909468995.a, A126354.P1283488276151876874.a] [A000034, A000034.P10773112074177680709.a, A000129, A000129.P3563729298025900801.a, A041011, A041011.P18331514441097382032.a]

end A126354

/-! ## A126354.P16008982344469569255

`A002965(A053438(n+1))-A002965(2*n)`
-/

namespace A126354.P16008982344469569255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002965 (A053438 (n + 1)).toNat - A002965 (2 * n)

end

end A126354.P16008982344469569255

namespace A126354

/-- `A002965(A053438(n+1))-A002965(2*n)` -/
def P16008982344469569255.Spec : Prop :=
  ∀ n, P16008982344469569255.a n = A126354 (n + 1)

end A126354

/-! ## A126354.P10054471345540872287

`A000129(n+1)-A000034(n)*A000129(n)`
-/

namespace A126354.P10054471345540872287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) - A000034 n * A000129 n

end

end A126354.P10054471345540872287

namespace A126354

/-- `A000129(n+1)-A000034(n)*A000129(n)` -/
def P10054471345540872287.Spec : Prop :=
  ∀ n, P10054471345540872287.a n = A126354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10054471345540872287.correct : P10054471345540872287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126354] [A126354.P10054471345540872287.a, A126354.P1283488276151876874.a] [A000034, A000034.P10773112074177680709.a, A000129, A000129.P3563729298025900801.a]

end A126354

/-! ## A126354.P14349893201367947027

`A084068(n+1)-A000034(n)*A089499(n)`
-/

namespace A126354.P14349893201367947027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084068 (n + 1) - A000034 n * A089499 n

end

end A126354.P14349893201367947027

namespace A126354

/-- `A084068(n+1)-A000034(n)*A089499(n)` -/
def P14349893201367947027.Spec : Prop :=
  ∀ n, P14349893201367947027.a n = A126354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14349893201367947027.correct : P14349893201367947027.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126354] [A126354.P14349893201367947027.a, A126354.P1283488276151876874.a] [A000034, A000034.P10773112074177680709.a, A084068, A084068.P4389367764895456955.a, A089499, A089499.P13255380919286939873.a]

end A126354

/-! ## A126354.P2936103609531166611

`A000129(n+1)+A001333(n)-A079496(n+1)`
-/

namespace A126354.P2936103609531166611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) + (A001333 n - A079496 (n + 1))

end

end A126354.P2936103609531166611

namespace A126354

/-- `A000129(n+1)+A001333(n)-A079496(n+1)` -/
def P2936103609531166611.Spec : Prop :=
  ∀ n, P2936103609531166611.a n = A126354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2936103609531166611.correct : P2936103609531166611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126354] [A126354.P2936103609531166611.a, A126354.P1283488276151876874.a] [A000129, A000129.P3563729298025900801.a, A001333, A001333.P7655660048620087713.a, A079496, A079496.P13642259077477733113.a]

end A126354

/-! ## A126354.P8229596508153517067

`A084068(n+1)+A001333(n)-A001333(n+1)`
-/

namespace A126354.P8229596508153517067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084068 (n + 1) + (A001333 n - A001333 (n + 1))

end

end A126354.P8229596508153517067

namespace A126354

/-- `A084068(n+1)+A001333(n)-A001333(n+1)` -/
def P8229596508153517067.Spec : Prop :=
  ∀ n, P8229596508153517067.a n = A126354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8229596508153517067.correct : P8229596508153517067.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126354] [A126354.P8229596508153517067.a, A126354.P1283488276151876874.a] [A001333, A001333.P7655660048620087713.a, A084068, A084068.P4389367764895456955.a]

end A126354

/-! ## A126354.P5240439915164124729

`A266504(2*n+1)-A079496(n+1)`
-/

namespace A126354.P5240439915164124729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266504 (2 * n + 1) - A079496 (n + 1)

end

end A126354.P5240439915164124729

namespace A126354

/-- `A266504(2*n+1)-A079496(n+1)` -/
def P5240439915164124729.Spec : Prop :=
  ∀ n, P5240439915164124729.a n = A126354 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5240439915164124729.correct : P5240439915164124729.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126354] [A126354.P5240439915164124729.a, A126354.P1283488276151876874.a] [A079496, A079496.P13642259077477733113.a, A266504, A266504.P10630628196492703254.a]

end A126354

/-!
# A126355: Squares that are equal to the sum of successive primes (with repetition).

The programs for A126355, there is no canonical definition to state claims against.
-/

/-! ## A126355.P10015182197467421296

`A253893(A112529(n+1)²)²`
-/

namespace A126355.P10015182197467421296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253893 (A112529 (n + 1) ^ 2).toNat ^ 2

end

end A126355.P10015182197467421296

/-! ## A126355.P9491162546975199704

`A001222(lcm(3, A234133(n+1)))²`
-/

namespace A126355.P9491162546975199704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.lcm 3 (A234133 (n + 1))) ^ 2

end

end A126355.P9491162546975199704

/-! ## A126355.P7311501883672533224

`A093995(eq[A112379(n+2), A269246(n)])`
-/

namespace A126355.P7311501883672533224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112379 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269246 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093995 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A126355.P7311501883672533224

/-! ## A126355.P1125713197569270626

`A070941(A338841(2*n+5)*A130752(n))²`
-/

namespace A126355.P1125713197569270626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070941 (A338841 (2 * n + 5) * A130752 n).toNat ^ 2

end

end A126355.P1125713197569270626

/-!
# A126356: a(n) is the n-th integer from among the positive integers which are coprime to (n+1).

The programs for A126356, there is no canonical definition to state claims against.
-/

/-! ## A126356.P8726481703890734298

`A077581(∑[2+n])`
-/

namespace A126356.P8726481703890734298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077581 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A126356.P8726481703890734298

/-! ## A126356.P2394640297343647386

`A083106(∑[2+n])`
-/

namespace A126356.P2394640297343647386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083106 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A126356.P2394640297343647386

/-! ## A126356.P8602667401860999404

`A083110(C(n+3, 2))`
-/

namespace A126356.P8602667401860999404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083110 (Nat.choose (n + 3) 2)

end

end A126356.P8602667401860999404

/-! ## A126356.P1505997745513453072

`A081500(n+2)-(n+2)`
-/

namespace A126356.P1505997745513453072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081500 (n + 2) - (n + 2 : ℤ)

end

end A126356.P1505997745513453072

/-! ## A126356.P6005038986287235865

`A077664(∑[n+2])-(n+2)`
-/

namespace A126356.P6005038986287235865
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077664 (∑ j ∈ Finset.range (n + 1), f1 j) - (n + 2 : ℤ)

end

end A126356.P6005038986287235865

/-! ## A126356.P5217070625200324984

`A023444(A077664(∑[n+2])-n)`
-/

namespace A126356.P5217070625200324984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A077664 (∑ j ∈ Finset.range (n + 1), f1 j) - (n : ℤ)).toNat

end

end A126356.P5217070625200324984

/-!
# A126357: a(n) is the (n+1)st integer from among the positive integers which are coprime to n.

The programs for A126357, there is no canonical definition to state claims against.
-/

/-! ## A126357.P10449218111386887269

`A126571(∑[2+n])`
-/

namespace A126357.P10449218111386887269
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126571 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A126357.P10449218111386887269

/-! ## A126357.P13357705306349847618

`A077664(∑[n+1]-A000010(n+1)+1)`
-/

namespace A126357.P13357705306349847618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077664 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A000010 (n + 1) + 1).toNat

end

end A126357.P13357705306349847618

/-!
# A126358: Number of base 4 n-digit numbers with adjacent digits differing by one or less.

The programs for A126358, the canonical program `A126358.P11435136658511100534` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126358 has offset 0).

The definition of A126358 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126358.P16753065155911436974

`ogf((1+x-x^2)/(1-3x+x^2))`
-/

namespace A126358.P16753065155911436974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, -3, 1] n

end

end A126358.P16753065155911436974

namespace A126358

/-- `ogf((1+x-x^2)/(1-3x+x^2))` -/
def P16753065155911436974.Spec : Prop :=
  ∀ n, P16753065155911436974.a n = A126358 n

/-- Found by the tactic `generating_function`. -/
theorem P16753065155911436974.correct : P16753065155911436974.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126358, Nat.add_sub_cancel, A126358.P16753065155911436974.a, A126358.P11435136658511100534.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A126358

/-! ## A126358.P11435136658511100534

`3*a(n-1)-a(n-2)` with `a(0)=1, a(1)=4, a(2)=10`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126358

/-- `3*a(n-1)-a(n-2)` -/
def P11435136658511100534.Spec : Prop :=
  ∀ n, P11435136658511100534.a n = A126358 n

theorem P11435136658511100534.correct : P11435136658511100534.Spec := by
  intro n
  simp only [A126358]

end A126358

/-! ## A126358.P491636695406665179

`floor(ϕ²*a(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A126358.P491636695406665179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  ⌊Real.goldenRatio ^ 2 * (a (n - 1) : ℝ)⌋

end

end A126358.P491636695406665179

namespace A126358

/-- `floor(ϕ²*a(n-1))` -/
def P491636695406665179.Spec : Prop :=
  ∀ n, P491636695406665179.a n = A126358 n

end A126358

/-! ## A126358.P12432600653000994951

`round(ϕ²*a(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A126358.P12432600653000994951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 * (a (n - 1) : ℝ))

end

end A126358.P12432600653000994951

namespace A126358

/-- `round(ϕ²*a(n-1))` -/
def P12432600653000994951.Spec : Prop :=
  ∀ n, P12432600653000994951.a n = A126358 n

end A126358

/-! ## A126358.P13713259703277745326

`round(a(n-1)/(2-ϕ))` with `a(0)=1, a(1)=4`
-/

namespace A126358.P13713259703277745326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℝ) / (2 - Real.goldenRatio))

end

end A126358.P13713259703277745326

namespace A126358

/-- `round(a(n-1)/(2-ϕ))` -/
def P13713259703277745326.Spec : Prop :=
  ∀ n, P13713259703277745326.a n = A126358 n

end A126358

/-! ## A126358.P15953773945671923900

`floor(ϕ*ϕ*a(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A126358.P15953773945671923900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  ⌊Real.goldenRatio * (Real.goldenRatio * (a (n - 1) : ℝ))⌋

end

end A126358.P15953773945671923900

namespace A126358

/-- `floor(ϕ*ϕ*a(n-1))` -/
def P15953773945671923900.Spec : Prop :=
  ∀ n, P15953773945671923900.a n = A126358 n

end A126358

/-! ## A126358.P2115416339773314415

`round(ϕ*ϕ*a(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A126358.P2115416339773314415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (Real.goldenRatio * (a (n - 1) : ℝ)))

end

end A126358.P2115416339773314415

namespace A126358

/-- `round(ϕ*ϕ*a(n-1))` -/
def P2115416339773314415.Spec : Prop :=
  ∀ n, P2115416339773314415.a n = A126358 n

end A126358

/-! ## A126358.P13230196810465189928

`record[a(n-2)-a(n-1)]` with `a(0)=1, a(1)=4, a(2)=2`
-/

namespace A126358.P13230196810465189928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 2] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A126358.P13230196810465189928

namespace A126358

/-- `record[a(n-2)-a(n-1)]` -/
def P13230196810465189928.Spec : Prop :=
  ∀ n, P13230196810465189928.a n = A126358 n

end A126358

/-! ## A126358.P15786409785087165205

`A128588(Δ[n²])`
-/

namespace A126358.P15786409785087165205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128588 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A126358.P15786409785087165205

namespace A126358

/-- `A128588(Δ[n²])` -/
def P15786409785087165205.Spec : Prop :=
  ∀ n, P15786409785087165205.a n = A126358 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15786409785087165205.correct : P15786409785087165205.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126358] [A126358.P15786409785087165205.f1, A126358.P15786409785087165205.a, A126358.P11435136658511100534.a] [A128588, A128588.P3651552534347073619.a]

end A126358

/-! ## A126358.P1341867958860898323

`A133585(Δ[n²])`
-/

namespace A126358.P1341867958860898323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133585 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A126358.P1341867958860898323

namespace A126358

/-- `A133585(Δ[n²])` -/
def P1341867958860898323.Spec : Prop :=
  ∀ n, P1341867958860898323.a n = A126358 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1341867958860898323.correct : P1341867958860898323.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126358] [A126358.P1341867958860898323.f1, A126358.P1341867958860898323.a, A126358.P11435136658511100534.a] [A133585, A133585.P6048927223613832197.a]

end A126358

/-! ## A126358.P9902090225167709676

`Δ[A111282(n+1)]`
-/

namespace A126358.P9902090225167709676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111282 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A126358.P9902090225167709676

namespace A126358

/-- `Δ[A111282(n+1)]` -/
def P9902090225167709676.Spec : Prop :=
  ∀ n, P9902090225167709676.a n = A126358 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9902090225167709676.correct : P9902090225167709676.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126358] [A126358.P9902090225167709676.f1, A126358.P9902090225167709676.a, A126358.P11435136658511100534.a] [A111282, A111282.P8020910357550751149.a]

end A126358

/-! ## A126358.P9018939485520040908

`Δ[A055389(2*n)]`
-/

namespace A126358.P9018939485520040908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055389 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A126358.P9018939485520040908

namespace A126358

/-- `Δ[A055389(2*n)]` -/
def P9018939485520040908.Spec : Prop :=
  ∀ n, P9018939485520040908.a n = A126358 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9018939485520040908.correct : P9018939485520040908.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126358] [A126358.P9018939485520040908.f1, A126358.P9018939485520040908.a, A126358.P11435136658511100534.a] [A055389, A055389.P6564026117531553464.a]

end A126358

/-! ## A126358.P7463685522239802366

`record[Δ[A109794(n+2)]]`
-/

namespace A126358.P7463685522239802366
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109794 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A126358.P7463685522239802366

namespace A126358

/-- `record[Δ[A109794(n+2)]]` -/
def P7463685522239802366.Spec : Prop :=
  ∀ n, P7463685522239802366.a n = A126358 n

end A126358

/-! ## A126358.P11787897838133438427

`Δ[A163733(2*(n+1))]`
-/

namespace A126358.P11787897838133438427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163733 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A126358.P11787897838133438427

namespace A126358

/-- `Δ[A163733(2*(n+1))]` -/
def P11787897838133438427.Spec : Prop :=
  ∀ n, P11787897838133438427.a n = A126358 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11787897838133438427.correct : P11787897838133438427.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126358] [A126358.P11787897838133438427.f1, A126358.P11787897838133438427.a, A126358.P11435136658511100534.a] [A163733, A163733.P10566443872996321996.a]

end A126358

/-! ## A126358.P1961294585060647025

`A173388(3*(n+1)+n)`
-/

namespace A126358.P1961294585060647025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173388 (3 * (n + 1) + n)

end

end A126358.P1961294585060647025

namespace A126358

/-- `A173388(3*(n+1)+n)` -/
def P1961294585060647025.Spec : Prop :=
  ∀ n, P1961294585060647025.a n = A126358 n

end A126358

/-! ## A126358.P12409544911480869522

`A055819((n+1)%(2*n+1))`
-/

namespace A126358.P12409544911480869522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055819 ((n + 1) % (2 * n + 1))

end

end A126358.P12409544911480869522

namespace A126358

/-- `A055819((n+1)%(2*n+1))` -/
def P12409544911480869522.Spec : Prop :=
  ∀ n, P12409544911480869522.a n = A126358 n

end A126358

/-! ## A126358.P6248298669364018748

`ceil(A000045(2*n)+(ϕ^n)²)`
-/

namespace A126358.P6248298669364018748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000045 (2 * n) : ℝ) + (Real.goldenRatio ^ n) ^ 2⌉

end

end A126358.P6248298669364018748

namespace A126358

/-- `ceil(A000045(2*n)+(ϕ^n)²)` -/
def P6248298669364018748.Spec : Prop :=
  ∀ n, P6248298669364018748.a n = A126358 n

end A126358

/-! ## A126358.P17098718516193402576

`round(∑[2/ϕ*A000045(Δ[n²])])`
-/

namespace A126358.P17098718516193402576
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 / Real.goldenRatio * (A000045 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A126358.P17098718516193402576

namespace A126358

/-- `round(∑[2/ϕ*A000045(Δ[n²])])` -/
def P17098718516193402576.Spec : Prop :=
  ∀ n, P17098718516193402576.a n = A126358 n

end A126358

/-! ## A126358.P336866605954768718

`2*A000032(2*n)-a(n-1)` with `a(0)=1, a(1)=4`
-/

namespace A126358.P336866605954768718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  2 * A000032 (2 * n) - a (n - 1)

end

end A126358.P336866605954768718

namespace A126358

/-- `2*A000032(2*n)-a(n-1)` -/
def P336866605954768718.Spec : Prop :=
  ∀ n, P336866605954768718.a n = A126358 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P336866605954768718.correct : P336866605954768718.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126358] [A126358.P336866605954768718.a, A126358.P11435136658511100534.a] [A000032, A000032.P8352177345629330861.a]

end A126358

/-! ## A126358.P6359811519098677053

`A131780(A004277(n))`
-/

namespace A126358.P6359811519098677053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131780 (A004277 n).toNat

end

end A126358.P6359811519098677053

namespace A126358

/-- `A131780(A004277(n))` -/
def P6359811519098677053.Spec : Prop :=
  ∀ n, P6359811519098677053.a n = A126358 n

end A126358

/-!
# A126359: A sequence of prime numbers that can be expressed using only digits 0 and 1 in minimum ascending bases.

The programs for A126359, there is no canonical definition to state claims against.
-/

/-! ## A126359.P7498247940936364845

`p?[lcm(n, A338863(A022998(n)))]`
-/

namespace A126359.P7498247940936364845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A338863 (A022998 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A126359.P7498247940936364845

/-! ## A126359.P14339503168333733447

`p?[lcm(A141310(2*n), A338863(2*n+1))]`
-/

namespace A126359.P14339503168333733447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A141310 (2 * n)) (A338863 (2 * n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A126359.P14339503168333733447

/-!
# A126360: Number of base 6 n-digit numbers with adjacent digits differing by one or less.

The programs for A126360, the canonical program `A126360.P17553247224143320031` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126360 has offset 0).

The definition of A126360 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126360.P17553247224143320031

`ogf((1+2x-5x^2-x^3)/(1-4x+3x^2+x^3))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126360

/-- `ogf((1+2x-5x^2-x^3)/(1-4x+3x^2+x^3))` -/
def P17553247224143320031.Spec : Prop :=
  ∀ n, P17553247224143320031.a n = A126360 n

theorem P17553247224143320031.correct : P17553247224143320031.Spec := by
  intro n
  simp only [A126360]

end A126360

/-! ## A126360.P15229943441584371906

`4*a(n-1)-3*a(n-2)-a(n-3)` with `a(0)=1, a(1)=6, a(2)=16, a(3)=44`
-/

namespace A126360.P15229943441584371906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 16, 44] fun n a =>
  4 * a (n - 1) - 3 * a (n - 2) - a (n - 3)

end

end A126360.P15229943441584371906

namespace A126360

/-- `4*a(n-1)-3*a(n-2)-a(n-3)` -/
def P15229943441584371906.Spec : Prop :=
  ∀ n, P15229943441584371906.a n = A126360 n

/-- Found by the tactic `generating_function`. -/
theorem P15229943441584371906.correct : P15229943441584371906.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126360, Nat.add_sub_cancel, A126360.P15229943441584371906.a, A126360.P17553247224143320031.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A126360

/-! ## A126360.P5242465812244592779

`gcd(6, 2^n)*A121449(n+1)`
-/

namespace A126360.P5242465812244592779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 6 (2 ^ n) : ℤ) * A121449 (n + 1)

end

end A126360.P5242465812244592779

namespace A126360

/-- `gcd(6, 2^n)*A121449(n+1)` -/
def P5242465812244592779.Spec : Prop :=
  ∀ n, P5242465812244592779.a n = A126360 n

end A126360

/-! ## A126360.P3441410503786965078

`Δ[A085810(n+1)]*A040000(n)`
-/

namespace A126360.P3441410503786965078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A040000 n

end

end A126360.P3441410503786965078

namespace A126360

/-- `Δ[A085810(n+1)]*A040000(n)` -/
def P3441410503786965078.Spec : Prop :=
  ∀ n, P3441410503786965078.a n = A126360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3441410503786965078.correct : P3441410503786965078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126360] [A126360.P3441410503786965078.f1, A126360.P3441410503786965078.a, A126360.P17553247224143320031.a] [A040000, A040000.P13981935369101830614.a, A085810, A085810.P1022814564311812616.a]

end A126360

/-! ## A126360.P11278433067563609221

`(A057427(n)+1)*A121449(n+1)`
-/

namespace A126360.P11278433067563609221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057427 n + 1) * A121449 (n + 1)

end

end A126360.P11278433067563609221

namespace A126360

/-- `(A057427(n)+1)*A121449(n+1)` -/
def P11278433067563609221.Spec : Prop :=
  ∀ n, P11278433067563609221.a n = A126360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11278433067563609221.correct : P11278433067563609221.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126360] [A126360.P11278433067563609221.a, A126360.P17553247224143320031.a] [A057427, A057427.P17645173493419391152.a, A121449, A121449.P10646946649836971927.a]

end A126360

/-! ## A126360.P17288583694515049945

`2*A121449(n+1)-A000007(n)`
-/

namespace A126360.P17288583694515049945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A121449 (n + 1) - A000007 n

end

end A126360.P17288583694515049945

namespace A126360

/-- `2*A121449(n+1)-A000007(n)` -/
def P17288583694515049945.Spec : Prop :=
  ∀ n, P17288583694515049945.a n = A126360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17288583694515049945.correct : P17288583694515049945.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126360] [A126360.P17288583694515049945.a, A126360.P17553247224143320031.a] [A000007, A000007.P6599383543502402472.a, A121449, A121449.P10646946649836971927.a]

end A126360

/-! ## A126360.P6892129104399850424

`A000005(A027746(n+1))*A121449(n+1)`
-/

namespace A126360.P6892129104399850424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A027746 (n + 1)).toNat * A121449 (n + 1)

end

end A126360.P6892129104399850424

namespace A126360

/-- `A000005(A027746(n+1))*A121449(n+1)` -/
def P6892129104399850424.Spec : Prop :=
  ∀ n, P6892129104399850424.a n = A126360 n

end A126360

/-! ## A126360.P3316743230960522641

`Δ[A085810(n+1)]*A342086(A006530(n+1))`
-/

namespace A126360.P3316743230960522641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A342086 (A006530 (n + 1)).toNat

end

end A126360.P3316743230960522641

namespace A126360

/-- `Δ[A085810(n+1)]*A342086(A006530(n+1))` -/
def P3316743230960522641.Spec : Prop :=
  ∀ n, P3316743230960522641.a n = A126360 n

end A126360

/-! ## A126360.P3883257897483334725

`A011782(n+1)/A011782(n)*A121449(n+1)`
-/

namespace A126360.P3883257897483334725
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011782 (n + 1) : ℚ) / (A011782 n : ℚ) * (A121449 (n + 1) : ℚ)

end

end A126360.P3883257897483334725

namespace A126360

/-- `A011782(n+1)/A011782(n)*A121449(n+1)` -/
def P3883257897483334725.Spec : Prop :=
  ∀ n, P3883257897483334725.a n = (A126360 n : ℚ)

end A126360

/-! ## A126360.P15532198374716397292

`A121449(n+1)+A121449(n+1)%A094789(n+1)`
-/

namespace A126360.P15532198374716397292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121449 (n + 1) + Int.tmod (A121449 (n + 1)) (A094789 (n + 1))

end

end A126360.P15532198374716397292

namespace A126360

/-- `A121449(n+1)+A121449(n+1)%A094789(n+1)` -/
def P15532198374716397292.Spec : Prop :=
  ∀ n, P15532198374716397292.a n = A126360 n

end A126360

/-!
# A126362: Number of base 8 n-digit numbers with adjacent digits differing by one or less.

The programs for A126362, the canonical program `A126362.P7400439624363483873` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126362 has offset 0).

The definition of A126362 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126362.P2787736725405649513

`ogf((1+3x-12x^2+x^3+4x^4)/(1-5x+6x^2+x^3-2x^4))`
-/

namespace A126362.P2787736725405649513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -12, 1, 4] [1, -5, 6, 1, -2] n

end

end A126362.P2787736725405649513

namespace A126362

/-- `ogf((1+3x-12x^2+x^3+4x^4)/(1-5x+6x^2+x^3-2x^4))` -/
def P2787736725405649513.Spec : Prop :=
  ∀ n, P2787736725405649513.a n = A126362 n

/-- Found by the tactic `generating_function`. -/
theorem P2787736725405649513.correct : P2787736725405649513.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126362, Nat.add_sub_cancel, A126362.P2787736725405649513.a, A126362.P7400439624363483873.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A126362

/-! ## A126362.P7400439624363483873

`5*a(n-1)-6*a(n-2)-a(n-3)+2*a(n-4)` with `a(0)=1, a(1)=8, a(2)=22, a(3)=62, a(4)=176`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126362

/-- `5*a(n-1)-6*a(n-2)-a(n-3)+2*a(n-4)` -/
def P7400439624363483873.Spec : Prop :=
  ∀ n, P7400439624363483873.a n = A126362 n

theorem P7400439624363483873.correct : P7400439624363483873.Spec := by
  intro n
  simp only [A126362]

end A126362

/-! ## A126362.P11797021040030814065

`A000265(A126363(n))-A140429(n)`
-/

namespace A126362.P11797021040030814065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A126363 n).toNat - A140429 n

end

end A126362.P11797021040030814065

namespace A126362

/-- `A000265(A126363(n))-A140429(n)` -/
def P11797021040030814065.Spec : Prop :=
  ∀ n, P11797021040030814065.a n = A126362 n

end A126362

/-! ## A126362.P14029820378320567137

`A126365(n)-A008585(A140429(n))`
-/

namespace A126362.P14029820378320567137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126365 n - A008585 (A140429 n).toNat

end

end A126362.P14029820378320567137

namespace A126362

/-- `A126365(n)-A008585(A140429(n))` -/
def P14029820378320567137.Spec : Prop :=
  ∀ n, P14029820378320567137.a n = A126362 n

end A126362

/-! ## A126362.P578295901015470778

`A000027(A126386(n))%A166468(n+1)`
-/

namespace A126362.P578295901015470778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (A126386 n).toNat) (A166468 (n + 1))

end

end A126362.P578295901015470778

namespace A126362

/-- `A000027(A126386(n))%A166468(n+1)` -/
def P578295901015470778.Spec : Prop :=
  ∀ n, P578295901015470778.a n = A126362 n

end A126362

/-!
# A126363: Number of base 9 n-digit numbers with adjacent digits differing by one or less.

The programs for A126363, the canonical program `A126363.P7124881258764336197` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126363 has offset 0).

The definition of A126363 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 216 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126363.P7124881258764336197

`ogf((1+4x-15x^2-4x^3+13x^4+2x^5)/(1-5x+5x^2+5x^3-5x^4-x^5))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126363

/-- `ogf((1+4x-15x^2-4x^3+13x^4+2x^5)/(1-5x+5x^2+5x^3-5x^4-x^5))` -/
def P7124881258764336197.Spec : Prop :=
  ∀ n, P7124881258764336197.a n = A126363 n

theorem P7124881258764336197.correct : P7124881258764336197.Spec := by
  intro n
  simp only [A126363]

end A126363

/-! ## A126363.P12516708370033184006

`A126365(n)-A300222(A025192(n))`
-/

namespace A126363.P12516708370033184006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126365 n - A300222 (A025192 n).toNat

end

end A126363.P12516708370033184006

namespace A126363

/-- `A126365(n)-A300222(A025192(n))` -/
def P12516708370033184006.Spec : Prop :=
  ∀ n, P12516708370033184006.a n = A126363 n

end A126363

/-! ## A126363.P14437789888382175634

`A126365(A062399(n))-2*A140429(n)`
-/

namespace A126363.P14437789888382175634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126365 (A062399 n).toNat - 2 * A140429 n

end

end A126363.P14437789888382175634

namespace A126363

/-- `A126365(A062399(n))-2*A140429(n)` -/
def P14437789888382175634.Spec : Prop :=
  ∀ n, P14437789888382175634.a n = A126363 n

end A126363

/-! ## A126363.P15121268670812521352

`A126365(A120126(n))-2*A140429(n)`
-/

namespace A126363.P15121268670812521352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126365 (A120126 n).toNat - 2 * A140429 n

end

end A126363.P15121268670812521352

namespace A126363

/-- `A126365(A120126(n))-2*A140429(n)` -/
def P15121268670812521352.Spec : Prop :=
  ∀ n, P15121268670812521352.a n = A126363 n

end A126363

/-!
# A126364: Number of base 10 n-digit numbers with adjacent digits differing by one or less.

The programs for A126364, the canonical program `A126364.P18009390980985765315` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126364 has offset 1).

The definition of A126364 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126364.P18009390980985765315

`ogf((10-32x+12x^2+20x^3-4x^4)/(1-6x+10x^2-x^3-6x^4+x^5))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126364

/-- `ogf((10-32x+12x^2+20x^3-4x^4)/(1-6x+10x^2-x^3-6x^4+x^5))` -/
def P18009390980985765315.Spec : Prop :=
  ∀ n, P18009390980985765315.a n = A126364 (n + 1)

theorem P18009390980985765315.correct : P18009390980985765315.Spec := by
  intro n
  simp only [A126364, Nat.add_sub_cancel]

end A126364

/-! ## A126364.P6807344708877220108

`∑{#}[n, C(n, #)*A153360(#+1)]`
-/

namespace A126364.P6807344708877220108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A153360 (k + 1)

end

end A126364.P6807344708877220108

namespace A126364

/-- `∑{#}[n, C(n, #)*A153360(#+1)]` -/
def P6807344708877220108.Spec : Prop :=
  ∀ n, P6807344708877220108.a n = A126364 (n + 1)

end A126364

/-! ## A126364.P130415131536380215

`A188866(C(n+9, 2)+9)`
-/

namespace A126364.P130415131536380215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188866 (Nat.choose (n + 9) 2 + 9)

end

end A126364.P130415131536380215

namespace A126364

/-- `A188866(C(n+9, 2)+9)` -/
def P130415131536380215.Spec : Prop :=
  ∀ n, P130415131536380215.a n = A126364 (n + 1)

end A126364

/-! ## A126364.P6099935432909150488

`A080722(A002714(n+1))`
-/

namespace A126364.P6099935432909150488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080722 (A002714 (n + 1)).toNat

end

end A126364.P6099935432909150488

namespace A126364

/-- `A080722(A002714(n+1))` -/
def P6099935432909150488.Spec : Prop :=
  ∀ n, P6099935432909150488.a n = A126364 (n + 1)

end A126364

/-!
# A126365: Number of base 11 n-digit numbers with adjacent digits differing by one or less.

The programs for A126365, the canonical program `A126365.P1226949227125582980` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126365 has offset 0).

The definition of A126365 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126365.P1226949227125582980

`ogf((1+5x-26x^2+6x^3+34x^4-4x^5-6x^6)/(1-6x+9x^2+4x^3-12x^4+2x^6))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126365

/-- `ogf((1+5x-26x^2+6x^3+34x^4-4x^5-6x^6)/(1-6x+9x^2+4x^3-12x^4+2x^6))` -/
def P1226949227125582980.Spec : Prop :=
  ∀ n, P1226949227125582980.a n = A126365 n

theorem P1226949227125582980.correct : P1226949227125582980.Spec := by
  intro n
  simp only [A126365]

end A126365

/-!
# A126366: Number of base 12 n-digit numbers with adjacent digits differing by one or less.

The programs for A126366, the canonical program `A126366.P5033252181561475392` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126366 has offset 0).

The definition of A126366 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 212 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126366.P5033252181561475392

`ogf((1+5x-35x^2+34x^3+25x^4-22x^5-3x^6)/(1-7x+15x^2-6x^3-11x^4+6x^5+x^6))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126366

/-- `ogf((1+5x-35x^2+34x^3+25x^4-22x^5-3x^6)/(1-7x+15x^2-6x^3-11x^4+6x^5+x^6))` -/
def P5033252181561475392.Spec : Prop :=
  ∀ n, P5033252181561475392.a n = A126366 n

theorem P5033252181561475392.correct : P5033252181561475392.Spec := by
  intro n
  simp only [A126366]

end A126366

/-! ## A126366.P2983206526784157578

`A140429(n)+A000027(A126365(n))`
-/

namespace A126366.P2983206526784157578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 n + A000027 (A126365 n).toNat

end

end A126366.P2983206526784157578

namespace A126366

/-- `A140429(n)+A000027(A126365(n))` -/
def P2983206526784157578.Spec : Prop :=
  ∀ n, P2983206526784157578.a n = A126366 n

end A126366

/-! ## A126366.P2595120078797182591

`A140429(n)+A000027(A126367(n)-2*A140429(n))`
-/

namespace A126366.P2595120078797182591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 n + A000027 (A126367 n - 2 * A140429 n).toNat

end

end A126366.P2595120078797182591

namespace A126366

/-- `A140429(n)+A000027(A126367(n)-2*A140429(n))` -/
def P2595120078797182591.Spec : Prop :=
  ∀ n, P2595120078797182591.a n = A126366 n

end A126366

/-! ## A126366.P14827998448880286156

`A140429(A062399(n))+A126365(n)`
-/

namespace A126366.P14827998448880286156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 (A062399 n).toNat + A126365 n

end

end A126366.P14827998448880286156

namespace A126366

/-- `A140429(A062399(n))+A126365(n)` -/
def P14827998448880286156.Spec : Prop :=
  ∀ n, P14827998448880286156.a n = A126366 n

end A126366

/-! ## A126366.P11580161312812631624

`A140429(A120126(n))+A126365(n)`
-/

namespace A126366.P11580161312812631624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 (A120126 n).toNat + A126365 n

end

end A126366.P11580161312812631624

namespace A126366

/-- `A140429(A120126(n))+A126365(n)` -/
def P11580161312812631624.Spec : Prop :=
  ∀ n, P11580161312812631624.a n = A126366 n

end A126366

/-!
# A126367: Number of base 13 n-digit numbers with adjacent digits differing by one or less.

The programs for A126367, the canonical program `A126367.P5847334308352688651` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126367 has offset 0).

The definition of A126367 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126367.P5847334308352688651

`ogf((1+6x-40x^2+30x^3+59x^4-38x^5-23x^6+4x^7)/(1-7x+14x^2-21x^4+7x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126367

/-- `ogf((1+6x-40x^2+30x^3+59x^4-38x^5-23x^6+4x^7)/(1-7x+14x^2-21x^4+7x^5+7x^6-x^7))` -/
def P5847334308352688651.Spec : Prop :=
  ∀ n, P5847334308352688651.a n = A126367 n

theorem P5847334308352688651.correct : P5847334308352688651.Spec := by
  intro n
  simp only [A126367]

end A126367

/-! ## A126367.P7983975364708745831

`A000027(A126365(n))+2*A140429(n)`
-/

namespace A126367.P7983975364708745831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A126365 n).toNat + 2 * A140429 n

end

end A126367.P7983975364708745831

namespace A126367

/-- `A000027(A126365(n))+2*A140429(n)` -/
def P7983975364708745831.Spec : Prop :=
  ∀ n, P7983975364708745831.a n = A126367 n

end A126367

/-! ## A126367.P14444777076067040754

`A000005(A083685(n+1))*A126371(n)-A126375(n)`
-/

namespace A126367.P14444777076067040754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A083685 (n + 1)).toNat * A126371 n - A126375 n

end

end A126367.P14444777076067040754

namespace A126367

/-- `A000005(A083685(n+1))*A126371(n)-A126375(n)` -/
def P14444777076067040754.Spec : Prop :=
  ∀ n, P14444777076067040754.a n = A126367 n

end A126367

/-! ## A126367.P12882772301431220215

`(A126368(n)+A140429(n)+A000027(A126365(n)))/2`
-/

namespace A126367.P12882772301431220215
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126368 n + (A140429 n + A000027 (A126365 n).toNat) : ℚ) / 2

end

end A126367.P12882772301431220215

namespace A126367

/-- `(A126368(n)+A140429(n)+A000027(A126365(n)))/2` -/
def P12882772301431220215.Spec : Prop :=
  ∀ n, P12882772301431220215.a n = (A126367 n : ℚ)

end A126367

/-!
# A126368: Number of base 14 n-digit numbers with adjacent digits differing by one or less.

The programs for A126368, the canonical program `A126368.P5870258681943983081` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126368 has offset 0).

The definition of A126368 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126368.P5870258681943983081

`ogf((1+6x-51x^2+75x^3+25x^4-72x^5+x^6+8x^7)/(1-8x+21x^2-15x^3-15x^4+18x^5+x^6-2x^7))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126368

/-- `ogf((1+6x-51x^2+75x^3+25x^4-72x^5+x^6+8x^7)/(1-8x+21x^2-15x^3-15x^4+18x^5+x^6-2x^7))` -/
def P5870258681943983081.Spec : Prop :=
  ∀ n, P5870258681943983081.a n = A126368 n

theorem P5870258681943983081.correct : P5870258681943983081.Spec := by
  intro n
  simp only [A126368]

end A126368

/-! ## A126368.P13546561413374661123

`2*A140429(n)+A140429(n)+A000027(A126365(n))`
-/

namespace A126368.P13546561413374661123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A140429 n + (A140429 n + A000027 (A126365 n).toNat)

end

end A126368.P13546561413374661123

namespace A126368

/-- `2*A140429(n)+A140429(n)+A000027(A126365(n))` -/
def P13546561413374661123.Spec : Prop :=
  ∀ n, P13546561413374661123.a n = A126368 n

end A126368

/-! ## A126368.P17685001205177728043

`(A126371(n)+A000027(A126366(n)-A140429(n)))/2`
-/

namespace A126368.P17685001205177728043
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126371 n + A000027 (A126366 n - A140429 n).toNat : ℚ) / 2

end

end A126368.P17685001205177728043

namespace A126368

/-- `(A126371(n)+A000027(A126366(n)-A140429(n)))/2` -/
def P17685001205177728043.Spec : Prop :=
  ∀ n, P17685001205177728043.a n = (A126368 n : ℚ)

end A126368

/-! ## A126368.P8322186179803674526

`A000027(A126367(n)-2*A140429(n))+3*A140429(n)`
-/

namespace A126368.P8322186179803674526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A126367 n - 2 * A140429 n).toNat + 3 * A140429 n

end

end A126368.P8322186179803674526

namespace A126368

/-- `A000027(A126367(n)-2*A140429(n))+3*A140429(n)` -/
def P8322186179803674526.Spec : Prop :=
  ∀ n, P8322186179803674526.a n = A126368 n

end A126368

/-!
# A126369: Number of base 15 n-digit numbers with adjacent digits differing by one or less.

The programs for A126369, the canonical program `A126369.P4312117976814181877` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126369 has offset 0).

The definition of A126369 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126369.P4312117976814181877

`ogf((1+7x-57x^2+73x^3+75x^4-121x^5-33x^6+37x^7+4x^8)/(1-8x+20x^2-8x^3-30x^4+24x^5+12x^6-8x^7-x^8))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126369

/-- `ogf((1+7x-57x^2+73x^3+75x^4-121x^5-33x^6+37x^7+4x^8)/(1-8x+20x^2-8x^3-30x^4+24x^5+12x^6-8x^7-x^8))` -/
def P4312117976814181877.Spec : Prop :=
  ∀ n, P4312117976814181877.a n = A126369 n

theorem P4312117976814181877.correct : P4312117976814181877.Spec := by
  intro n
  simp only [A126369]

end A126369

/-! ## A126369.P11006803664712388437

`2*A126367(n)-A000027(A126367(n)-2*A140429(n))`
-/

namespace A126369.P11006803664712388437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A126367 n - A000027 (A126367 n - 2 * A140429 n).toNat

end

end A126369.P11006803664712388437

namespace A126369

/-- `2*A126367(n)-A000027(A126367(n)-2*A140429(n))` -/
def P11006803664712388437.Spec : Prop :=
  ∀ n, P11006803664712388437.a n = A126369 n

end A126369

/-! ## A126369.P14418526719286499408

`A300222(A025192(n))+A126367(n)`
-/

namespace A126369.P14418526719286499408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300222 (A025192 n).toNat + A126367 n

end

end A126369.P14418526719286499408

namespace A126369

/-- `A300222(A025192(n))+A126367(n)` -/
def P14418526719286499408.Spec : Prop :=
  ∀ n, P14418526719286499408.a n = A126369 n

end A126369

/-!
# A126370: Number of base 16 n-digit numbers with adjacent digits differing by one or less.

The programs for A126370, the canonical program `A126370.P11260355549576129782` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126370 has offset 0).

The definition of A126370 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126370.P11260355549576129782

`ogf((1+7x-70x^2+139x^3-5x^4-161x^5+48x^6+39x^7-5x^8)/(1-9x+28x^2-29x^3-15x^4+39x^5-6x^6-9x^7+x^8))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126370

/-- `ogf((1+7x-70x^2+139x^3-5x^4-161x^5+48x^6+39x^7-5x^8)/(1-9x+28x^2-29x^3-15x^4+39x^5-6x^6-9x^7+x^8))` -/
def P11260355549576129782.Spec : Prop :=
  ∀ n, P11260355549576129782.a n = A126370 n

theorem P11260355549576129782.correct : P11260355549576129782.Spec := by
  intro n
  simp only [A126370]

end A126370

/-! ## A126370.P17655529466660774642

`2*A126368(n)-(A140429(n)+A000027(A126365(n)))`
-/

namespace A126370.P17655529466660774642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A126368 n - (A140429 n + A000027 (A126365 n).toNat)

end

end A126370.P17655529466660774642

namespace A126370

/-- `2*A126368(n)-(A140429(n)+A000027(A126365(n)))` -/
def P17655529466660774642.Spec : Prop :=
  ∀ n, P17655529466660774642.a n = A126370 n

end A126370

/-! ## A126370.P5618337047228580256

`A000027(A126367(n)-2*A140429(n))+5*A140429(n)`
-/

namespace A126370.P5618337047228580256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A126367 n - 2 * A140429 n).toNat + 5 * A140429 n

end

end A126370.P5618337047228580256

namespace A126370

/-- `A000027(A126367(n)-2*A140429(n))+5*A140429(n)` -/
def P5618337047228580256.Spec : Prop :=
  ∀ n, P5618337047228580256.a n = A126370 n

end A126370

/-!
# A126371: Number of base 17 n-digit numbers with adjacent digits differing by one or less.

The programs for A126371, the canonical program `A126371.P8953916756650297871` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126371 has offset 0).

The definition of A126371 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126371.P8953916756650297871

`ogf((1+8x-77x^2+140x^3+62x^4-266x^5+17x^6+132x^7-6x^8-10x^9)/(1-9x+27x^2-21x^3-36x^4+54x^5+9x^6-27x^7+2x^9))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126371

/-- `ogf((1+8x-77x^2+140x^3+62x^4-266x^5+17x^6+132x^7-6x^8-10x^9)/(1-9x+27x^2-21x^3-36x^4+54x^5+9x^6-27x^7+2x^9))` -/
def P8953916756650297871.Spec : Prop :=
  ∀ n, P8953916756650297871.a n = A126371 n

theorem P8953916756650297871.correct : P8953916756650297871.Spec := by
  intro n
  simp only [A126371]

end A126371

/-! ## A126371.P15921755099534960104

`2*A126368(n)-A000027(A126366(n)-A140429(n))`
-/

namespace A126371.P15921755099534960104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A126368 n - A000027 (A126366 n - A140429 n).toNat

end

end A126371.P15921755099534960104

namespace A126371

/-- `2*A126368(n)-A000027(A126366(n)-A140429(n))` -/
def P15921755099534960104.Spec : Prop :=
  ∀ n, P15921755099534960104.a n = A126371 n

end A126371

/-! ## A126371.P6878333833401276215

`(A126377(n)+A000027(A126366(n)-A140429(n)))/2`
-/

namespace A126371.P6878333833401276215
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126377 n + A000027 (A126366 n - A140429 n).toNat : ℚ) / 2

end

end A126371.P6878333833401276215

namespace A126371

/-- `(A126377(n)+A000027(A126366(n)-A140429(n)))/2` -/
def P6878333833401276215.Spec : Prop :=
  ∀ n, P6878333833401276215.a n = (A126371 n : ℚ)

end A126371

/-! ## A126371.P16764341354962332884

`2*A126368(n)-A000027(A126367(n)-2*A140429(n))`
-/

namespace A126371.P16764341354962332884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A126368 n - A000027 (A126367 n - 2 * A140429 n).toNat

end

end A126371.P16764341354962332884

namespace A126371

/-- `2*A126368(n)-A000027(A126367(n)-2*A140429(n))` -/
def P16764341354962332884.Spec : Prop :=
  ∀ n, P16764341354962332884.a n = A126371 n

end A126371

/-! ## A126371.P6556268448534186117

`A300222(A025192(n))+A126369(n)`
-/

namespace A126371.P6556268448534186117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300222 (A025192 n).toNat + A126369 n

end

end A126371.P6556268448534186117

namespace A126371

/-- `A300222(A025192(n))+A126369(n)` -/
def P6556268448534186117.Spec : Prop :=
  ∀ n, P6556268448534186117.a n = A126371 n

end A126371

/-!
# A126372: Number of base 18 n-digit numbers with adjacent digits differing by one or less.

The programs for A126372, the canonical program `A126372.P3486339287597107415` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126372 has offset 0).

The definition of A126372 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126372.P3486339287597107415

`ogf((1+8x-92x^2+231x^3-91x^4-281x^5+202x^6+87x^7-51x^8-5x^9)/(1-10x+36x^2-49x^3-7x^4+69x^5-30x^6-21x^7+9x^8+x^9))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126372

/-- `ogf((1+8x-92x^2+231x^3-91x^4-281x^5+202x^6+87x^7-51x^8-5x^9)/(1-10x+36x^2-49x^3-7x^4+69x^5-30x^6-21x^7+9x^8+x^9))` -/
def P3486339287597107415.Spec : Prop :=
  ∀ n, P3486339287597107415.a n = A126372 n

theorem P3486339287597107415.correct : P3486339287597107415.Spec := by
  intro n
  simp only [A126372]

end A126372

/-! ## A126372.P6694954047293309246

`A126374(n)-A014963(A000079(n))*A140429(n)`
-/

namespace A126372.P6694954047293309246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126374 n - A014963 (A000079 n).toNat * A140429 n

end

end A126372.P6694954047293309246

namespace A126372

/-- `A126374(n)-A014963(A000079(n))*A140429(n)` -/
def P6694954047293309246.Spec : Prop :=
  ∀ n, P6694954047293309246.a n = A126372 n

end A126372

/-! ## A126372.P5660122582886271977

`2*A126369(n)-(A140429(n)+A000027(A126365(n)))`
-/

namespace A126372.P5660122582886271977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A126369 n - (A140429 n + A000027 (A126365 n).toNat)

end

end A126372.P5660122582886271977

namespace A126372

/-- `2*A126369(n)-(A140429(n)+A000027(A126365(n)))` -/
def P5660122582886271977.Spec : Prop :=
  ∀ n, P5660122582886271977.a n = A126372 n

end A126372

/-!
# A126373: Number of base 19 n-digit numbers with adjacent digits differing by one or less.

The programs for A126373, the canonical program `A126373.P7309155468849619282` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126373 has offset 0).

The definition of A126373 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126373.P7309155468849619282

`ogf((1+9x-100x^2+236x^3-7x^4-469x^5+216x^6+290x^7-111x^8-53x^9+6x^10)/(1-10x+35x^2-40x^3-35x^4+98x^5-15x^6-60x^7+15x^8+10x^9-x^10))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126373

/-- `ogf((1+9x-100x^2+236x^3-7x^4-469x^5+216x^6+290x^7-111x^8-53x^9+6x^10)/(1-10x+35x^2-40x^3-35x^4+98x^5-15x^6-60x^7+15x^8+10x^9-x^10))` -/
def P7309155468849619282.Spec : Prop :=
  ∀ n, P7309155468849619282.a n = A126373 n

theorem P7309155468849619282.correct : P7309155468849619282.Spec := by
  intro n
  simp only [A126373]

end A126373

/-! ## A126373.P15522278139976127449

`(A126375(n)+A126371(n))/A000005(A072828(n+1))`
-/

namespace A126373.P15522278139976127449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126375 n + A126371 n : ℚ) / (A000005 (A072828 (n + 1)).toNat : ℚ)

end

end A126373.P15522278139976127449

namespace A126373

/-- `(A126375(n)+A126371(n))/A000005(A072828(n+1))` -/
def P15522278139976127449.Spec : Prop :=
  ∀ n, P15522278139976127449.a n = (A126373 n : ℚ)

end A126373

/-! ## A126373.P12327052602315111943

`(A126375(n)+A126371(n))/A000005(A083685(n+1))`
-/

namespace A126373.P12327052602315111943
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126375 n + A126371 n : ℚ) / (A000005 (A083685 (n + 1)).toNat : ℚ)

end

end A126373.P12327052602315111943

namespace A126373

/-- `(A126375(n)+A126371(n))/A000005(A083685(n+1))` -/
def P12327052602315111943.Spec : Prop :=
  ∀ n, P12327052602315111943.a n = (A126373 n : ℚ)

end A126373

/-! ## A126373.P16478805222036628110

`(A126380(n)+A140429(n)+A000027(A126365(n)))/2`
-/

namespace A126373.P16478805222036628110
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126380 n + (A140429 n + A000027 (A126365 n).toNat) : ℚ) / 2

end

end A126373.P16478805222036628110

namespace A126373

/-- `(A126380(n)+A140429(n)+A000027(A126365(n)))/2` -/
def P16478805222036628110.Spec : Prop :=
  ∀ n, P16478805222036628110.a n = (A126373 n : ℚ)

end A126373

/-! ## A126373.P16919967911754175096

`(A126381(n)+A000027(A126366(n)-A140429(n)))/2`
-/

namespace A126373.P16919967911754175096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126381 n + A000027 (A126366 n - A140429 n).toNat : ℚ) / 2

end

end A126373.P16919967911754175096

namespace A126373

/-- `(A126381(n)+A000027(A126366(n)-A140429(n)))/2` -/
def P16919967911754175096.Spec : Prop :=
  ∀ n, P16919967911754175096.a n = (A126373 n : ℚ)

end A126373

/-!
# A126374: Number of base 20 n-digit numbers with adjacent digits differing by one or less.

The programs for A126374, the canonical program `A126374.P8471368271226676430` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126374 has offset 0).

The definition of A126374 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126374.P8471368271226676430

`ogf((1+9x-117x^2+356x^3-266x^4-399x^5+546x^6+82x^7-216x^8+x^9+12x^10)/(1-11x+45x^2-76x^3+14x^4+105x^5-84x^6-30x^7+36x^8+x^9-2x^10))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126374

/-- `ogf((1+9x-117x^2+356x^3-266x^4-399x^5+546x^6+82x^7-216x^8+x^9+12x^10)/(1-11x+45x^2-76x^3+14x^4+105x^5-84x^6-30x^7+36x^8+x^9-2x^10))` -/
def P8471368271226676430.Spec : Prop :=
  ∀ n, P8471368271226676430.a n = A126374 n

theorem P8471368271226676430.correct : P8471368271226676430.Spec := by
  intro n
  simp only [A126374]

end A126374

/-! ## A126374.P13704196412284053742

`A126375(n)-record[and(n, -n)^log2(3)]`
-/

namespace A126374.P13704196412284053742
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Int.land (n : ℤ) (-(n : ℤ)) : ℝ) ^ (Real.logb 2 (3 : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A126375 n : ℝ) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A126374.P13704196412284053742

namespace A126374

/-- `A126375(n)-record[and(n, -n)^log2(3)]` -/
def P13704196412284053742.Spec : Prop :=
  ∀ n, P13704196412284053742.a n = (A126374 n : ℝ)

end A126374

/-! ## A126374.P7294263479199873431

`(A126377(n)+A126371(n))/A000005(A057775(n))`
-/

namespace A126374.P7294263479199873431
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126377 n + A126371 n : ℚ) / (A000005 (A057775 n).toNat : ℚ)

end

end A126374.P7294263479199873431

namespace A126374

/-- `(A126377(n)+A126371(n))/A000005(A057775(n))` -/
def P7294263479199873431.Spec : Prop :=
  ∀ n, P7294263479199873431.a n = (A126374 n : ℚ)

end A126374

/-! ## A126374.P16482853872266710094

`(A126382(n)+A140429(n)+A000027(A126365(n)))/2`
-/

namespace A126374.P16482853872266710094
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126382 n + (A140429 n + A000027 (A126365 n).toNat) : ℚ) / 2

end

end A126374.P16482853872266710094

namespace A126374

/-- `(A126382(n)+A140429(n)+A000027(A126365(n)))/2` -/
def P16482853872266710094.Spec : Prop :=
  ∀ n, P16482853872266710094.a n = (A126374 n : ℚ)

end A126374

/-! ## A126374.P2959194161911017455

`A000027(A126367(n)-2*A140429(n))+9*A140429(n)`
-/

namespace A126374.P2959194161911017455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A126367 n - 2 * A140429 n).toNat + 9 * A140429 n

end

end A126374.P2959194161911017455

namespace A126374

/-- `A000027(A126367(n)-2*A140429(n))+9*A140429(n)` -/
def P2959194161911017455.Spec : Prop :=
  ∀ n, P2959194161911017455.a n = A126374 n

end A126374

/-!
# A126375: Number of base 21 n-digit numbers with adjacent digits differing by one or less.

The programs for A126375, the canonical program `A126375.P15480088966213142523` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126375 has offset 0).

The definition of A126375 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126375.P15480088966213142523

`ogf((1+10x-126x^2+366x^3-166x^4-700x^5+679x^6+426x^7-466x^8-104x^9+73x^10+6x^11)/(1-11x+44x^2-66x^3-22x^4+154x^5-77x^6-99x^7+66x^8+22x^9-11x^10-x^11))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126375

/-- `ogf((1+10x-126x^2+366x^3-166x^4-700x^5+679x^6+426x^7-466x^8-104x^9+73x^10+6x^11)/(1-11x+44x^2-66x^3-22x^4+154x^5-77x^6-99x^7+66x^8+22x^9-11x^10-x^11))` -/
def P15480088966213142523.Spec : Prop :=
  ∀ n, P15480088966213142523.a n = A126375 n

theorem P15480088966213142523.correct : P15480088966213142523.Spec := by
  intro n
  simp only [A126375]

end A126375

/-! ## A126375.P1811282022903276409

`(A126378(n)+A126372(n))/2%A237099(A000124(n))`
-/

namespace A126375.P1811282022903276409
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126378 n + A126372 n : ℚ) / (Int.tmod 2 (A237099 (A000124 n).toNat) : ℚ)

end

end A126375.P1811282022903276409

namespace A126375

/-- `(A126378(n)+A126372(n))/2%A237099(A000124(n))` -/
def P1811282022903276409.Spec : Prop :=
  ∀ n, P1811282022903276409.a n = (A126375 n : ℚ)

end A126375

/-! ## A126375.P12078120653080770304

`(A126378(n)+A126374(n))/A014963(A000079(n+1))-A140429(n)`
-/

namespace A126375.P12078120653080770304
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126378 n + A126374 n : ℚ) / (A014963 (A000079 (n + 1)).toNat : ℚ) - (A140429 n : ℚ)

end

end A126375.P12078120653080770304

namespace A126375

/-- `(A126378(n)+A126374(n))/A014963(A000079(n+1))-A140429(n)` -/
def P12078120653080770304.Spec : Prop :=
  ∀ n, P12078120653080770304.a n = (A126375 n : ℚ)

end A126375

/-! ## A126375.P4644668246144595508

`(A126384(n)+A140429(n)+A000027(A126365(n)))/2`
-/

namespace A126375.P4644668246144595508
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126384 n + (A140429 n + A000027 (A126365 n).toNat) : ℚ) / 2

end

end A126375.P4644668246144595508

namespace A126375

/-- `(A126384(n)+A140429(n)+A000027(A126365(n)))/2` -/
def P4644668246144595508.Spec : Prop :=
  ∀ n, P4644668246144595508.a n = (A126375 n : ℚ)

end A126375

/-! ## A126375.P6657218634912452939

`A300222(A025192(n))+A126373(n)`
-/

namespace A126375.P6657218634912452939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300222 (A025192 n).toNat + A126373 n

end

end A126375.P6657218634912452939

namespace A126375

/-- `A300222(A025192(n))+A126373(n)` -/
def P6657218634912452939.Spec : Prop :=
  ∀ n, P6657218634912452939.a n = A126375 n

end A126375

/-!
# A126376: Number of base 22 n-digit numbers with adjacent digits differing by one or less.

The programs for A126376, there is no canonical definition to state claims against.
-/

/-! ## A126376.P10895021145865235666

`A126375(n)+record[and(n, -n)^log2(3)]`
-/

namespace A126376.P10895021145865235666
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Int.land (n : ℤ) (-(n : ℤ)) : ℝ) ^ (Real.logb 2 (3 : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A126375 n : ℝ) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A126376.P10895021145865235666

/-! ## A126376.P12394049937784916513

`A126381(n)-A091915(3*n+1)-A140429(n)`
-/

namespace A126376.P12394049937784916513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126381 n - A091915 (3 * n + 1) - A140429 n

end

end A126376.P12394049937784916513

/-! ## A126376.P15703581805021775820

`A126374(n)+A014963(A000079(n))*A140429(n)`
-/

namespace A126376.P15703581805021775820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126374 n + A014963 (A000079 n).toNat * A140429 n

end

end A126376.P15703581805021775820

/-! ## A126376.P919268066633987660

`A126378(n)-A014963(A000079(n))*A140429(n)`
-/

namespace A126376.P919268066633987660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126378 n - A014963 (A000079 n).toNat * A140429 n

end

end A126376.P919268066633987660

/-! ## A126376.P546011899670164619

`(A126378(n)+A126374(n))/A014963(A000079(n+1))`
-/

namespace A126376.P546011899670164619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126378 n + A126374 n : ℚ) / (A014963 (A000079 (n + 1)).toNat : ℚ)

end

end A126376.P546011899670164619

/-!
# A126377: Number of base 23 n-digit numbers with adjacent digits differing by one or less.

The programs for A126377, there is no canonical definition to state claims against.
-/

/-! ## A126377.P8834496813000862369

`A014963(A259037(n+1))*A126378(n)-A140429(n)`
-/

namespace A126377.P8834496813000862369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A259037 (n + 1)).toNat * A126378 n - A140429 n

end

end A126377.P8834496813000862369

/-! ## A126377.P7760598560445314012

`A126381(n)-A091915(3*n+1)`
-/

namespace A126377.P7760598560445314012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126381 n - A091915 (3 * n + 1)

end

end A126377.P7760598560445314012

/-! ## A126377.P7154659220308590706

`A140429(n)+(A126378(n)+A126374(n))/A014963(A000079(n+1))`
-/

namespace A126377.P7154659220308590706
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140429 n : ℚ) + (A126378 n + A126374 n : ℚ) / (A014963 (A000079 (n + 1)).toNat : ℚ)

end

end A126377.P7154659220308590706

/-! ## A126377.P11182266283474193080

`2*A126371(n)-A000027(A126366(n)-A140429(n))`
-/

namespace A126377.P11182266283474193080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A126371 n - A000027 (A126366 n - A140429 n).toNat

end

end A126377.P11182266283474193080

/-! ## A126377.P5595802038992282274

`2*A126371(n)-A000027(A126367(n)-2*A140429(n))`
-/

namespace A126377.P5595802038992282274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A126371 n - A000027 (A126367 n - 2 * A140429 n).toNat

end

end A126377.P5595802038992282274

/-!
# A126378: Number of base 24 n-digit numbers with adjacent digits differing by one or less.

The programs for A126378, there is no canonical definition to state claims against.
-/

/-! ## A126378.P2516700437698658067

`A140429(n)+A126381(n)-A091915(3*n+1)`
-/

namespace A126378.P2516700437698658067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 n + (A126381 n - A091915 (3 * n + 1))

end

end A126378.P2516700437698658067

/-! ## A126378.P157601492171984438

`A080722(A126369(n))`
-/

namespace A126378.P157601492171984438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080722 (A126369 n).toNat

end

end A126378.P157601492171984438

/-!
# A126379: Number of base 25 n-digit numbers with adjacent digits differing by one or less.

The programs for A126379, there is no canonical definition to state claims against.
-/

/-! ## A126379.P7226560551891414901

`A126378(n)+A014963(A259037(n+1))*A140429(n)`
-/

namespace A126379.P7226560551891414901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126378 n + A014963 (A259037 (n + 1)).toNat * A140429 n

end

end A126379.P7226560551891414901

/-! ## A126379.P259322167640007220

`A000005(A072828(n+1))*A126375(n)-A126371(n)`
-/

namespace A126379.P259322167640007220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A072828 (n + 1)).toNat * A126375 n - A126371 n

end

end A126379.P259322167640007220

/-! ## A126379.P5919850416451697496

`A000005(A083685(n+1))*A126375(n)-A126371(n)`
-/

namespace A126379.P5919850416451697496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A083685 (n + 1)).toNat * A126375 n - A126371 n

end

end A126379.P5919850416451697496

/-! ## A126379.P3611792575197473882

`A300222(A025192(n))+A126377(n)`
-/

namespace A126379.P3611792575197473882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300222 (A025192 n).toNat + A126377 n

end

end A126379.P3611792575197473882

/-!
# A126380: Number of base 26 n-digit numbers with adjacent digits differing by one or less.

The programs for A126380, there is no canonical definition to state claims against.
-/

/-! ## A126380.P4341271396266571315

`A080722(A126371(n))`
-/

namespace A126380.P4341271396266571315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080722 (A126371 n).toNat

end

end A126380.P4341271396266571315

/-!
# A126381: Number of base 27 n-digit numbers with adjacent digits differing by one or less.

The programs for A126381, there is no canonical definition to state claims against.
-/

/-! ## A126381.P949345745377049843

`A140429(n)+(A140429(n)+A126379(n))%A152388(n+1)²`
-/

namespace A126381.P949345745377049843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 n + Int.tmod (A140429 n + A126379 n) (A152388 (n + 1) ^ 2)

end

end A126381.P949345745377049843

/-! ## A126381.P14238109144935902652

`A140429(n)+(A140429(n)+A126379(n))^(A023931(n)+1)`
-/

namespace A126381.P14238109144935902652
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140429 n : ℚ) + (A140429 n + A126379 n : ℚ) ^ (A023931 n + 1 : ℤ)

end

end A126381.P14238109144935902652

/-! ## A126381.P17254881587798622758

`A140429(n)+(A140429(n)+A126379(n))*A145088(n)%2`
-/

namespace A126381.P17254881587798622758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 n + (A140429 n + A126379 n) * Int.tmod (A145088 n) 2

end

end A126381.P17254881587798622758

/-! ## A126381.P18312188409384144288

`A300222(A025192(n))+A126379(n)`
-/

namespace A126381.P18312188409384144288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300222 (A025192 n).toNat + A126379 n

end

end A126381.P18312188409384144288

/-!
# A126382: Number of base 28 n-digit numbers with adjacent digits differing by one or less.

The programs for A126382, there is no canonical definition to state claims against.
-/

/-! ## A126382.P13567406064908202952

`(A140429(n)+A126379(n))%A152388(n+1)²+2*A140429(n)`
-/

namespace A126382.P13567406064908202952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A140429 n + A126379 n) (A152388 (n + 1) ^ 2) + 2 * A140429 n

end

end A126382.P13567406064908202952

/-! ## A126382.P11689930533097495856

`(A140429(n)+A126379(n))^(A023931(n)+1)+2*A140429(n)`
-/

namespace A126382.P11689930533097495856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140429 n + A126379 n : ℚ) ^ (A023931 n + 1 : ℤ) + (2 * A140429 n : ℚ)

end

end A126382.P11689930533097495856

/-! ## A126382.P17120375662921764431

`2*A140429(n)+(A140429(n)+A126379(n))*A145088(n)%2`
-/

namespace A126382.P17120375662921764431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A140429 n + (A140429 n + A126379 n) * Int.tmod (A145088 n) 2

end

end A126382.P17120375662921764431

/-!
# A126383: Number of base 29 n-digit numbers with adjacent digits differing by one or less.

The programs for A126383, there is no canonical definition to state claims against.
-/

/-! ## A126383.P12807784465657776262

`A000005(A057775(n))*A126377(n)-A126371(n)`
-/

namespace A126383.P12807784465657776262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A057775 n).toNat * A126377 n - A126371 n

end

end A126383.P12807784465657776262

/-! ## A126383.P9044068943024692665

`A126381(n)+A091915(3*n+1)-A140429(n)-A140429(n)`
-/

namespace A126383.P9044068943024692665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126381 n + A091915 (3 * n + 1) - A140429 n - A140429 n

end

end A126383.P9044068943024692665

/-! ## A126383.P4535416945118033700

`A000027(A126366(n)-A140429(n))+18*A140429(n)`
-/

namespace A126383.P4535416945118033700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A126366 n - A140429 n).toNat + 18 * A140429 n

end

end A126383.P4535416945118033700

/-! ## A126383.P9319203212804828357

`A140429(n)+A000027(A126382(n))`
-/

namespace A126383.P9319203212804828357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 n + A000027 (A126382 n).toNat

end

end A126383.P9319203212804828357

/-! ## A126383.P14952264831033470395

`A300222(A025192(n))+A126381(n)`
-/

namespace A126383.P14952264831033470395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300222 (A025192 n).toNat + A126381 n

end

end A126383.P14952264831033470395

/-!
# A126384: Number of base 30 n-digit numbers with adjacent digits differing by one or less.

The programs for A126384, there is no canonical definition to state claims against.
-/

/-! ## A126384.P15874614476053520665

`A126381(n)+A091915(3*n+1)-A140429(n)`
-/

namespace A126384.P15874614476053520665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126381 n + A091915 (3 * n + 1) - A140429 n

end

end A126384.P15874614476053520665

/-! ## A126384.P16604431543737093003

`18*A140429(n)+A140429(n)+A000027(A126365(n))`
-/

namespace A126384.P16604431543737093003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  18 * A140429 n + (A140429 n + A000027 (A126365 n).toNat)

end

end A126384.P16604431543737093003

/-! ## A126384.P17765688225929359422

`A140429(A062399(n))+A126383(n)`
-/

namespace A126384.P17765688225929359422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 (A062399 n).toNat + A126383 n

end

end A126384.P17765688225929359422

/-! ## A126384.P17878464414083039777

`A300222(A025192(n))+A126382(n)`
-/

namespace A126384.P17878464414083039777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300222 (A025192 n).toNat + A126382 n

end

end A126384.P17878464414083039777

/-! ## A126384.P7797362766502160648

`A126386(n)-A300222(A025192(n))`
-/

namespace A126384.P7797362766502160648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126386 n - A300222 (A025192 n).toNat

end

end A126384.P7797362766502160648

/-!
# A126385: Number of base 31 n-digit numbers with adjacent digits differing by one or less.

The programs for A126385, there is no canonical definition to state claims against.
-/

/-! ## A126385.P9493851067987673649

`A126381(n)+A091915(3*n+1)`
-/

namespace A126385.P9493851067987673649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126381 n + A091915 (3 * n + 1)

end

end A126385.P9493851067987673649

/-! ## A126385.P16359911722305282669

`A300222(A025192(n))+A126383(n)`
-/

namespace A126385.P16359911722305282669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300222 (A025192 n).toNat + A126383 n

end

end A126385.P16359911722305282669

/-! ## A126385.P9348585079052902379

`A126386(n)-lt[A053735(n), 2]`
-/

namespace A126385.P9348585079052902379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126386 n - (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ)

end

end A126385.P9348585079052902379

/-! ## A126385.P2689560712144140338

`A126383(n)+A008343(A115098(n))`
-/

namespace A126385.P2689560712144140338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126383 n + A008343 (A115098 n).toNat

end

end A126385.P2689560712144140338

/-! ## A126385.P11259086496434345422

`A126383(n)+A005843(A140429(n))`
-/

namespace A126385.P11259086496434345422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126383 n + A005843 (A140429 n).toNat

end

end A126385.P11259086496434345422

/-!
# A126386: Number of base 32 n-digit numbers with adjacent digits differing by one or less.

The programs for A126386, there is no canonical definition to state claims against.
-/

/-! ## A126386.P12791238081291903849

`A140429(n)+A126381(n)+A091915(3*n+1)`
-/

namespace A126386.P12791238081291903849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 n + (A126381 n + A091915 (3 * n + 1))

end

end A126386.P12791238081291903849

/-! ## A126386.P10379601308221884496

`20*A140429(n)+A140429(n)+A000027(A126365(n))`
-/

namespace A126386.P10379601308221884496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  20 * A140429 n + (A140429 n + A000027 (A126365 n).toNat)

end

end A126386.P10379601308221884496

/-! ## A126386.P5458781461294069643

`A000027(A126367(n)-2*A140429(n))+21*A140429(n)`
-/

namespace A126386.P5458781461294069643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A126367 n - 2 * A140429 n).toNat + 21 * A140429 n

end

end A126386.P5458781461294069643

/-! ## A126386.P16884857407996026748

`A140429(A062399(n))+A126385(n)`
-/

namespace A126386.P16884857407996026748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 (A062399 n).toNat + A126385 n

end

end A126386.P16884857407996026748

/-! ## A126386.P4281364393710289607

`A140429(A120126(n))+A126385(n)`
-/

namespace A126386.P4281364393710289607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 (A120126 n).toNat + A126385 n

end

end A126386.P4281364393710289607

/-!
# A126387: Read binary expansion of n from the left; keep track of the excess of 1's over 0's that have been seen so far; sequence gives maximum(excess of 1's over 0's).

The programs for A126387, the canonical program `A126387.P1605812594687680599` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126387 has offset 0).

The definition of A126387 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126387.P10235600693860380459

`A036989(A030101(n))-1`
-/

namespace A126387.P10235600693860380459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036989 (A030101 n).toNat - 1

end

end A126387.P10235600693860380459

namespace A126387

/-- `A036989(A030101(n))-1` -/
def P10235600693860380459.Spec : Prop :=
  ∀ n, P10235600693860380459.a n = A126387 n

end A126387

/-! ## A126387.P16730759314447497182

`A036989(2*A030101(n))%(n+1)`
-/

namespace A126387.P16730759314447497182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036989 (2 * A030101 n).toNat) (n + 1 : ℤ)

end

end A126387.P16730759314447497182

namespace A126387

/-- `A036989(2*A030101(n))%(n+1)` -/
def P16730759314447497182.Spec : Prop :=
  ∀ n, P16730759314447497182.a n = A126387 n

end A126387

/-! ## A126387.P8036923106295315330

`A004870(A036989(A030101(n)))`
-/

namespace A126387.P8036923106295315330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004870 (A036989 (A030101 n).toNat).toNat

end

end A126387.P8036923106295315330

namespace A126387

/-- `A004870(A036989(A030101(n)))` -/
def P8036923106295315330.Spec : Prop :=
  ∀ n, P8036923106295315330.a n = A126387 n

end A126387

/-! ## A126387.P1605812594687680599

`A065770(A253563(n))-A080791(n)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A126387

/-- `A065770(A253563(n))-A080791(n)` -/
def P1605812594687680599.Spec : Prop :=
  ∀ n, P1605812594687680599.a n = A126387 n

theorem P1605812594687680599.correct : P1605812594687680599.Spec := by
  intro n
  simp only [A126387]

end A126387

/-! ## A126387.P7477497987408383224

`A200748(n)%A036989(A030101(n))`
-/

namespace A126387.P7477497987408383224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A200748 n) (A036989 (A030101 n).toNat)

end

end A126387.P7477497987408383224

namespace A126387

/-- `A200748(n)%A036989(A030101(n))` -/
def P7477497987408383224.Spec : Prop :=
  ∀ n, P7477497987408383224.a n = A126387 n

end A126387

/-! ## A126387.P2797643865396077765

`A065770(A005940(n+1))-A080791(n)`
-/

namespace A126387.P2797643865396077765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065770 (A005940 (n + 1)).toNat - A080791 n

end

end A126387.P2797643865396077765

namespace A126387

/-- `A065770(A005940(n+1))-A080791(n)` -/
def P2797643865396077765.Spec : Prop :=
  ∀ n, P2797643865396077765.a n = A126387 n

end A126387

/-!
# A126388: Denominators in a series for the "alternating Euler constant" log(4/Pi).

The programs for A126388, there is no canonical definition to state claims against.
-/

/-! ## A126388.P14800368210474802217

`comp[eq[(-1)^n, A037861(n)]]`
-/

namespace A126388.P14800368210474802217
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A126388.P14800368210474802217

/-! ## A126388.P2185322422675205546

`lt[2, A099246(or(1, n)+n)]`
-/

namespace A126388.P2185322422675205546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099246 (Nat.lor 1 n + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A126388.P2185322422675205546

/-! ## A126388.P16086463026390620401

`∑[runs[A037861(n%or(1, n))]]`
-/

namespace A126388.P16086463026390620401
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (n % Nat.lor 1 n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A126388.P16086463026390620401

/-! ## A126388.P6254818747493196035

`lt[3, lcm(n, A037861(floor(n/2)))²]`
-/

namespace A126388.P6254818747493196035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A037861 ⌊(n : ℚ) / 2⌋.toNat) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A126388.P6254818747493196035

/-! ## A126388.P17520475834247218957

`comp[A066879(a(n-1)%((2*n)%a(n-1)-n)+1)]` with `a(0)=0, a(1)=1`
-/

namespace A126388.P17520475834247218957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  A066879 (Int.tmod (f1 (n - 1)) (Int.tmod (2 * n : ℤ) (f1 (n - 1)) - (n : ℤ)) + 1).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A126388.P17520475834247218957

/-! ## A126388.P8547751348309467957

`lt[0, A145037(A004526(n))²]`
-/

namespace A126388.P8547751348309467957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145037 (A004526 n).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A126388.P8547751348309467957

/-! ## A126388.P13775861709438028343

`comp[eq[A062157(n), A145037(n)]]`
-/

namespace A126388.P13775861709438028343
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145037 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A126388.P13775861709438028343

/-! ## A126388.P3983427431433959018

`comp[eq[A023416(n), A274009(n)]]`
-/

namespace A126388.P3983427431433959018
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274009 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A126388.P3983427431433959018

/-! ## A126388.P4759579738529068159

`comp[eq[A000007(n)-A145037(n), (-1)^n]]`
-/

namespace A126388.P4759579738529068159
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n - A145037 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A126388.P4759579738529068159

/-! ## A126388.P4922805738132698622

`comp[eq[A070939(n)-2*A000120(n), (-1)^n]]`
-/

namespace A126388.P4922805738132698622
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 n - 2 * A000120 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A126388.P4922805738132698622

/-!
# A126390: a(n) = Sum_{i=0..n} 2^i*B(i)*binomial(n,i) where B(n) = Bell numbers A000110(n).

The programs for A126390, there is no canonical definition to state claims against.
-/

/-! ## A126390.P1276722612006259681

`∑{#}[n, C(n, #)*2^#*A000110(#)]`
-/

namespace A126390.P1276722612006259681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k * 2 ^ k : ℤ) * A000110 k

end

end A126390.P1276722612006259681

/-! ## A126390.P8442351468151558873

`abs(Δ[A124311(n)/2])`
-/

namespace A126390.P8442351468151558873
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124311 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A126390.P8442351468151558873

/-! ## A126390.P9697323963975009990

`Δ[A124311(n)]/A117373(3*n+1)`
-/

namespace A126390.P9697323963975009990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124311 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A117373 (3 * n + 1) : ℚ)

end

end A126390.P9697323963975009990

/-! ## A126390.P17570144140618347035

`lcm(Δ[A124311(n)/2], A154990(n+1))`
-/

namespace A126390.P17570144140618347035
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124311 n : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway (f1 (n + 1) - f1 n)) (A154990 (n + 1))

end

end A126390.P17570144140618347035

/-! ## A126390.P9880317193037651977

`A355162(n)/A000079(n)`
-/

namespace A126390.P9880317193037651977
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A355162 n : ℚ) / (A000079 n : ℚ)

end

end A126390.P9880317193037651977

/-!
# A126391: a(1)=1; for n>1: a(n) = sum of all subsets of (a(1),..,a(n-1)).

The programs for A126391, the canonical program `A126391.P14482773085618646563` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126391 has offset 1).

The definition of A126391 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126391.P14482773085618646563

`(2^(n-1)+2)*a(n-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126391

/-- `(2^(n-1)+2)*a(n-1)` -/
def P14482773085618646563.Spec : Prop :=
  ∀ n, P14482773085618646563.a n = (A126391 (n + 1) : ℚ)

end A126391

/-! ## A126391.P14462099978805227681

`ceil(A139486(n)/3)`
-/

namespace A126391.P14462099978805227681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A139486 n : ℚ) / 3⌉

end

end A126391.P14462099978805227681

namespace A126391

/-- `ceil(A139486(n)/3)` -/
def P14462099978805227681.Spec : Prop :=
  ∀ n, P14462099978805227681.a n = A126391 (n + 1)

end A126391

/-! ## A126391.P7812467854293345703

`A006088(floor(log(cosh(n))))`
-/

namespace A126391.P7812467854293345703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006088 ⌊Real.log (Real.cosh (n : ℝ))⌋.toNat

end

end A126391.P7812467854293345703

namespace A126391

/-- `A006088(floor(log(cosh(n))))` -/
def P7812467854293345703.Spec : Prop :=
  ∀ n, P7812467854293345703.a n = A126391 (n + 1)

end A126391

/-! ## A126391.P2699098017971119410

`∏[1+xor(1, A011782(n))]`
-/

namespace A126391.P2699098017971119410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + Int.xor 1 (A011782 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A126391.P2699098017971119410

namespace A126391

/-- `∏[1+xor(1, A011782(n))]` -/
def P2699098017971119410.Spec : Prop :=
  ∀ n, P2699098017971119410.a n = A126391 (n + 1)

end A126391

/-! ## A126391.P8153954278033079963

`a(n-1)*A056469(n)` with `a(0)=1, a(1)=1`
-/

namespace A126391.P8153954278033079963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) * A056469 n

end

end A126391.P8153954278033079963

namespace A126391

/-- `a(n-1)*A056469(n)` -/
def P8153954278033079963.Spec : Prop :=
  ∀ n, P8153954278033079963.a n = A126391 (n + 1)

end A126391

/-!
# A126392: Number of base 5 n-digit numbers with adjacent digits differing by two or less.

The programs for A126392, the canonical program `A126392.P12571633164782560048` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126392 has offset 0).

The definition of A126392 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126392.P16496712695226245858

`ogf((1+x-x^2)/(1-4x+x^3))`
-/

namespace A126392.P16496712695226245858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, -4, 0, 1] n

end

end A126392.P16496712695226245858

namespace A126392

/-- `ogf((1+x-x^2)/(1-4x+x^3))` -/
def P16496712695226245858.Spec : Prop :=
  ∀ n, P16496712695226245858.a n = A126392 n

/-- Found by the tactic `generating_function`. -/
theorem P16496712695226245858.correct : P16496712695226245858.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126392, Nat.add_sub_cancel, A126392.P16496712695226245858.a, A126392.P12571633164782560048.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A126392

/-! ## A126392.P12571633164782560048

`4*a(n-1)-a(n-3)` with `a(0)=1, a(1)=5, a(2)=19`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126392

/-- `4*a(n-1)-a(n-3)` -/
def P12571633164782560048.Spec : Prop :=
  ∀ n, P12571633164782560048.a n = A126392 n

theorem P12571633164782560048.correct : P12571633164782560048.Spec := by
  intro n
  simp only [A126392]

end A126392

/-! ## A126392.P3599382185176966889

`∑{#}[n, C(n, #)*A384647(#)]`
-/

namespace A126392.P3599382185176966889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A384647 k

end

end A126392.P3599382185176966889

namespace A126392

/-- `∑{#}[n, C(n, #)*A384647(#)]` -/
def P3599382185176966889.Spec : Prop :=
  ∀ n, P3599382185176966889.a n = A126392 n

end A126392

/-! ## A126392.P13466918921547963897

`Δ[A088132(n)]-A099503(n)`
-/

namespace A126392.P13466918921547963897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088132 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A099503 n

end

end A126392.P13466918921547963897

namespace A126392

/-- `Δ[A088132(n)]-A099503(n)` -/
def P13466918921547963897.Spec : Prop :=
  ∀ n, P13466918921547963897.a n = A126392 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13466918921547963897.correct : P13466918921547963897.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A126392] [A126392.P13466918921547963897.f1, A126392.P13466918921547963897.a, A126392.P12571633164782560048.a] [A088132, A088132.P1082978061580237241.a, A099503, A099503.P13352775416281218288.a]

end A126392

/-! ## A126392.P1834569592662334626

`record[gcd(A113678(n), A201042(n+1))]`
-/

namespace A126392.P1834569592662334626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A113678 n) (A201042 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A126392.P1834569592662334626

namespace A126392

/-- `record[gcd(A113678(n), A201042(n+1))]` -/
def P1834569592662334626.Spec : Prop :=
  ∀ n, (P1834569592662334626.a n : ℤ) = A126392 n

end A126392

/-!
# A126393: Number of base 6 n-digit numbers with adjacent digits differing by two or less.

The programs for A126393, the canonical program `A126393.P4029823463260729574` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126393 has offset 0).

The definition of A126393 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126393.P6001733548897100182

`ogf((1+2x-x^2-x^3)/(1-4x-x^2+x^3))`
-/

namespace A126393.P6001733548897100182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -1, -1] [1, -4, -1, 1] n

end

end A126393.P6001733548897100182

namespace A126393

/-- `ogf((1+2x-x^2-x^3)/(1-4x-x^2+x^3))` -/
def P6001733548897100182.Spec : Prop :=
  ∀ n, P6001733548897100182.a n = A126393 n

/-- Found by the tactic `generating_function`. -/
theorem P6001733548897100182.correct : P6001733548897100182.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126393, Nat.add_sub_cancel, A126393.P6001733548897100182.a, A126393.P4029823463260729574.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A126393

/-! ## A126393.P4029823463260729574

`4*a(n-1)+a(n-2)-a(n-3)` with `a(0)=1, a(1)=6, a(2)=24, a(3)=100`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126393

/-- `4*a(n-1)+a(n-2)-a(n-3)` -/
def P4029823463260729574.Spec : Prop :=
  ∀ n, P4029823463260729574.a n = A126393 n

theorem P4029823463260729574.correct : P4029823463260729574.Spec := by
  intro n
  simp only [A126393]

end A126393

/-! ## A126393.P5070465330571545563

`A285266(∑[n+3]+9)`
-/

namespace A126393.P5070465330571545563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285266 (∑ j ∈ Finset.range (n + 1), f1 j + 9)

end

end A126393.P5070465330571545563

namespace A126393

/-- `A285266(∑[n+3]+9)` -/
def P5070465330571545563.Spec : Prop :=
  ∀ n, P5070465330571545563.a n = A126393 n

end A126393

/-!
# A126394: Number of base 7 n-digit numbers with adjacent digits differing by two or less.

The programs for A126394, the canonical program `A126394.P7622832471395050094` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126394 has offset 0).

The definition of A126394 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126394.P7622832471395050094

`ogf((1+2x-4x^2-2x^3+2x^4)/(1-5x+2x^2+4x^3-2x^4))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126394

/-- `ogf((1+2x-4x^2-2x^3+2x^4)/(1-5x+2x^2+4x^3-2x^4))` -/
def P7622832471395050094.Spec : Prop :=
  ∀ n, P7622832471395050094.a n = A126394 n

theorem P7622832471395050094.correct : P7622832471395050094.Spec := by
  intro n
  simp only [A126394]

end A126394

/-! ## A126394.P1526802758985581998

`A285266(A167487(n+3))`
-/

namespace A126394.P1526802758985581998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285266 (A167487 (n + 3)).toNat

end

end A126394.P1526802758985581998

namespace A126394

/-- `A285266(A167487(n+3))` -/
def P1526802758985581998.Spec : Prop :=
  ∀ n, P1526802758985581998.a n = A126394 n

end A126394

/-!
# A126395: Number of base 8 n-digit numbers with adjacent digits differing by two or less.

The programs for A126395, the canonical program `A126395.P11101117082703520152` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126395 has offset 0).

The definition of A126395 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 154 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126395.P2523415241737213042

`ogf((1+3x-5x^2-6x^3)/(1-5x+x^2+6x^3))`
-/

namespace A126395.P2523415241737213042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -5, -6] [1, -5, 1, 6] n

end

end A126395.P2523415241737213042

namespace A126395

/-- `ogf((1+3x-5x^2-6x^3)/(1-5x+x^2+6x^3))` -/
def P2523415241737213042.Spec : Prop :=
  ∀ n, P2523415241737213042.a n = A126395 n

/-- Found by the tactic `generating_function`. -/
theorem P2523415241737213042.correct : P2523415241737213042.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126395, Nat.add_sub_cancel, A126395.P2523415241737213042.a, A126395.P11101117082703520152.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A126395

/-! ## A126395.P11101117082703520152

`5*a(n-1)-a(n-2)-6*a(n-3)` with `a(0)=1, a(1)=8, a(2)=34, a(3)=150`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126395

/-- `5*a(n-1)-a(n-2)-6*a(n-3)` -/
def P11101117082703520152.Spec : Prop :=
  ∀ n, P11101117082703520152.a n = A126395 n

theorem P11101117082703520152.correct : P11101117082703520152.Spec := by
  intro n
  simp only [A126395]

end A126395

/-! ## A126395.P9070976415738444612

`A285266(A000124(n+5)+7)`
-/

namespace A126395.P9070976415738444612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285266 (A000124 (n + 5) + 7).toNat

end

end A126395.P9070976415738444612

namespace A126395

/-- `A285266(A000124(n+5)+7)` -/
def P9070976415738444612.Spec : Prop :=
  ∀ n, P9070976415738444612.a n = A126395 n

end A126395

/-!
# A126396: Number of base 9 n-digit numbers with adjacent digits differing by two or less.

The programs for A126396, the canonical program `A126396.P10182805606905768093` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126396 has offset 0).

The definition of A126396 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 152 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126396.P10182805606905768093

`ogf((1+3x-10x^2-6x^3+6x^4+2x^5)/(1-6x+5x^2+8x^3-4x^4-2x^5))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126396

/-- `ogf((1+3x-10x^2-6x^3+6x^4+2x^5)/(1-6x+5x^2+8x^3-4x^4-2x^5))` -/
def P10182805606905768093.Spec : Prop :=
  ∀ n, P10182805606905768093.a n = A126396 n

theorem P10182805606905768093.correct : P10182805606905768093.Spec := by
  intro n
  simp only [A126396]

end A126396

/-! ## A126396.P6975234404551099292

`A285266(A166136(n+5)+3)`
-/

namespace A126396.P6975234404551099292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285266 (A166136 (n + 5) + 3).toNat

end

end A126396.P6975234404551099292

namespace A126396

/-- `A285266(A166136(n+5)+3)` -/
def P6975234404551099292.Spec : Prop :=
  ∀ n, P6975234404551099292.a n = A126396 n

end A126396

/-!
# A126397: Number of base 10 n-digit numbers with adjacent digits differing by two or less.

The programs for A126397, the canonical program `A126397.P9118022054391179505` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126397 has offset 0).

The definition of A126397 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 150 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A126397.P3315194129371738139

`ogf((1+3x-15x^2+2x^3+x^4)/(1-7x+11x^2-x^4))`
-/

namespace A126397.P3315194129371738139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -15, 2, 1] [1, -7, 11, 0, -1] n

end

end A126397.P3315194129371738139

namespace A126397

/-- `ogf((1+3x-15x^2+2x^3+x^4)/(1-7x+11x^2-x^4))` -/
def P3315194129371738139.Spec : Prop :=
  ∀ n, P3315194129371738139.a n = A126397 n

/-- Found by the tactic `generating_function`. -/
theorem P3315194129371738139.correct : P3315194129371738139.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A126397, Nat.add_sub_cancel, A126397.P3315194129371738139.a, A126397.P9118022054391179505.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A126397

/-! ## A126397.P9118022054391179505

`7*a(n-1)-11*a(n-2)+a(n-4)` with `a(0)=1, a(1)=10, a(2)=44, a(3)=200, a(4)=918`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126397

/-- `7*a(n-1)-11*a(n-2)+a(n-4)` -/
def P9118022054391179505.Spec : Prop :=
  ∀ n, P9118022054391179505.a n = A126397 n

theorem P9118022054391179505.correct : P9118022054391179505.Spec := by
  intro n
  simp only [A126397]

end A126397

/-! ## A126397.P5886744693594355827

`A285266(A000217(n+7)+10)`
-/

namespace A126397.P5886744693594355827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285266 (A000217 (n + 7) + 10).toNat

end

end A126397.P5886744693594355827

namespace A126397

/-- `A285266(A000217(n+7)+10)` -/
def P5886744693594355827.Spec : Prop :=
  ∀ n, P5886744693594355827.a n = A126397 n

end A126397

/-!
# A126398: Number of base 11 n-digit numbers with adjacent digits differing by two or less.

The programs for A126398, the canonical program `A126398.P4075226827018226790` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126398 has offset 0).

The definition of A126398 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126398.P4075226827018226790

`ogf((1+4x-19x^2-8x^3+19x^4+x^5-2x^6)/(1-7x+9x^2+11x^3-11x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126398

/-- `ogf((1+4x-19x^2-8x^3+19x^4+x^5-2x^6)/(1-7x+9x^2+11x^3-11x^4-2x^5+x^6))` -/
def P4075226827018226790.Spec : Prop :=
  ∀ n, P4075226827018226790.a n = A126398 n

theorem P4075226827018226790.correct : P4075226827018226790.Spec := by
  intro n
  simp only [A126398]

end A126398

/-! ## A126398.P8135956479452860961

`A285266(A167499(n+7)+6)`
-/

namespace A126398.P8135956479452860961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285266 (A167499 (n + 7) + 6).toNat

end

end A126398.P8135956479452860961

namespace A126398

/-- `A285266(A167499(n+7)+6)` -/
def P8135956479452860961.Spec : Prop :=
  ∀ n, P8135956479452860961.a n = A126398 n

end A126398

/-! ## A126398.P7376579958828891526

`A126397(n)+A004526(A020699(n))`
-/

namespace A126398.P7376579958828891526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126397 n + A004526 (A020699 n).toNat

end

end A126398.P7376579958828891526

namespace A126398

/-- `A126397(n)+A004526(A020699(n))` -/
def P7376579958828891526.Spec : Prop :=
  ∀ n, P7376579958828891526.a n = A126398 n

end A126398

/-!
# A126399: Number of base 12 n-digit numbers with adjacent digits differing by two or less.

The programs for A126399, the canonical program `A126399.P1899571613054312613` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A126399 has offset 0).

The definition of A126399 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A126399.P1899571613054312613

`ogf((1+5x-22x^2-17x^3+21x^4+7x^5-4x^6)/(1-7x+8x^2+15x^3-9x^4-5x^5+2x^6))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A126399

/-- `ogf((1+5x-22x^2-17x^3+21x^4+7x^5-4x^6)/(1-7x+8x^2+15x^3-9x^4-5x^5+2x^6))` -/
def P1899571613054312613.Spec : Prop :=
  ∀ n, P1899571613054312613.a n = A126399 n

theorem P1899571613054312613.correct : P1899571613054312613.Spec := by
  intro n
  simp only [A126399]

end A126399

/-! ## A126399.P17061900180593086219

`A285266(A000096(n+8)+13)`
-/

namespace A126399.P17061900180593086219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285266 (A000096 (n + 8) + 13).toNat

end

end A126399.P17061900180593086219

namespace A126399

/-- `A285266(A000096(n+8)+13)` -/
def P17061900180593086219.Spec : Prop :=
  ∀ n, P17061900180593086219.a n = A126399 n

end A126399

/-! ## A126399.P1062793901059821388

`A000265(A003948(n))+A126402(n)-A003948(n)`
-/

namespace A126399.P1062793901059821388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A003948 n).toNat + (A126402 n - A003948 n)

end

end A126399.P1062793901059821388

namespace A126399

/-- `A000265(A003948(n))+A126402(n)-A003948(n)` -/
def P1062793901059821388.Spec : Prop :=
  ∀ n, P1062793901059821388.a n = A126399 n

end A126399

