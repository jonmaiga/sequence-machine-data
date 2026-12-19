import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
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
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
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
import Seq.B006.C001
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A104702: Numbers n such that in rearrangement A104696, they are shifted to the right (position of n in A104696 is larger than n).

The programs for A104702, there is no canonical definition to state claims against.
-/

/-! ## A104702.P6329536402746122188

`record[(n+1)%A104696(n+1)]`
-/

namespace A104702.P6329536402746122188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A104696 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A104702.P6329536402746122188

/-! ## A104702.P6616015135753319748

`lt[A222212(n), A222224(n)]`
-/

namespace A104702.P6616015135753319748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222212 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222224 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A104702.P6616015135753319748

/-! ## A104702.P1276972124776639222

`lt[n, A222224(A222220(n))]`
-/

namespace A104702.P1276972124776639222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222224 (A222220 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A104702.P1276972124776639222

/-! ## A104702.P447227040343229087

`lt[A222210(n), A222237(n)]`
-/

namespace A104702.P447227040343229087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222210 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222237 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A104702.P447227040343229087

/-! ## A104702.P16019008694896988240

`lt[n, A222237(A222226(n))]`
-/

namespace A104702.P16019008694896988240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222237 (A222226 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A104702.P16019008694896988240

/-!
# A104703: Numbers n such that in rearrangement A104696, they are shifted to the left (position of n in A104696 is less than n ).

The programs for A104703, there is no canonical definition to state claims against.
-/

/-! ## A104703.P14315556351725974272

`lt[A104696(n+1), n]+1`
-/

namespace A104703.P14315556351725974272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104696 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A104703.P14315556351725974272

/-! ## A104703.P606023318493330702

`lt[A104696(A028310(n)), n]`
-/

namespace A104703.P606023318493330702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104696 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A104703.P606023318493330702

/-! ## A104703.P3744915203966827122

`lt[A222239(A222224(n)), n]`
-/

namespace A104703.P3744915203966827122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222239 (A222224 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A104703.P3744915203966827122

/-! ## A104703.P7535519817757343224

`lt[A222237(A222226(n)), n]`
-/

namespace A104703.P7535519817757343224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222237 (A222226 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A104703.P7535519817757343224

/-! ## A104703.P14221893537190752395

`lt[A104696(A233583(n+1)), n]`
-/

namespace A104703.P14221893537190752395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104696 (A233583 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A104703.P14221893537190752395

/-!
# A104704: Numbers n such that in rearrangement A104696, they stay in place (position of n in A104696 is equal to n ).

The programs for A104704, there is no canonical definition to state claims against.
-/

/-! ## A104704.P1611833377126292956

`eq[n, A104696(round(acot(n)+n))]`
-/

namespace A104704.P1611833377126292956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104696 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A104704.P1611833377126292956

/-! ## A104704.P10381158715106004801

`eq[n, A104696(round(sqrt(n²+1)))]`
-/

namespace A104704.P10381158715106004801
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104696 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A104704.P10381158715106004801

/-! ## A104704.P11882312648044264068

`eq[n+1, A104696(n+1)]+1`
-/

namespace A104704.P11882312648044264068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104696 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A104704.P11882312648044264068

/-! ## A104704.P15985169461439375464

`lt[n*A045841(A004180(n)), n]`
-/

namespace A104704.P15985169461439375464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A045841 (A004180 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A104704.P15985169461439375464

/-! ## A104704.P4656541977444534490

`eq[0, A045841(A004180(n+1))]+1`
-/

namespace A104704.P4656541977444534490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045841 (A004180 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A104704.P4656541977444534490

/-!
# A104705: First terms in the rearrangements of integer numbers (see comments).

The programs for A104705, there is no canonical definition to state claims against.
-/

/-! ## A104705.P9267764968394882074

`A000720(A122556(A091684(n)+1))`
-/

namespace A104705.P9267764968394882074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A122556 (A091684 n + 1).toNat).toNat

end

end A104705.P9267764968394882074

/-! ## A104705.P707456782982918190

`A000720(A122556(1+n))`
-/

namespace A104705.P707456782982918190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A122556 (1 + n)).toNat

end

end A104705.P707456782982918190

/-! ## A104705.P15790644362765039073

`A055396(A122556(n+1))`
-/

namespace A104705.P15790644362765039073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A122556 (n + 1)).toNat

end

end A104705.P15790644362765039073

/-! ## A104705.P6932807907173411281

`A061395(A122556(n+1)²)`
-/

namespace A104705.P6932807907173411281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A122556 (n + 1) ^ 2).toNat

end

end A104705.P6932807907173411281

/-! ## A104705.P957154848122347827

`A066328(A122556(n+1)²)`
-/

namespace A104705.P957154848122347827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066328 (A122556 (n + 1) ^ 2).toNat

end

end A104705.P957154848122347827

/-! ## A104705.P1596519423691156427

`A067004(A122556(n+1)²)`
-/

namespace A104705.P1596519423691156427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067004 (A122556 (n + 1) ^ 2).toNat

end

end A104705.P1596519423691156427

/-! ## A104705.P9400093697803679464

`A286477(A122556(n+1)²)`
-/

namespace A104705.P9400093697803679464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286477 (A122556 (n + 1) ^ 2).toNat

end

end A104705.P9400093697803679464

/-! ## A104705.P15407989258073973963

`A297109(A122556(n+1)²)`
-/

namespace A104705.P15407989258073973963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297109 (A122556 (n + 1) ^ 2).toNat

end

end A104705.P15407989258073973963

/-! ## A104705.P1149408646310596896

`A333842(A122556(n+1)²)`
-/

namespace A104705.P1149408646310596896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333842 (A122556 (n + 1) ^ 2).toNat

end

end A104705.P1149408646310596896

/-!
# A104706: First terms in the rearrangements of integer numbers (see comments).

The programs for A104706, there is no canonical definition to state claims against.
-/

/-! ## A104706.P7774184165542741588

`A028920(2*(n+1)-1)-1`
-/

namespace A104706.P7774184165542741588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028920 (2 * (n + 1) - 1) - 1

end

end A104706.P7774184165542741588

/-! ## A104706.P15885338511391532722

`A023443(A028920(2*n+1))`
-/

namespace A104706.P15885338511391532722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A028920 (2 * n + 1)).toNat

end

end A104706.P15885338511391532722

/-!
# A104708: Product of number of involutions on n letters and number of partitions of n.

The programs for A104708, there is no canonical definition to state claims against.
-/

/-! ## A104708.P3531490317229649312

`A000085(n)*A000041(n)`
-/

namespace A104708.P3531490317229649312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000085 n * A000041 n

end

end A104708.P3531490317229649312

/-! ## A104708.P813509249973165361

`sqrt(A001255(n))*A000085(n)`
-/

namespace A104708.P813509249973165361
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) * (A000085 n : ℝ)

end

end A104708.P813509249973165361

/-! ## A104708.P13160558328666880149

`∑[A002865(n)]*A000085(n)`
-/

namespace A104708.P13160558328666880149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000085 n

end

end A104708.P13160558328666880149

/-! ## A104708.P1947221538932520202

`A000041(n)*A099020(∑[n])`
-/

namespace A104708.P1947221538932520202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n * A099020 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A104708.P1947221538932520202

/-! ## A104708.P1135331263994640341

`A000085(n)*A238343(∑[n])`
-/

namespace A104708.P1135331263994640341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000085 n * A238343 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A104708.P1135331263994640341

/-! ## A104708.P909143337587816431

`(A000065(n)+1)*A000085(n)`
-/

namespace A104708.P909143337587816431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000065 n + 1) * A000085 n

end

end A104708.P909143337587816431

/-! ## A104708.P9789541557098568452

`A000085(n)*A100824(2*n)`
-/

namespace A104708.P9789541557098568452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000085 n * A100824 (2 * n)

end

end A104708.P9789541557098568452

/-! ## A104708.P9615871598609403497

`A000085(n)/2*A139582(n)`
-/

namespace A104708.P9615871598609403497
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000085 n : ℚ) / 2 * (A139582 n : ℚ)

end

end A104708.P9615871598609403497

/-! ## A104708.P12029438673914620455

`∑[A002865(n)]*A099020(∑[n])`
-/

namespace A104708.P12029438673914620455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A099020 (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A104708.P12029438673914620455

/-! ## A104708.P9212347073538986684

`A162970(n+2)/∑[n+1]*A000041(n)`
-/

namespace A104708.P9212347073538986684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162970 (n + 2) : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) * (A000041 n : ℚ)

end

end A104708.P9212347073538986684

/-! ## A104708.P12746670797792813184

`(A046682(n)+A000701(n))*A000085(n)`
-/

namespace A104708.P12746670797792813184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A046682 n + A000701 n) * A000085 n

end

end A104708.P12746670797792813184

/-! ## A104708.P4076625963296013456

`(A047967(n)+A000009(n))*A000085(n)`
-/

namespace A104708.P4076625963296013456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047967 n + A000009 n) * A000085 n

end

end A104708.P4076625963296013456

/-! ## A104708.P9052829650515033635

`(A027193(n)+A027187(n))*A000085(n)`
-/

namespace A104708.P9052829650515033635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A027193 n + A027187 n) * A000085 n

end

end A104708.P9052829650515033635

/-! ## A104708.P11486225188184886275

`(A295341(n)+A000726(n))*A000085(n)`
-/

namespace A104708.P11486225188184886275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A295341 n + A000726 n) * A000085 n

end

end A104708.P11486225188184886275

/-! ## A104708.P13279069641759072958

`(A239262(n)+A239260(n))*A000085(n)`
-/

namespace A104708.P13279069641759072958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A239262 n + A239260 n) * A000085 n

end

end A104708.P13279069641759072958

/-! ## A104708.P10574533215386121979

`(A332281(n)+A332280(n))*A000085(n)`
-/

namespace A104708.P10574533215386121979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A332281 n + A332280 n) * A000085 n

end

end A104708.P10574533215386121979

/-! ## A104708.P12074745477739811261

`(A332284(n)+A332283(n))*A000085(n)`
-/

namespace A104708.P12074745477739811261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A332284 n + A332283 n) * A000085 n

end

end A104708.P12074745477739811261

/-! ## A104708.P2352290947749459816

`(A168015(n)-A168014(n))*A000085(n)`
-/

namespace A104708.P2352290947749459816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A168015 n - A168014 n) * A000085 n

end

end A104708.P2352290947749459816

/-!
# A104709: Triangle read by rows: T(n,k) = Sum_{j=0..n} 2^(n-j)*binomial(j,k) for n >= 0 and 0 <= k <= n; also, Riordan array (1/((1-x)*(1-2*x)), x/(1-x)).

The programs for A104709, the canonical program `A104709.P10191258138959971918` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104709 has offset 0).

The definition of A104709 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A104709.P10191258138959971918

`3*T(n-1,k)+T(n-1,k-1)-2*T(n-2,k)-2*T(n-2,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104709

/-- `3*T(n-1,k)+T(n-1,k-1)-2*T(n-2,k)-2*T(n-2,k-1)` -/
def P10191258138959971918.Spec : Prop :=
  ∀ n, P10191258138959971918.a n = A104709 n

theorem P10191258138959971918.correct : P10191258138959971918.Spec := by
  intro n
  simp only [A104709]

end A104709

/-! ## A104709.P3977152111686483299

`C(row(n), col(n))+2*T(n-1,k)` with `a(0)=1`
-/

namespace A104709.P3977152111686483299
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) + 2 * SequenceMachineLib.triUp a n

end

end A104709.P3977152111686483299

namespace A104709

/-- `C(row(n), col(n))+2*T(n-1,k)` -/
def P3977152111686483299.Spec : Prop :=
  ∀ n, (P3977152111686483299.a n : ℤ) = A104709 n

end A104709

/-! ## A104709.P9697872648579259841

`C(row(n), col(n))+T(n-1,k)+T(n-1,k)` with `a(0)=1`
-/

namespace A104709.P9697872648579259841
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) + SequenceMachineLib.triUp a n + SequenceMachineLib.triUp a n

end

end A104709.P9697872648579259841

namespace A104709

/-- `C(row(n), col(n))+T(n-1,k)+T(n-1,k)` -/
def P9697872648579259841.Spec : Prop :=
  ∀ n, (P9697872648579259841.a n : ℤ) = A104709 n

end A104709

/-! ## A104709.P2741697523848557986

`C(row(n), col(n))-(T(n-1,k)-3*T(n-1,k))` with `a(0)=1`
-/

namespace A104709.P2741697523848557986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) - (SequenceMachineLib.triUp a n - 3 * SequenceMachineLib.triUp a n)

end

end A104709.P2741697523848557986

namespace A104709

/-- `C(row(n), col(n))-(T(n-1,k)-3*T(n-1,k))` -/
def P2741697523848557986.Spec : Prop :=
  ∀ n, P2741697523848557986.a n = A104709 n

end A104709

/-! ## A104709.P17477641234235221909

`T(n-1,k-1)+T(n-1,k)+2*(T(n-1,k)-(T(n-2,k-1)+T(n-2,k)))` with `a(0)=1`
-/

namespace A104709.P17477641234235221909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + 2 * (SequenceMachineLib.triUp a n - (SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp2 a n))

end

end A104709.P17477641234235221909

namespace A104709

/-- `T(n-1,k-1)+T(n-1,k)+2*(T(n-1,k)-(T(n-2,k-1)+T(n-2,k)))` -/
def P17477641234235221909.Spec : Prop :=
  ∀ n, P17477641234235221909.a n = A104709 n

end A104709

/-! ## A104709.P2647904888186144332

`abs(A110814(n))`
-/

namespace A104709.P2647904888186144332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A110814 n|

end

end A104709.P2647904888186144332

namespace A104709

/-- `abs(A110814(n))` -/
def P2647904888186144332.Spec : Prop :=
  ∀ n, P2647904888186144332.a n = A104709 n

end A104709

/-! ## A104709.P12815197067085567270

`A140513(n)-A054143(n)`
-/

namespace A104709.P12815197067085567270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140513 n - A054143 n

end

end A104709.P12815197067085567270

namespace A104709

/-- `A140513(n)-A054143(n)` -/
def P12815197067085567270.Spec : Prop :=
  ∀ n, P12815197067085567270.a n = A104709 n

end A104709

/-! ## A104709.P10205808672039078819

`A097807(n)*A110814(n)`
-/

namespace A104709.P10205808672039078819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A110814 n

end

end A104709.P10205808672039078819

namespace A104709

/-- `A097807(n)*A110814(n)` -/
def P10205808672039078819.Spec : Prop :=
  ∀ n, P10205808672039078819.a n = A104709 n

end A104709

/-! ## A104709.P5670212712735868270

`gcd(A000038(n), A110814(n))`
-/

namespace A104709.P5670212712735868270
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A110814 n)

end

end A104709.P5670212712735868270

namespace A104709

/-- `gcd(A000038(n), A110814(n))` -/
def P5670212712735868270.Spec : Prop :=
  ∀ n, (P5670212712735868270.a n : ℤ) = A104709 n

end A104709

/-! ## A104709.P16140107558628223016

`lcm(A020985(n), A110814(n))`
-/

namespace A104709.P16140107558628223016
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A110814 n)

end

end A104709.P16140107558628223016

namespace A104709

/-- `lcm(A020985(n), A110814(n))` -/
def P16140107558628223016.Spec : Prop :=
  ∀ n, (P16140107558628223016.a n : ℤ) = A104709 n

end A104709

/-! ## A104709.P3318383202330582670

`2*A055248(n)-A007318(n)`
-/

namespace A104709.P3318383202330582670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055248 n - A007318 n

end

end A104709.P3318383202330582670

namespace A104709

/-- `2*A055248(n)-A007318(n)` -/
def P3318383202330582670.Spec : Prop :=
  ∀ n, P3318383202330582670.a n = A104709 n

end A104709

/-! ## A104709.P7763127412730645912

`2*A137688(n)-A054143(n)`
-/

namespace A104709.P7763127412730645912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A137688 n - A054143 n

end

end A104709.P7763127412730645912

namespace A104709

/-- `2*A137688(n)-A054143(n)` -/
def P7763127412730645912.Spec : Prop :=
  ∀ n, P7763127412730645912.a n = A104709 n

end A104709

/-! ## A104709.P5897455783219115226

`A098354(n+1)-A204206(n+1)`
-/

namespace A104709.P5897455783219115226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098354 (n + 1) - A204206 (n + 1)

end

end A104709.P5897455783219115226

namespace A104709

/-- `A098354(n+1)-A204206(n+1)` -/
def P5897455783219115226.Spec : Prop :=
  ∀ n, P5897455783219115226.a n = A104709 n

end A104709

/-! ## A104709.P3966368928273246375

`2*A129689(n+1)-A112467(n)`
-/

namespace A104709.P3966368928273246375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A129689 (n + 1) - A112467 n

end

end A104709.P3966368928273246375

namespace A104709

/-- `2*A129689(n+1)-A112467(n)` -/
def P3966368928273246375.Spec : Prop :=
  ∀ n, P3966368928273246375.a n = A104709 n

end A104709

/-! ## A104709.P1427582025591144774

`2*A102363(n)-A204203(n+1)`
-/

namespace A104709.P1427582025591144774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A102363 n - A204203 (n + 1)

end

end A104709.P1427582025591144774

namespace A104709

/-- `2*A102363(n)-A204203(n+1)` -/
def P1427582025591144774.Spec : Prop :=
  ∀ n, P1427582025591144774.a n = A104709 n

end A104709

/-! ## A104709.P10978512834463959570

`2*A140513(n)-A204206(n+1)`
-/

namespace A104709.P10978512834463959570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A140513 n - A204206 (n + 1)

end

end A104709.P10978512834463959570

namespace A104709

/-- `2*A140513(n)-A204206(n+1)` -/
def P10978512834463959570.Spec : Prop :=
  ∀ n, P10978512834463959570.a n = A104709 n

end A104709

/-! ## A104709.P13548603414581501359

`A055248(n)+A102363(n)-A054143(n)`
-/

namespace A104709.P13548603414581501359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055248 n + (A102363 n - A054143 n)

end

end A104709.P13548603414581501359

namespace A104709

/-- `A055248(n)+A102363(n)-A054143(n)` -/
def P13548603414581501359.Spec : Prop :=
  ∀ n, P13548603414581501359.a n = A104709 n

end A104709

/-! ## A104709.P16395274099350968278

`A054143(A061579(n))`
-/

namespace A104709.P16395274099350968278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054143 (A061579 n).toNat

end

end A104709.P16395274099350968278

namespace A104709

/-- `A054143(A061579(n))` -/
def P16395274099350968278.Spec : Prop :=
  ∀ n, P16395274099350968278.a n = A104709 n

end A104709

/-! ## A104709.P12504076685453638997

`A055248(A014132(n+1))`
-/

namespace A104709.P12504076685453638997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055248 (A014132 (n + 1)).toNat

end

end A104709.P12504076685453638997

namespace A104709

/-- `A055248(A014132(n+1))` -/
def P12504076685453638997.Spec : Prop :=
  ∀ n, P12504076685453638997.a n = A104709 n

end A104709

/-! ## A104709.P2038165438843490246

`A130300(A080036(n+1))`
-/

namespace A104709.P2038165438843490246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130300 (A080036 (n + 1)).toNat

end

end A104709.P2038165438843490246

namespace A104709

/-- `A130300(A080036(n+1))` -/
def P2038165438843490246.Spec : Prop :=
  ∀ n, P2038165438843490246.a n = A104709 n

end A104709

/-!
# A104710: Triangle read by rows: reversed partial sums of Narayana triangle rows.

The programs for A104710, the canonical program `A104710.P7866798058621033882` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104710 has offset 1).

The definition of A104710 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A104710.P7866798058621033882

`A349740((n-comp[∑[n]])²-comp[∑[n]])`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A104710

/-- `A349740((n-comp[∑[n]])²-comp[∑[n]])` -/
def P7866798058621033882.Spec : Prop :=
  ∀ n, P7866798058621033882.a n = A104710 (n + 1)

theorem P7866798058621033882.correct : P7866798058621033882.Spec := by
  intro n
  simp only [A104710, Nat.add_sub_cancel]

end A104710

/-! ## A104710.P14300323766977982639

`A039598(n)-A008683(A235421(n+1))`
-/

namespace A104710.P14300323766977982639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039598 n - A008683 (A235421 (n + 1)).toNat

end

end A104710.P14300323766977982639

namespace A104710

/-- `A039598(n)-A008683(A235421(n+1))` -/
def P14300323766977982639.Spec : Prop :=
  ∀ n, P14300323766977982639.a n = A104710 (n + 1)

end A104710

/-! ## A104710.P16941593426006161770

`A126216(n+1)-A304704(A113370(n))`
-/

namespace A104710.P16941593426006161770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126216 (n + 1) - A304704 (A113370 n).toNat

end

end A104710.P16941593426006161770

namespace A104710

/-- `A126216(n+1)-A304704(A113370(n))` -/
def P16941593426006161770.Spec : Prop :=
  ∀ n, P16941593426006161770.a n = A104710 (n + 1)

end A104710

/-!
# A104711: Triangle T(n,m) = sum_{k=m..n} A001263(k,m).

The programs for A104711, the canonical program `A104711.P15861428481881171303` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104711 has offset 1).

The definition of A104711 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A104711.P15861428481881171303

`A001263(1+n)+T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A104711

/-- `A001263(1+n)+T(n-1,k)` -/
def P15861428481881171303.Spec : Prop :=
  ∀ n, P15861428481881171303.a n = A104711 (n + 1)

theorem P15861428481881171303.correct : P15861428481881171303.Spec := by
  intro n
  simp only [A104711, Nat.add_sub_cancel]

end A104711

/-! ## A104711.P3174294968091580381

`T(n-1,k)+ceil(A174124(n)/2)` with `a(0)=1`
-/

namespace A104711.P3174294968091580381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + ⌈(A174124 n : ℚ) / 2⌉

end

end A104711.P3174294968091580381

namespace A104711

/-- `T(n-1,k)+ceil(A174124(n)/2)` -/
def P3174294968091580381.Spec : Prop :=
  ∀ n, P3174294968091580381.a n = A104711 (n + 1)

end A104711

/-! ## A104711.P9099449921508594623

`T(n-1,k)+ceil(A132787(n+1)/2)` with `a(0)=1`
-/

namespace A104711.P9099449921508594623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + ⌈(A132787 (n + 1) : ℚ) / 2⌉

end

end A104711.P9099449921508594623

namespace A104711

/-- `T(n-1,k)+ceil(A132787(n+1)/2)` -/
def P9099449921508594623.Spec : Prop :=
  ∀ n, P9099449921508594623.a n = A104711 (n + 1)

end A104711

/-! ## A104711.P1258837326524097055

`T(n-1,k)+A174124(n)/A154325(n)` with `a(0)=1`
-/

namespace A104711.P1258837326524097055
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (A174124 n : ℚ) / (A154325 n : ℚ)

end

end A104711.P1258837326524097055

namespace A104711

/-- `T(n-1,k)+A174124(n)/A154325(n)` -/
def P1258837326524097055.Spec : Prop :=
  ∀ n, P1258837326524097055.a n = (A104711 (n + 1) : ℚ)

end A104711

/-! ## A104711.P3818110566901054622

`T(n-1,k)+A132789(n+1)-A014473(n)` with `a(0)=1`
-/

namespace A104711.P3818110566901054622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (A132789 (n + 1) - A014473 n)

end

end A104711.P3818110566901054622

namespace A104711

/-- `T(n-1,k)+A132789(n+1)-A014473(n)` -/
def P3818110566901054622.Spec : Prop :=
  ∀ n, P3818110566901054622.a n = A104711 (n + 1)

end A104711

/-! ## A104711.P4128774541000838471

`T(n-1,k)+A103371(n)/A004736(n+1)` with `a(0)=1`
-/

namespace A104711.P4128774541000838471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (A103371 n : ℚ) / (A004736 (n + 1) : ℚ)

end

end A104711.P4128774541000838471

namespace A104711

/-- `T(n-1,k)+A103371(n)/A004736(n+1)` -/
def P4128774541000838471.Spec : Prop :=
  ∀ n, P4128774541000838471.a n = (A104711 (n + 1) : ℚ)

end A104711

/-! ## A104711.P3965570013816690399

`T(n-1,k)+A128821(n+1)/A099375(n)` with `a(0)=1`
-/

namespace A104711.P3965570013816690399
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (A128821 (n + 1) : ℚ) / (A099375 n : ℚ)

end

end A104711.P3965570013816690399

namespace A104711

/-- `T(n-1,k)+A128821(n+1)/A099375(n)` -/
def P3965570013816690399.Spec : Prop :=
  ∀ n, P3965570013816690399.a n = (A104711 (n + 1) : ℚ)

end A104711

/-! ## A104711.P12678569506813478169

`T(n-1,k)+gcd(A073423(n), A132808(n+1))` with `a(0)=1`
-/

namespace A104711.P12678569506813478169
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + Int.gcd (A073423 n) (A132808 (n + 1))

end

end A104711.P12678569506813478169

namespace A104711

/-- `T(n-1,k)+gcd(A073423(n), A132808(n+1))` -/
def P12678569506813478169.Spec : Prop :=
  ∀ n, (P12678569506813478169.a n : ℤ) = A104711 (n + 1)

end A104711

/-! ## A104711.P12865640523684798431

`T(n-1,k)+A007318(n)/A002260(n+1)*A074909(n)` with `a(0)=1`
-/

namespace A104711.P12865640523684798431
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (A007318 n : ℚ) / (A002260 (n + 1) : ℚ) * (A074909 n : ℚ)

end

end A104711.P12865640523684798431

namespace A104711

/-- `T(n-1,k)+A007318(n)/A002260(n+1)*A074909(n)` -/
def P12865640523684798431.Spec : Prop :=
  ∀ n, P12865640523684798431.a n = (A104711 (n + 1) : ℚ)

end A104711

/-! ## A104711.P5790380814174061580

`A131198(lt[col(n), row(n)])+T(n-1,k)` with `a(0)=1`
-/

namespace A104711.P5790380814174061580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A131198 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n) + SequenceMachineLib.triUp a n

end

end A104711.P5790380814174061580

namespace A104711

/-- `A131198(lt[col(n), row(n)])+T(n-1,k)` -/
def P5790380814174061580.Spec : Prop :=
  ∀ n, P5790380814174061580.a n = A104711 (n + 1)

end A104711

/-! ## A104711.P17377460644020225548

`A090181(comp[∑[n]])+T(n-1,k)` with `a(0)=1`
-/

namespace A104711.P17377460644020225548
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A090181 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) + SequenceMachineLib.triUp a n

end

end A104711.P17377460644020225548

namespace A104711

/-- `A090181(comp[∑[n]])+T(n-1,k)` -/
def P17377460644020225548.Spec : Prop :=
  ∀ n, P17377460644020225548.a n = A104711 (n + 1)

end A104711

/-!
# A104712: Pascal's triangle, with the first two columns removed.

The programs for A104712, the canonical program `A104712.P10143839810234990376` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104712 has offset 2).

The definition of A104712 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A104712.P10143839810234990376

`3*T(n-1,k)+T(n-1,k-1)-3*T(n-2,k)-2*T(n-2,k-1)+T(row(n)-3, col(n))+T(row(n)-3, col(n)-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104712

/-- `3*T(n-1,k)+T(n-1,k-1)-3*T(n-2,k)-2*T(n-2,k-1)+T(row(n)-3, col(n))+T(row(n)-3, col(n)-1)` -/
def P10143839810234990376.Spec : Prop :=
  ∀ n, P10143839810234990376.a n = A104712 (n + 2)

theorem P10143839810234990376.correct : P10143839810234990376.Spec := by
  intro n
  simp only [A104712, Nat.add_sub_cancel]

end A104712

/-! ## A104712.P5557368682840588579

`C(row(n)+2, col(n)+2)`
-/

namespace A104712.P5557368682840588579
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n + 2) (SequenceMachineLib.triCol n + 2)

end

end A104712.P5557368682840588579

namespace A104712

/-- `C(row(n)+2, col(n)+2)` -/
def P5557368682840588579.Spec : Prop :=
  ∀ n, (P5557368682840588579.a n : ℤ) = A104712 (n + 2)

end A104712

/-! ## A104712.P1639362200938119911

`C(comp[∑[n]]-n, 2+col(n))`
-/

namespace A104712.P1639362200938119911
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat (2 + SequenceMachineLib.triCol n)

end

end A104712.P1639362200938119911

namespace A104712

/-- `C(comp[∑[n]]-n, 2+col(n))` -/
def P1639362200938119911.Spec : Prop :=
  ∀ n, (P1639362200938119911.a n : ℤ) = A104712 (n + 2)

end A104712

/-! ## A104712.P13499082830235907001

`C(row(n)+2, C(row(n)+2, 2)-(n+1))`
-/

namespace A104712.P13499082830235907001
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n + 2) ((Nat.choose (SequenceMachineLib.triRow n + 2) 2 : ℤ) - (n + 1 : ℤ)).toNat

end

end A104712.P13499082830235907001

namespace A104712

/-- `C(row(n)+2, C(row(n)+2, 2)-(n+1))` -/
def P13499082830235907001.Spec : Prop :=
  ∀ n, (P13499082830235907001.a n : ℤ) = A104712 (n + 2)

end A104712

/-! ## A104712.P10491770797051420520

`C(comp[a(n-1)+n]-n, col(n)+2)` with `a(0)=0, a(1)=1`
-/

namespace A104712.P10491770797051420520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat (SequenceMachineLib.triCol n + 2)

end

end A104712.P10491770797051420520

namespace A104712

/-- `C(comp[a(n-1)+n]-n, col(n)+2)` -/
def P10491770797051420520.Spec : Prop :=
  ∀ n, (P10491770797051420520.a n : ℤ) = A104712 (n + 2)

end A104712

/-! ## A104712.P4113487045162248445

`round(sqrt(2*n+1))-round(sqrt(2*n))+T(n-1,k-1)+2*T(n-1,k)-(T(n-2,k-1)+T(n-2,k))` with `a(0)=1`
-/

namespace A104712.P4113487045162248445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ)) - SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) + (SequenceMachineLib.triUpLeft a n + 2 * SequenceMachineLib.triUp a n - (SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp2 a n))

end

end A104712.P4113487045162248445

namespace A104712

/-- `round(sqrt(2*n+1))-round(sqrt(2*n))+T(n-1,k-1)+2*T(n-1,k)-(T(n-2,k-1)+T(n-2,k))` -/
def P4113487045162248445.Spec : Prop :=
  ∀ n, P4113487045162248445.a n = A104712 (n + 2)

end A104712

/-! ## A104712.P11192548835036836853

`A135278(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A104712.P11192548835036836853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A135278 n + SequenceMachineLib.triUp a n

end

end A104712.P11192548835036836853

namespace A104712

/-- `A135278(n)+T(n-1,k)` -/
def P11192548835036836853.Spec : Prop :=
  ∀ n, P11192548835036836853.a n = A104712 (n + 2)

end A104712

/-! ## A104712.P5184430836280643368

`A074909(comp[∑[n]]+1)`
-/

namespace A104712.P5184430836280643368
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A104712.P5184430836280643368

namespace A104712

/-- `A074909(comp[∑[n]]+1)` -/
def P5184430836280643368.Spec : Prop :=
  ∀ n, P5184430836280643368.a n = A104712 (n + 2)

end A104712

/-! ## A104712.P1121493752849862998

`A194118(n)-A209518(n)`
-/

namespace A104712.P1121493752849862998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194118 n - A209518 n

end

end A104712.P1121493752849862998

namespace A104712

/-- `A194118(n)-A209518(n)` -/
def P1121493752849862998.Spec : Prop :=
  ∀ n, P1121493752849862998.a n = A104712 (n + 2)

end A104712

/-! ## A104712.P17317956594220871213

`A348539(n)/A209518(n)`
-/

namespace A104712.P17317956594220871213
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348539 n : ℚ) / (A209518 n : ℚ)

end

end A104712.P17317956594220871213

namespace A104712

/-- `A348539(n)/A209518(n)` -/
def P17317956594220871213.Spec : Prop :=
  ∀ n, P17317956594220871213.a n = (A104712 (n + 2) : ℚ)

end A104712

/-! ## A104712.P10666878036227525157

`A264357(n+1)+A007318(n)`
-/

namespace A104712.P10666878036227525157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264357 (n + 1) + A007318 n

end

end A104712.P10666878036227525157

namespace A104712

/-- `A264357(n+1)+A007318(n)` -/
def P10666878036227525157.Spec : Prop :=
  ∀ n, P10666878036227525157.a n = A104712 (n + 2)

end A104712

/-! ## A104712.P12787462022555744178

`(A135278(n)+A125165(n))/2`
-/

namespace A104712.P12787462022555744178
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135278 n + A125165 n : ℚ) / 2

end

end A104712.P12787462022555744178

namespace A104712

/-- `(A135278(n)+A125165(n))/2` -/
def P12787462022555744178.Spec : Prop :=
  ∀ n, P12787462022555744178.a n = (A104712 (n + 2) : ℚ)

end A104712

/-! ## A104712.P14545291080024247014

`A127717(n+1)/A002260(n+1)`
-/

namespace A104712.P14545291080024247014
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127717 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A104712.P14545291080024247014

namespace A104712

/-- `A127717(n+1)/A002260(n+1)` -/
def P14545291080024247014.Spec : Prop :=
  ∀ n, P14545291080024247014.a n = (A104712 (n + 2) : ℚ)

end A104712

/-! ## A104712.P8393777965278521263

`A168577(n+2)-A014410(n+2)`
-/

namespace A104712.P8393777965278521263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168577 (n + 2) - A014410 (n + 2)

end

end A104712.P8393777965278521263

namespace A104712

/-- `A168577(n+2)-A014410(n+2)` -/
def P8393777965278521263.Spec : Prop :=
  ∀ n, P8393777965278521263.a n = A104712 (n + 2)

end A104712

/-! ## A104712.P5217185239279480408

`2*A125165(n)-A125232(n+1)`
-/

namespace A104712.P5217185239279480408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A125165 n - A125232 (n + 1)

end

end A104712.P5217185239279480408

namespace A104712

/-- `2*A125165(n)-A125232(n+1)` -/
def P5217185239279480408.Spec : Prop :=
  ∀ n, P5217185239279480408.a n = A104712 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P5217185239279480408.correct : P5217185239279480408.Spec := by
  intro n
  simp only [A104712, Nat.add_sub_cancel, A104712.P5217185239279480408.a, A104712.P10143839810234990376.a, A125165, A125165.P14079360810527433002.a, A125232, A125232.P7385240608015978380.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A104712

/-! ## A104712.P16011899683222876377

`A007318(n)+A110813(n)-A131085(n)`
-/

namespace A104712.P16011899683222876377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A110813 n - A131085 n)

end

end A104712.P16011899683222876377

namespace A104712

/-- `A007318(n)+A110813(n)-A131085(n)` -/
def P16011899683222876377.Spec : Prop :=
  ∀ n, P16011899683222876377.a n = A104712 (n + 2)

end A104712

/-! ## A104712.P15439842018378076431

`A133804(n)+A133805(n)-A007318(n)`
-/

namespace A104712.P15439842018378076431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133804 n + (A133805 n - A007318 n)

end

end A104712.P15439842018378076431

namespace A104712

/-- `A133804(n)+A133805(n)-A007318(n)` -/
def P15439842018378076431.Spec : Prop :=
  ∀ n, P15439842018378076431.a n = A104712 (n + 2)

end A104712

/-! ## A104712.P10722448853102491373

`A074909(n+1)+A074909(n+1)-A131085(n)`
-/

namespace A104712.P10722448853102491373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 (n + 1) + (A074909 (n + 1) - A131085 n)

end

end A104712.P10722448853102491373

namespace A104712

/-- `A074909(n+1)+A074909(n+1)-A131085(n)` -/
def P10722448853102491373.Spec : Prop :=
  ∀ n, P10722448853102491373.a n = A104712 (n + 2)

end A104712

/-! ## A104712.P16877819622842739551

`A127717(n+1)/A127718(n+1)*A055248(n)`
-/

namespace A104712.P16877819622842739551
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127717 (n + 1) : ℚ) / (A127718 (n + 1) : ℚ) * (A055248 n : ℚ)

end

end A104712.P16877819622842739551

namespace A104712

/-- `A127717(n+1)/A127718(n+1)*A055248(n)` -/
def P16877819622842739551.Spec : Prop :=
  ∀ n, P16877819622842739551.a n = (A104712 (n + 2) : ℚ)

end A104712

/-! ## A104712.P4972857646680137580

`A014410(n+3)-A003057(n+2)*A023531(n)`
-/

namespace A104712.P4972857646680137580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014410 (n + 3) - A003057 (n + 2) * A023531 n

end

end A104712.P4972857646680137580

namespace A104712

/-- `A014410(n+3)-A003057(n+2)*A023531(n)` -/
def P4972857646680137580.Spec : Prop :=
  ∀ n, P4972857646680137580.a n = A104712 (n + 2)

end A104712

/-!
# A104713: Triangle T(n,k) = binomial(n,k), read by rows, 3 <= k <=n .

The programs for A104713, the canonical program `A104713.P17662720385851673761` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104713 has offset 3).

The definition of A104713 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A104713.P10385349942187641688

`C(3+row(n), col(n)+3)`
-/

namespace A104713.P10385349942187641688
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 + SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n + 3)

end

end A104713.P10385349942187641688

namespace A104713

/-- `C(3+row(n), col(n)+3)` -/
def P10385349942187641688.Spec : Prop :=
  ∀ n, (P10385349942187641688.a n : ℤ) = A104713 (n + 3)

end A104713

/-! ## A104713.P2695577640229981375

`C(∑[abs(T(n-1,k))], col(n)+3)` with `a(0)=3, a(1)=1, a(2)=0`
-/

namespace A104713.P2695577640229981375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 1, 0] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) (SequenceMachineLib.triCol n + 3)

end

end A104713.P2695577640229981375

namespace A104713

/-- `C(∑[abs(T(n-1,k))], col(n)+3)` -/
def P2695577640229981375.Spec : Prop :=
  ∀ n, (P2695577640229981375.a n : ℤ) = A104713 (n + 3)

end A104713

/-! ## A104713.P2591878276612521771

`C(comp[∑[n]]-n+1, col(n)+3)`
-/

namespace A104713.P2591878276612521771
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ) + 1).toNat (SequenceMachineLib.triCol n + 3)

end

end A104713.P2591878276612521771

namespace A104713

/-- `C(comp[∑[n]]-n+1, col(n)+3)` -/
def P2591878276612521771.Spec : Prop :=
  ∀ n, (P2591878276612521771.a n : ℤ) = A104713 (n + 3)

end A104713

/-! ## A104713.P8412347059191698200

`A104712(2+n)+T(n-1,k)` with `a(0)=1`
-/

namespace A104713.P8412347059191698200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A104712 (2 + n) + SequenceMachineLib.triUp a n

end

end A104713.P8412347059191698200

namespace A104713

/-- `A104712(2+n)+T(n-1,k)` -/
def P8412347059191698200.Spec : Prop :=
  ∀ n, P8412347059191698200.a n = A104713 (n + 3)

end A104713

/-! ## A104713.P16065181187153487999

`A074909(lt[4, 2+T(n-1,k-1)]+1)` with `a(0)=1`
-/

namespace A104713.P16065181187153487999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  2 + SequenceMachineLib.triUpLeft f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A104713.P16065181187153487999

namespace A104713

/-- `A074909(lt[4, 2+T(n-1,k-1)]+1)` -/
def P16065181187153487999.Spec : Prop :=
  ∀ n, P16065181187153487999.a n = A104713 (n + 3)

end A104713

/-! ## A104713.P17662720385851673761

`C(A002024(n+1)+2, A025581(n))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A104713

/-- `C(A002024(n+1)+2, A025581(n))` -/
def P17662720385851673761.Spec : Prop :=
  ∀ n, (P17662720385851673761.a n : ℤ) = A104713 (n + 3)

theorem P17662720385851673761.correct : P17662720385851673761.Spec := by
  intro n
  simp only [A104713, Nat.add_sub_cancel]

end A104713

/-! ## A104713.P14278490174294853117

`A104712(2+comp[∑[n]])`
-/

namespace A104713.P14278490174294853117
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104712 (2 + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A104713.P14278490174294853117

namespace A104713

/-- `A104712(2+comp[∑[n]])` -/
def P14278490174294853117.Spec : Prop :=
  ∀ n, P14278490174294853117.a n = A104713 (n + 3)

end A104713

/-! ## A104713.P16856744843350383449

`A007318(lt[2, col(n)])`
-/

namespace A104713.P16856744843350383449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A104713.P16856744843350383449

namespace A104713

/-- `A007318(lt[2, col(n)])` -/
def P16856744843350383449.Spec : Prop :=
  ∀ n, P16856744843350383449.a n = A104713 (n + 3)

end A104713

/-! ## A104713.P2393996289033998546

`A153861(lt[3*T(n-1,k), 2])` with `a(0)=7, a(1)=15, a(2)=23, a(3)=31`
-/

namespace A104713.P2393996289033998546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 15, 23, 31] fun n f1 =>
  3 * SequenceMachineLib.triUp f1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153861 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A104713.P2393996289033998546

namespace A104713

/-- `A153861(lt[3*T(n-1,k), 2])` -/
def P2393996289033998546.Spec : Prop :=
  ∀ n, P2393996289033998546.a n = A104713 (n + 3)

end A104713

/-! ## A104713.P16643431668329299209

`A135278(lt[1, A007318(n)]+1)`
-/

namespace A104713.P16643431668329299209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135278 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A104713.P16643431668329299209

namespace A104713

/-- `A135278(lt[1, A007318(n)]+1)` -/
def P16643431668329299209.Spec : Prop :=
  ∀ n, P16643431668329299209.a n = A104713 (n + 3)

end A104713

/-! ## A104713.P9808950257097246104

`sqrt(A008459(lt[2, col(n)]))`
-/

namespace A104713.P9808950257097246104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n) : ℝ)

end

end A104713.P9808950257097246104

namespace A104713

/-- `sqrt(A008459(lt[2, col(n)]))` -/
def P9808950257097246104.Spec : Prop :=
  ∀ n, P9808950257097246104.a n = (A104713 (n + 3) : ℝ)

end A104713

/-! ## A104713.P9162519695770360730

`A143497(n+2)/A094587(n)`
-/

namespace A104713.P9162519695770360730
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143497 (n + 2) : ℚ) / (A094587 n : ℚ)

end

end A104713.P9162519695770360730

namespace A104713

/-- `A143497(n+2)/A094587(n)` -/
def P9162519695770360730.Spec : Prop :=
  ∀ n, P9162519695770360730.a n = (A104713 (n + 3) : ℚ)

end A104713

/-!
# A104714: Greatest common divisor of a Fibonacci number and its index.

The programs for A104714, the canonical program `A104714.P3939111547358435727` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104714 has offset 0).

The definition of A104714 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A104714.P3939111547358435727

`gcd(A000045(n), n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A104714

/-- `gcd(A000045(n), n)` -/
def P3939111547358435727.Spec : Prop :=
  ∀ n, (P3939111547358435727.a n : ℤ) = A104714 n

theorem P3939111547358435727.correct : P3939111547358435727.Spec := by
  intro n
  simp only [A104714]

end A104714

/-! ## A104714.P16398320142299671293

`n/A270313(A028310(n))`
-/

namespace A104714.P16398320142299671293
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A270313 (A028310 n).toNat : ℚ)

end

end A104714.P16398320142299671293

namespace A104714

/-- `n/A270313(A028310(n))` -/
def P16398320142299671293.Spec : Prop :=
  ∀ n, P16398320142299671293.a n = (A104714 n : ℚ)

end A104714

/-! ## A104714.P4198745095823598452

`n/A270313(A065033(2*n))`
-/

namespace A104714.P4198745095823598452
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A270313 (A065033 (2 * n)).toNat : ℚ)

end

end A104714.P4198745095823598452

namespace A104714

/-- `n/A270313(A065033(2*n))` -/
def P4198745095823598452.Spec : Prop :=
  ∀ n, P4198745095823598452.a n = (A104714 n : ℚ)

end A104714

/-! ## A104714.P12132707162340173644

`gcd(lcm(2, n), A167808(n))`
-/

namespace A104714.P12132707162340173644
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.lcm 2 n : ℤ) (A167808 n)

end

end A104714.P12132707162340173644

namespace A104714

/-- `gcd(lcm(2, n), A167808(n))` -/
def P12132707162340173644.Spec : Prop :=
  ∀ n, (P12132707162340173644.a n : ℤ) = A104714 n

end A104714

/-! ## A104714.P7355008370131874516

`gcd(15*n, A167816(n))`
-/

namespace A104714.P7355008370131874516
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (15 * n : ℤ) (A167816 n)

end

end A104714.P7355008370131874516

namespace A104714

/-- `gcd(15*n, A167816(n))` -/
def P7355008370131874516.Spec : Prop :=
  ∀ n, (P7355008370131874516.a n : ℤ) = A104714 n

end A104714

/-! ## A104714.P6290699555080396516

`gcd(A014283(n), A038608(n))`
-/

namespace A104714.P6290699555080396516
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A014283 n) (A038608 n)

end

end A104714.P6290699555080396516

namespace A104714

/-- `gcd(A014283(n), A038608(n))` -/
def P6290699555080396516.Spec : Prop :=
  ∀ n, (P6290699555080396516.a n : ℤ) = A104714 n

end A104714

/-! ## A104714.P6279275765595410120

`gcd(A022998(n), A065220(n))`
-/

namespace A104714.P6279275765595410120
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A022998 n) (A065220 n)

end

end A104714.P6279275765595410120

namespace A104714

/-- `gcd(A022998(n), A065220(n))` -/
def P6279275765595410120.Spec : Prop :=
  ∀ n, (P6279275765595410120.a n : ℤ) = A104714 n

end A104714

/-! ## A104714.P8708455676718949315

`gcd(A004932(n), A160536(n))`
-/

namespace A104714.P8708455676718949315
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004932 n) (A160536 n)

end

end A104714.P8708455676718949315

namespace A104714

/-- `gcd(A004932(n), A160536(n))` -/
def P8708455676718949315.Spec : Prop :=
  ∀ n, (P8708455676718949315.a n : ℤ) = A104714 n

end A104714

/-! ## A104714.P7663838209954583756

`gcd(A008587(n), A167808(n))`
-/

namespace A104714.P7663838209954583756
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008587 n) (A167808 n)

end

end A104714.P7663838209954583756

namespace A104714

/-- `gcd(A008587(n), A167808(n))` -/
def P7663838209954583756.Spec : Prop :=
  ∀ n, (P7663838209954583756.a n : ℤ) = A104714 n

end A104714

/-! ## A104714.P16048481422315314695

`gcd(A004934(n), A212272(n))`
-/

namespace A104714.P16048481422315314695
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004934 n) (A212272 n)

end

end A104714.P16048481422315314695

namespace A104714

/-- `gcd(A004934(n), A212272(n))` -/
def P16048481422315314695.Spec : Prop :=
  ∀ n, (P16048481422315314695.a n : ℤ) = A104714 n

end A104714

/-! ## A104714.P8947059833632060266

`gcd(A008607(n), A236191(n))`
-/

namespace A104714.P8947059833632060266
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008607 n) (A236191 n)

end

end A104714.P8947059833632060266

namespace A104714

/-- `gcd(A008607(n), A236191(n))` -/
def P8947059833632060266.Spec : Prop :=
  ∀ n, (P8947059833632060266.a n : ℤ) = A104714 n

end A104714

/-! ## A104714.P16378023193157034893

`gcd(1-A001611(n), A002062(n))`
-/

namespace A104714.P16378023193157034893
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 - A001611 n) (A002062 n)

end

end A104714.P16378023193157034893

namespace A104714

/-- `gcd(1-A001611(n), A002062(n))` -/
def P16378023193157034893.Spec : Prop :=
  ∀ n, (P16378023193157034893.a n : ℤ) = A104714 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16378023193157034893.correct : P16378023193157034893.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104714] [A104714.P16378023193157034893.a, A104714.P3939111547358435727.a] [A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a, A002062, A002062.P4072436808255348786.a]

end A104714

/-! ## A104714.P11717423520496115978

`gcd(A212272(n)+n, A181983(n))`
-/

namespace A104714.P11717423520496115978
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A212272 n + (n : ℤ)) (A181983 n)

end

end A104714.P11717423520496115978

namespace A104714

/-- `gcd(A212272(n)+n, A181983(n))` -/
def P11717423520496115978.Spec : Prop :=
  ∀ n, (P11717423520496115978.a n : ℤ) = A104714 n

end A104714

/-! ## A104714.P2027740049982385164

`gcd(A014682(2*n), A212804(n+1))`
-/

namespace A104714.P2027740049982385164
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A014682 (2 * n)) (A212804 (n + 1))

end

end A104714.P2027740049982385164

namespace A104714

/-- `gcd(A014682(2*n), A212804(n+1))` -/
def P2027740049982385164.Spec : Prop :=
  ∀ n, (P2027740049982385164.a n : ℤ) = A104714 n

end A104714

/-! ## A104714.P6304009296550720861

`gcd(A112053(n+1)+n, A001611(n)-1)`
-/

namespace A104714.P6304009296550720861
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A112053 (n + 1) + (n : ℤ)) (A001611 n - 1)

end

end A104714.P6304009296550720861

namespace A104714

/-- `gcd(A112053(n+1)+n, A001611(n)-1)` -/
def P6304009296550720861.Spec : Prop :=
  ∀ n, (P6304009296550720861.a n : ℤ) = A104714 n

end A104714

/-! ## A104714.P6810973505091372579

`gcd(A028242(2*n+1), A053602(2*n))`
-/

namespace A104714.P6810973505091372579
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A028242 (2 * n + 1)) (A053602 (2 * n))

end

end A104714.P6810973505091372579

namespace A104714

/-- `gcd(A028242(2*n+1), A053602(2*n))` -/
def P6810973505091372579.Spec : Prop :=
  ∀ n, (P6810973505091372579.a n : ℤ) = A104714 n

end A104714

/-! ## A104714.P2993672380042220081

`gcd(A103164(n), A333378(n))`
-/

namespace A104714.P2993672380042220081
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A103164 n) (A333378 n)

end

end A104714.P2993672380042220081

namespace A104714

/-- `gcd(A103164(n), A333378(n))` -/
def P2993672380042220081.Spec : Prop :=
  ∀ n, (P2993672380042220081.a n : ℤ) = A104714 n

end A104714

/-! ## A104714.P14773181070308745792

`gcd(A022088(n)+n, n²)`
-/

namespace A104714.P14773181070308745792
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A022088 n + (n : ℤ)) (n ^ 2 : ℤ)

end

end A104714.P14773181070308745792

namespace A104714

/-- `gcd(A022088(n)+n, n²)` -/
def P14773181070308745792.Spec : Prop :=
  ∀ n, (P14773181070308745792.a n : ℤ) = A104714 n

end A104714

/-! ## A104714.P3668579502442107261

`gcd(A022359(n)+n, A022359(n))`
-/

namespace A104714.P3668579502442107261
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A022359 n + (n : ℤ)) (A022359 n)

end

end A104714.P3668579502442107261

namespace A104714

/-- `gcd(A022359(n)+n, A022359(n))` -/
def P3668579502442107261.Spec : Prop :=
  ∀ n, (P3668579502442107261.a n : ℤ) = A104714 n

end A104714

/-! ## A104714.P7445081533241500350

`gcd(n², A094588(n))`
-/

namespace A104714.P7445081533241500350
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n ^ 2 : ℤ) (A094588 n)

end

end A104714.P7445081533241500350

namespace A104714

/-- `gcd(n², A094588(n))` -/
def P7445081533241500350.Spec : Prop :=
  ∀ n, (P7445081533241500350.a n : ℤ) = A104714 n

end A104714

/-!
# A104715: Triangle T(n,k) = (2*k-1)*A000217(n-k+1) read by rows, 1<=k<=n.

The programs for A104715, the canonical program `A104715.P11499440457511094450` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104715 has offset 1).

The definition of A104715 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(col(n)+1)-1)*A000217(row(n)+1-col(n))` (program `A104715.P11499440457511094450`, by `A104715.P11499440457511094450.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104715.P11499440457511094450

`(2*(col(n)+1)-1)*A000217(row(n)+1-col(n))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A104715

/-- `(2*(col(n)+1)-1)*A000217(row(n)+1-col(n))` -/
def P11499440457511094450.Spec : Prop :=
  ∀ n, P11499440457511094450.a n = A104715 (n + 1)

theorem P11499440457511094450.correct : P11499440457511094450.Spec := by
  intro n
  simp only [A104715, Nat.add_sub_cancel]

end A104715

/-! ## A104715.P16132757190507867135

`(2*(col(n)+1)-1)*A000217(row(n)-col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A104715.P16132757190507867135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (SequenceMachineLib.triCol n + 1) : ℤ) - 1) * A000217 ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1).toNat

end

end A104715.P16132757190507867135

namespace A104715

/-- `(2*(col(n)+1)-1)*A000217(row(n)-col(n)+1)` -/
def P16132757190507867135.Spec : Prop :=
  ∀ n, P16132757190507867135.a n = A104715 (n + 1)

end A104715

/-! ## A104715.P8704433551881812207

`(2*(col(n)+1)-1)*A000217(row(n)+1-(col(n)+1)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A104715.P8704433551881812207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (SequenceMachineLib.triCol n + 1) : ℤ) - 1) * A000217 ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ) + 1).toNat

end

end A104715.P8704433551881812207

namespace A104715

/-- `(2*(col(n)+1)-1)*A000217(row(n)+1-(col(n)+1)+1)` -/
def P8704433551881812207.Spec : Prop :=
  ∀ n, P8704433551881812207.a n = A104715 (n + 1)

end A104715

/-! ## A104715.P7924298304955446100

`2*(T(n-1,k)+col(n))+1-T(n-2,k)` with `a(0)=1`
-/

namespace A104715.P7924298304955446100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (SequenceMachineLib.triUp a n + (SequenceMachineLib.triCol n : ℤ)) + 1 - SequenceMachineLib.triUp2 a n

end

end A104715.P7924298304955446100

namespace A104715

/-- `2*(T(n-1,k)+col(n))+1-T(n-2,k)` -/
def P7924298304955446100.Spec : Prop :=
  ∀ n, P7924298304955446100.a n = A104715 (n + 1)

end A104715

/-! ## A104715.P8573340535389781746

`T(n-1,k)+(2*col(n)+1)*(row(n)+1-col(n))` with `a(0)=1`
-/

namespace A104715.P8573340535389781746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (2 * SequenceMachineLib.triCol n + 1 : ℤ) * ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A104715.P8573340535389781746

namespace A104715

/-- `T(n-1,k)+(2*col(n)+1)*(row(n)+1-col(n))` -/
def P8573340535389781746.Spec : Prop :=
  ∀ n, P8573340535389781746.a n = A104715 (n + 1)

end A104715

/-! ## A104715.P7018559241292247958

`(1+2*col(n))*A000217(row(n)+1-col(n))`
-/

namespace A104715.P7018559241292247958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + 2 * SequenceMachineLib.triCol n : ℤ) * A000217 (SequenceMachineLib.triRow n + 1 - SequenceMachineLib.triCol n)

end

end A104715.P7018559241292247958

namespace A104715

/-- `(1+2*col(n))*A000217(row(n)+1-col(n))` -/
def P7018559241292247958.Spec : Prop :=
  ∀ n, P7018559241292247958.a n = A104715 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P7018559241292247958.correct : P7018559241292247958.Spec := by
  intro n
  simp only [A104715, Nat.add_sub_cancel, A104715.P7018559241292247958.a, A104715.P11499440457511094450.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A104715

/-! ## A104715.P16885011429608534902

`(2*(n-C(∑[char[∑[n]]], 2))+1)*A000217(C(comp[∑[n]]-n, 2)-n)`
-/

namespace A104715.P16885011429608534902
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ)) + 1) * A000217 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n)

end

end A104715.P16885011429608534902

namespace A104715

/-- `(2*(n-C(∑[char[∑[n]]], 2))+1)*A000217(C(comp[∑[n]]-n, 2)-n)` -/
def P16885011429608534902.Spec : Prop :=
  ∀ n, P16885011429608534902.a n = A104715 (n + 1)

end A104715

/-! ## A104715.P17384592571379331995

`(A103218(n)+A101447(n))/2`
-/

namespace A104715.P17384592571379331995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103218 n + A101447 n : ℚ) / 2

end

end A104715.P17384592571379331995

namespace A104715

/-- `(A103218(n)+A101447(n))/2` -/
def P17384592571379331995.Spec : Prop :=
  ∀ n, P17384592571379331995.a n = (A104715 (n + 1) : ℚ)

end A104715

/-! ## A104715.P11158735043013185719

`abs(A122432(n)*A158405(n+1))`
-/

namespace A104715.P11158735043013185719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A122432 n * A158405 (n + 1)|

end

end A104715.P11158735043013185719

namespace A104715

/-- `abs(A122432(n)*A158405(n+1))` -/
def P11158735043013185719.Spec : Prop :=
  ∀ n, P11158735043013185719.a n = A104715 (n + 1)

end A104715

/-! ## A104715.P10643865446703779953

`A000217(A004736(n+1))*A158405(n+1)`
-/

namespace A104715.P10643865446703779953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A004736 (n + 1)).toNat * A158405 (n + 1)

end

end A104715.P10643865446703779953

namespace A104715

/-- `A000217(A004736(n+1))*A158405(n+1)` -/
def P10643865446703779953.Spec : Prop :=
  ∀ n, P10643865446703779953.a n = A104715 (n + 1)

end A104715

/-! ## A104715.P7913199377334819142

`A104633(n+1)+A213750(n+1)-A104634(n+1)`
-/

namespace A104715.P7913199377334819142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104633 (n + 1) + (A213750 (n + 1) - A104634 (n + 1))

end

end A104715.P7913199377334819142

namespace A104715

/-- `A104633(n+1)+A213750(n+1)-A104634(n+1)` -/
def P7913199377334819142.Spec : Prop :=
  ∀ n, P7913199377334819142.a n = A104715 (n + 1)

end A104715

/-!
# A104716: Triangle T(n,k) = (2k-3+4n)*(k-1-n)*(k-2-n)/6, 1<=k<=n.

The programs for A104716, the canonical program `A104716.P16250963704566436174` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104716 has offset 1).

The definition of A104716 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A104716.P16455100038291333814

`row(n)-2*col(n)+row(n)+2*(T(n-1,k)+row(n))+1-T(n-2,k)` with `a(0)=1`
-/

namespace A104716.P16455100038291333814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ) + ((SequenceMachineLib.triRow n : ℤ) + 2 * (SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n : ℤ)) + 1 - SequenceMachineLib.triUp2 a n)

end

end A104716.P16455100038291333814

namespace A104716

/-- `row(n)-2*col(n)+row(n)+2*(T(n-1,k)+row(n))+1-T(n-2,k)` -/
def P16455100038291333814.Spec : Prop :=
  ∀ n, P16455100038291333814.a n = A104716 (n + 1)

end A104716

/-! ## A104716.P8216811098568626215

`2*A104634(n+1)-abs(A122432(n))`
-/

namespace A104716.P8216811098568626215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A104634 (n + 1) - |A122432 n|

end

end A104716.P8216811098568626215

namespace A104716

/-- `2*A104634(n+1)-abs(A122432(n))` -/
def P8216811098568626215.Spec : Prop :=
  ∀ n, P8216811098568626215.a n = A104716 (n + 1)

end A104716

/-! ## A104716.P16250963704566436174

`2*A104634(n+1)-A000217(A004736(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A104716

/-- `2*A104634(n+1)-A000217(A004736(n+1))` -/
def P16250963704566436174.Spec : Prop :=
  ∀ n, P16250963704566436174.a n = A104716 (n + 1)

theorem P16250963704566436174.correct : P16250963704566436174.Spec := by
  intro n
  simp only [A104716, Nat.add_sub_cancel]

end A104716

/-! ## A104716.P872323940063336420

`A104634(n+1)+A193892(n)%A104634(n+1)`
-/

namespace A104716.P872323940063336420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104634 (n + 1) + Int.tmod (A193892 n) (A104634 (n + 1))

end

end A104716.P872323940063336420

namespace A104716

/-- `A104634(n+1)+A193892(n)%A104634(n+1)` -/
def P872323940063336420.Spec : Prop :=
  ∀ n, P872323940063336420.a n = A104716 (n + 1)

end A104716

/-! ## A104716.P15551249964566303383

`A104634(n+1)+A213750(n+1)-A104633(n+1)`
-/

namespace A104716.P15551249964566303383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104634 (n + 1) + (A213750 (n + 1) - A104633 (n + 1))

end

end A104716.P15551249964566303383

namespace A104716

/-- `A104634(n+1)+A213750(n+1)-A104633(n+1)` -/
def P15551249964566303383.Spec : Prop :=
  ∀ n, P15551249964566303383.a n = A104716 (n + 1)

end A104716

/-! ## A104716.P8913850402837320226

`A213500(A185868(n+1)+A025581(n))`
-/

namespace A104716.P8913850402837320226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213500 (A185868 (n + 1) + A025581 n).toNat

end

end A104716.P8913850402837320226

namespace A104716

/-- `A213500(A185868(n+1)+A025581(n))` -/
def P8913850402837320226.Spec : Prop :=
  ∀ n, P8913850402837320226.a n = A104716 (n + 1)

end A104716

/-! ## A104716.P2853911378479566861

`A008486(A104634(n+1))-A193976(n)`
-/

namespace A104716.P2853911378479566861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A104634 (n + 1)).toNat - A193976 n

end

end A104716.P2853911378479566861

namespace A104716

/-- `A008486(A104634(n+1))-A193976(n)` -/
def P2853911378479566861.Spec : Prop :=
  ∀ n, P2853911378479566861.a n = A104716 (n + 1)

end A104716

/-! ## A104716.P3100986473751235904

`A005408(A104634(n+1))-A000124(A004736(n+1))`
-/

namespace A104716.P3100986473751235904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A104634 (n + 1)).toNat - A000124 (A004736 (n + 1)).toNat

end

end A104716.P3100986473751235904

namespace A104716

/-- `A005408(A104634(n+1))-A000124(A004736(n+1))` -/
def P3100986473751235904.Spec : Prop :=
  ∀ n, P3100986473751235904.a n = A104716 (n + 1)

end A104716

/-!
# A104718: Concatenations of pairs of primes that differ by 8.

The programs for A104718, there is no canonical definition to state claims against.
-/

/-! ## A104718.P10306172466316044474

`A032613(A023202(1+n))`
-/

namespace A104718.P10306172466316044474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032613 (A023202 (1 + n)).toNat

end

end A104718.P10306172466316044474

/-!
# A104719: Concatenations of pairs of primes that differ by 10.

The programs for A104719, there is no canonical definition to state claims against.
-/

/-! ## A104719.P18222011915280920349

`A032613(A140445(Δ[n²]))+2`
-/

namespace A104719.P18222011915280920349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032613 (A140445 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat + 2

end

end A104719.P18222011915280920349

/-! ## A104719.P2192111575045295700

`2+A032613(A140445(2*n+1))`
-/

namespace A104719.P2192111575045295700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A032613 (A140445 (2 * n + 1)).toNat

end

end A104719.P2192111575045295700

/-!
# A104720: Expansion of g.f. 1/((1-x)*(1-x^2)*(1-10*x)).

The programs for A104720, the canonical program `A104720.P5781401691433012438` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104720 has offset 0).

The definition of A104720 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-11x+9x^2+11x^3-10x^4))` (program `A104720.P5781401691433012438`, by `A104720.P5781401691433012438.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104720.P5781401691433012438

`ogf(1/(1-11x+9x^2+11x^3-10x^4))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104720

/-- `ogf(1/(1-11x+9x^2+11x^3-10x^4))` -/
def P5781401691433012438.Spec : Prop :=
  ∀ n, P5781401691433012438.a n = A104720 n

theorem P5781401691433012438.correct : P5781401691433012438.Spec := by
  intro n
  simp only [A104720]

end A104720

/-! ## A104720.P13300028510681471147

`10*a(n-1)+(2*n+3+(-1)^n)/4` with `a(0)=1`
-/

namespace A104720.P13300028510681471147
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  10 * a (n - 1) + ((2 * n + 3 : ℤ) + (-1) ^ n : ℚ) / 4

end

end A104720.P13300028510681471147

namespace A104720

/-- `10*a(n-1)+(2*n+3+(-1)^n)/4` -/
def P13300028510681471147.Spec : Prop :=
  ∀ n, P13300028510681471147.a n = (A104720 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13300028510681471147.correct : P13300028510681471147.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104720, Nat.add_sub_cancel, A104720.P13300028510681471147.a, A104720.P5781401691433012438.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A104720

/-! ## A104720.P1070809479906683735

`1000*10^n/891+(-1)^n/44-(18*n+47)/324`
-/

namespace A104720.P1070809479906683735
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1000 * 10 ^ n : ℚ) / 891 + ((-1) ^ n : ℚ) / 44 - (18 * n + 47 : ℚ) / 324

end

end A104720.P1070809479906683735

namespace A104720

/-- `1000*10^n/891+(-1)^n/44-(18*n+47)/324` -/
def P1070809479906683735.Spec : Prop :=
  ∀ n, P1070809479906683735.a n = (A104720 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1070809479906683735.correct : P1070809479906683735.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104720, Nat.add_sub_cancel, A104720.P1070809479906683735.a, A104720.P5781401691433012438.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A104720

/-! ## A104720.P7433608662632463645

`∑[a(n-2)+10^n]` with `a(0)=1, a(1)=10`
-/

namespace A104720.P7433608662632463645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 10] fun n f1 =>
  f1 (n - 2) + 10 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104720.P7433608662632463645

namespace A104720

/-- `∑[a(n-2)+10^n]` -/
def P7433608662632463645.Spec : Prop :=
  ∀ n, (P7433608662632463645.a n : ℤ) = A104720 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7433608662632463645.correct : P7433608662632463645.Spec := by
  sequence_tactic Tactics.keepers_merged [A104720] [A104720.P7433608662632463645.f1, A104720.P7433608662632463645.a, A104720.P5781401691433012438.a] []

end A104720

/-! ## A104720.P5759308901501854443

`∑[∑[10^n-a(n-1)]]` with `a(0)=1`
-/

namespace A104720.P5759308901501854443
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  (10 ^ n : ℤ) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104720.P5759308901501854443

namespace A104720

/-- `∑[∑[10^n-a(n-1)]]` -/
def P5759308901501854443.Spec : Prop :=
  ∀ n, P5759308901501854443.a n = A104720 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P5759308901501854443.correct : P5759308901501854443.Spec := by
  sequence_tactic Tactics.offset_window_closers [A104720] [A104720.P5759308901501854443.f2, A104720.P5759308901501854443.f1, A104720.P5759308901501854443.a, A104720.P5781401691433012438.a] []

end A104720

/-! ## A104720.P6660514655189596835

`∑[∑[10*a(n-1)]-a(n-1)]` with `a(0)=1`
-/

namespace A104720.P6660514655189596835
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  10 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104720.P6660514655189596835

namespace A104720

/-- `∑[∑[10*a(n-1)]-a(n-1)]` -/
def P6660514655189596835.Spec : Prop :=
  ∀ n, P6660514655189596835.a n = A104720 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P6660514655189596835.correct : P6660514655189596835.Spec := by
  sequence_tactic Tactics.offset_window_closers [A104720] [A104720.P6660514655189596835.f2, A104720.P6660514655189596835.f1, A104720.P6660514655189596835.a, A104720.P5781401691433012438.a] []

end A104720

/-! ## A104720.P9427133691960697131

`∑[A056830(n+1)]`
-/

namespace A104720.P9427133691960697131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056830 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104720.P9427133691960697131

namespace A104720

/-- `∑[A056830(n+1)]` -/
def P9427133691960697131.Spec : Prop :=
  ∀ n, P9427133691960697131.a n = A104720 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9427133691960697131.correct : P9427133691960697131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104720] [A104720.P9427133691960697131.f1, A104720.P9427133691960697131.a, A104720.P5781401691433012438.a] [A056830, A056830.P3746001297207901051.a]

end A104720

/-! ## A104720.P9517620099709356995

`∑[A287742(2*n)]`
-/

namespace A104720.P9517620099709356995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287742 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104720.P9517620099709356995

namespace A104720

/-- `∑[A287742(2*n)]` -/
def P9517620099709356995.Spec : Prop :=
  ∀ n, P9517620099709356995.a n = A104720 n

end A104720

/-! ## A104720.P835524291078721742

`∑[∑[A015585(n+1)]]`
-/

namespace A104720.P835524291078721742
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015585 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104720.P835524291078721742

namespace A104720

/-- `∑[∑[A015585(n+1)]]` -/
def P835524291078721742.Spec : Prop :=
  ∀ n, P835524291078721742.a n = A104720 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P835524291078721742.correct : P835524291078721742.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104720] [A104720.P835524291078721742.f2, A104720.P835524291078721742.f1, A104720.P835524291078721742.a, A104720.P5781401691433012438.a] [A015585, A015585.P5435486550445830437.a]

end A104720

/-! ## A104720.P121943618867481106

`(A056830(n+1)+A014824(n+1))/2`
-/

namespace A104720.P121943618867481106
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056830 (n + 1) + A014824 (n + 1) : ℚ) / 2

end

end A104720.P121943618867481106

namespace A104720

/-- `(A056830(n+1)+A014824(n+1))/2` -/
def P121943618867481106.Spec : Prop :=
  ∀ n, P121943618867481106.a n = (A104720 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P121943618867481106.correct : P121943618867481106.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104720] [A104720.P121943618867481106.a, A104720.P5781401691433012438.a] [A014824, A014824.P10280532508089755097.a, A056830, A056830.P3746001297207901051.a]

end A104720

/-!
# A104721: Expansion of (1+x)^2/(1-4*x^2).

The programs for A104721, the canonical program `A104721.P3537255949525271532` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104721 has offset 0).

The definition of A104721 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x+x^2)/(1-4x^2))` (program `A104721.P3537255949525271532`, by `A104721.P3537255949525271532.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104721.P3537255949525271532

`ogf((1+2x+x^2)/(1-4x^2))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104721

/-- `ogf((1+2x+x^2)/(1-4x^2))` -/
def P3537255949525271532.Spec : Prop :=
  ∀ n, P3537255949525271532.a n = A104721 n

theorem P3537255949525271532.correct : P3537255949525271532.Spec := by
  intro n
  simp only [A104721]

end A104721

/-! ## A104721.P10192243541646603621

`record[4*T(n-1,k)]` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A104721.P10192243541646603621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 5] fun n f1 =>
  4 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A104721.P10192243541646603621

namespace A104721

/-- `record[4*T(n-1,k)]` -/
def P10192243541646603621.Spec : Prop :=
  ∀ n, (P10192243541646603621.a n : ℤ) = A104721 n

end A104721

/-! ## A104721.P6962066963942287555

`record[4*T(n-1,k-1)]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=5`
-/

namespace A104721.P6962066963942287555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 5] fun n f1 =>
  4 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A104721.P6962066963942287555

namespace A104721

/-- `record[4*T(n-1,k-1)]` -/
def P6962066963942287555.Spec : Prop :=
  ∀ n, (P6962066963942287555.a n : ℤ) = A104721 n

end A104721

/-! ## A104721.P3356784495834243995

`4*a(n-2)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A104721.P3356784495834243995
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  4 * a (n - 2)

end

end A104721.P3356784495834243995

namespace A104721

/-- `4*a(n-2)` -/
def P3356784495834243995.Spec : Prop :=
  ∀ n, (P3356784495834243995.a n : ℤ) = A104721 n

/-- Found by the tactic `generating_function`. -/
theorem P3356784495834243995.correct : P3356784495834243995.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104721, Nat.add_sub_cancel, A104721.P3356784495834243995.a, A104721.P3537255949525271532.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A104721

/-! ## A104721.P4844820171351578280

`a(n-2)/(1/2)²` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A104721.P4844820171351578280
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  a (n - 2) / ((1 : ℚ) / 2) ^ 2

end

end A104721.P4844820171351578280

namespace A104721

/-- `a(n-2)/(1/2)²` -/
def P4844820171351578280.Spec : Prop :=
  ∀ n, P4844820171351578280.a n = (A104721 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4844820171351578280.correct : P4844820171351578280.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104721, Nat.add_sub_cancel, A104721.P4844820171351578280.a, A104721.P3537255949525271532.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A104721

/-! ## A104721.P16411607287260525688

`floor(a(n-2)/(1-3/4))` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A104721.P16411607287260525688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  ⌊(a (n - 2) : ℚ) / (1 - (3 : ℚ) / 4)⌋

end

end A104721.P16411607287260525688

namespace A104721

/-- `floor(a(n-2)/(1-3/4))` -/
def P16411607287260525688.Spec : Prop :=
  ∀ n, P16411607287260525688.a n = A104721 n

end A104721

/-! ## A104721.P8015256129999680628

`a(n-2)+lcm(3, a(n-2))` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A104721.P8015256129999680628
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  a (n - 2) + Nat.lcm 3 (a (n - 2))

end

end A104721.P8015256129999680628

namespace A104721

/-- `a(n-2)+lcm(3, a(n-2))` -/
def P8015256129999680628.Spec : Prop :=
  ∀ n, (P8015256129999680628.a n : ℤ) = A104721 n

end A104721

/-! ## A104721.P7025772309058975004

`Δ[A136326(n)]`
-/

namespace A104721.P7025772309058975004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136326 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A104721.P7025772309058975004

namespace A104721

/-- `Δ[A136326(n)]` -/
def P7025772309058975004.Spec : Prop :=
  ∀ n, P7025772309058975004.a n = A104721 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7025772309058975004.correct : P7025772309058975004.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104721, Nat.add_sub_cancel, A104721.P7025772309058975004.f1, A104721.P7025772309058975004.a, A104721.P3537255949525271532.a, A136326, A136326.P9140108419249409803.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 2, 1] [1, 0, -4] [1, -1, -4, 4] [1, -1, -8, 8, 16, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104721

/-! ## A104721.P9947044538948240412

`∑[A122391(or(1, n))]`
-/

namespace A104721.P9947044538948240412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122391 (Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104721.P9947044538948240412

namespace A104721

/-- `∑[A122391(or(1, n))]` -/
def P9947044538948240412.Spec : Prop :=
  ∀ n, P9947044538948240412.a n = A104721 n

end A104721

/-! ## A104721.P11767363202781254910

`∑[A002001(floor(n/2))]`
-/

namespace A104721.P11767363202781254910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002001 ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104721.P11767363202781254910

namespace A104721

/-- `∑[A002001(floor(n/2))]` -/
def P11767363202781254910.Spec : Prop :=
  ∀ n, P11767363202781254910.a n = A104721 n

end A104721

/-! ## A104721.P16931071449671171556

`(A082605(n+1)-1)/2`
-/

namespace A104721.P16931071449671171556
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082605 (n + 1) - 1 : ℚ) / 2

end

end A104721.P16931071449671171556

namespace A104721

/-- `(A082605(n+1)-1)/2` -/
def P16931071449671171556.Spec : Prop :=
  ∀ n, P16931071449671171556.a n = (A104721 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16931071449671171556.correct : P16931071449671171556.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104721, Nat.add_sub_cancel, A104721.P16931071449671171556.a, A104721.P3537255949525271532.a, A082605, A082605.P9471348166299295220.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 2, 1] [1, 0, -4] [1, -1, -4, 4] [1, -1, -8, 8, 16, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, 1, -6, 2, -2] [1, -1, -4, 4] [1, 0, -4] [1, -1, -8, 8, 16, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104721

/-! ## A104721.P9447945483974466676

`2^(n+1)-A134683(n)`
-/

namespace A104721.P9447945483974466676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A134683 n

end

end A104721.P9447945483974466676

namespace A104721

/-- `2^(n+1)-A134683(n)` -/
def P9447945483974466676.Spec : Prop :=
  ∀ n, P9447945483974466676.a n = A104721 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9447945483974466676.correct : P9447945483974466676.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104721, Nat.add_sub_cancel, A104721.P9447945483974466676.a, A104721.P3537255949525271532.a, A134683, A134683.P11125802794986698461.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2, 1] [1, 0, -4] [1] [1, 0, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2, -1] [1, 0, -4] [1] [1, 0, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104721

/-! ## A104721.P11239884152299813827

`A117856(n-1)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A104721.P11239884152299813827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A117856 (n - 1) + a (n - 1)

end

end A104721.P11239884152299813827

namespace A104721

/-- `A117856(n-1)+a(n-1)` -/
def P11239884152299813827.Spec : Prop :=
  ∀ n, P11239884152299813827.a n = A104721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11239884152299813827.correct : P11239884152299813827.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104721] [A104721.P11239884152299813827.a, A104721.P3537255949525271532.a] [A117856, A117856.P15098391357658261084.a]

end A104721

/-! ## A104721.P13217185451451855292

`A072944(A114119(n))/2`
-/

namespace A104721.P13217185451451855292
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072944 (A114119 n).toNat : ℚ) / 2

end

end A104721.P13217185451451855292

namespace A104721

/-- `A072944(A114119(n))/2` -/
def P13217185451451855292.Spec : Prop :=
  ∀ n, P13217185451451855292.a n = (A104721 n : ℚ)

end A104721

/-! ## A104721.P11953546141921390022

`and(A084215(n), A097163(n))`
-/

namespace A104721.P11953546141921390022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A084215 n) (A097163 n)

end

end A104721.P11953546141921390022

namespace A104721

/-- `and(A084215(n), A097163(n))` -/
def P11953546141921390022.Spec : Prop :=
  ∀ n, P11953546141921390022.a n = A104721 n

end A104721

/-! ## A104721.P10144192741254119172

`and(A026633(n), A281104(n))`
-/

namespace A104721.P10144192741254119172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A026633 n) (A281104 n)

end

end A104721.P10144192741254119172

namespace A104721

/-- `and(A026633(n), A281104(n))` -/
def P10144192741254119172.Spec : Prop :=
  ∀ n, P10144192741254119172.a n = A104721 n

end A104721

/-! ## A104721.P4410616999684596143

`and(A084215(n), A260022(n))`
-/

namespace A104721.P4410616999684596143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A084215 n) (A260022 n)

end

end A104721.P4410616999684596143

namespace A104721

/-- `and(A084215(n), A260022(n))` -/
def P4410616999684596143.Spec : Prop :=
  ∀ n, P4410616999684596143.a n = A104721 n

end A104721

/-! ## A104721.P16927418097942481670

`and(A084215(n), A281104(n))`
-/

namespace A104721.P16927418097942481670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A084215 n) (A281104 n)

end

end A104721.P16927418097942481670

namespace A104721

/-- `and(A084215(n), A281104(n))` -/
def P16927418097942481670.Spec : Prop :=
  ∀ n, P16927418097942481670.a n = A104721 n

end A104721

/-! ## A104721.P11496810812035708071

`and(A084215(n), A283323(n))`
-/

namespace A104721.P11496810812035708071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A084215 n) (A283323 n)

end

end A104721.P11496810812035708071

namespace A104721

/-- `and(A084215(n), A283323(n))` -/
def P11496810812035708071.Spec : Prop :=
  ∀ n, P11496810812035708071.a n = A104721 n

end A104721

/-! ## A104721.P532095102072452776

`and(A084215(n), A283583(n))`
-/

namespace A104721.P532095102072452776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A084215 n) (A283583 n)

end

end A104721.P532095102072452776

namespace A104721

/-- `and(A084215(n), A283583(n))` -/
def P532095102072452776.Spec : Prop :=
  ∀ n, P532095102072452776.a n = A104721 n

end A104721

/-!
# A104722: Self-convolution of repeated Catalan numbers.

The programs for A104722, the canonical program `A104722.P17182887965710500432` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104722 has offset 0).

The definition of A104722 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 342 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A104722.P5735467169248469292

`∑[A071724(floor(n/2))]`
-/

namespace A104722.P5735467169248469292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071724 ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104722.P5735467169248469292

namespace A104722

/-- `∑[A071724(floor(n/2))]` -/
def P5735467169248469292.Spec : Prop :=
  ∀ n, P5735467169248469292.a n = A104722 n

end A104722

/-! ## A104722.P17182887965710500432

`A059348(n+2)-A000007(n)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A104722

/-- `A059348(n+2)-A000007(n)` -/
def P17182887965710500432.Spec : Prop :=
  ∀ n, P17182887965710500432.a n = A104722 n

theorem P17182887965710500432.correct : P17182887965710500432.Spec := by
  intro n
  simp only [A104722]

end A104722

/-! ## A104722.P17592445253448555044

`A059348(n+2)/A054977(n)`
-/

namespace A104722.P17592445253448555044
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059348 (n + 2) : ℚ) / (A054977 n : ℚ)

end

end A104722.P17592445253448555044

namespace A104722

/-- `A059348(n+2)/A054977(n)` -/
def P17592445253448555044.Spec : Prop :=
  ∀ n, P17592445253448555044.a n = (A104722 n : ℚ)

end A104722

/-! ## A104722.P17810212101520976608

`∪[A005807(n), A068875(n)]`
-/

namespace A104722.P17810212101520976608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005807 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068875 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A104722.P17810212101520976608

namespace A104722

/-- `∪[A005807(n), A068875(n)]` -/
def P17810212101520976608.Spec : Prop :=
  ∀ n, (P17810212101520976608.a n : ℤ) = A104722 n

end A104722

/-! ## A104722.P7900323961194891840

`∪[A068875(n), A167422(n)]`
-/

namespace A104722.P7900323961194891840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068875 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167422 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A104722.P7900323961194891840

namespace A104722

/-- `∪[A068875(n), A167422(n)]` -/
def P7900323961194891840.Spec : Prop :=
  ∀ n, (P7900323961194891840.a n : ℤ) = A104722 n

end A104722

/-! ## A104722.P6496936201123353440

`∪[A228403(n+1), A005807(n)]`
-/

namespace A104722.P6496936201123353440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228403 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005807 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A104722.P6496936201123353440

namespace A104722

/-- `∪[A228403(n+1), A005807(n)]` -/
def P6496936201123353440.Spec : Prop :=
  ∀ n, (P6496936201123353440.a n : ℤ) = A104722 n

end A104722

/-! ## A104722.P3128345088643743242

`∪[A167422(n), A228403(n+1)]`
-/

namespace A104722.P3128345088643743242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167422 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228403 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A104722.P3128345088643743242

namespace A104722

/-- `∪[A167422(n), A228403(n+1)]` -/
def P3128345088643743242.Spec : Prop :=
  ∀ n, (P3128345088643743242.a n : ℤ) = A104722 n

end A104722

/-! ## A104722.P11632586877580993445

`A059348(n+2)+A084568(n)-A104721(n+1)`
-/

namespace A104722.P11632586877580993445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059348 (n + 2) + (A084568 n - A104721 (n + 1))

end

end A104722.P11632586877580993445

namespace A104722

/-- `A059348(n+2)+A084568(n)-A104721(n+1)` -/
def P11632586877580993445.Spec : Prop :=
  ∀ n, P11632586877580993445.a n = A104722 n

end A104722

/-! ## A104722.P2873130817752720258

`∑{#}[n, (-1)^(n-#)*C(n, #)*A140662(#+1)]`
-/

namespace A104722.P2873130817752720258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A140662 (k + 1) : ℚ)

end

end A104722.P2873130817752720258

namespace A104722

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A140662(#+1)]` -/
def P2873130817752720258.Spec : Prop :=
  ∀ n, P2873130817752720258.a n = (A104722 n : ℚ)

end A104722

/-! ## A104722.P1233683229921394501

`A059347(A340266(n+1))`
-/

namespace A104722.P1233683229921394501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059347 (A340266 (n + 1)).toNat

end

end A104722.P1233683229921394501

namespace A104722

/-- `A059347(A340266(n+1))` -/
def P1233683229921394501.Spec : Prop :=
  ∀ n, P1233683229921394501.a n = A104722 n

end A104722

/-!
# A104723: Moebius transform of Jacobsthal numbers.

The programs for A104723, the canonical program `A104723.P18008496001432352146` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104723 has offset 0).

The definition of A104723 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A104723.P18008496001432352146

`∑{d}[n, A008683(n/#)*A001045(#)]`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A104723

/-- `∑{d}[n, A008683(n/#)*A001045(#)]` -/
def P18008496001432352146.Spec : Prop :=
  ∀ n, P18008496001432352146.a n = A104723 n

theorem P18008496001432352146.correct : P18008496001432352146.Spec := by
  intro n
  simp only [A104723]

end A104723

/-! ## A104723.P5041177650715917469

`floor((A027375(n)+n%2)/3)`
-/

namespace A104723.P5041177650715917469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A027375 n + ((n % 2 : ℕ) : ℤ) : ℚ) / 3⌋

end

end A104723.P5041177650715917469

namespace A104723

/-- `floor((A027375(n)+n%2)/3)` -/
def P5041177650715917469.Spec : Prop :=
  ∀ n, P5041177650715917469.a n = A104723 n

end A104723

/-! ## A104723.P3279147170259577137

`round((n-char[2])*A001037(n)/3)`
-/

namespace A104723.P3279147170259577137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((n : ℤ) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * A001037 n : ℚ) / 3)

end

end A104723.P3279147170259577137

namespace A104723

/-- `round((n-char[2])*A001037(n)/3)` -/
def P3279147170259577137.Spec : Prop :=
  ∀ n, P3279147170259577137.a n = A104723 n

end A104723

/-! ## A104723.P9682068037877740048

`floor((A027375(n)+A000035(n))/3)`
-/

namespace A104723.P9682068037877740048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A027375 n + A000035 n : ℚ) / 3⌋

end

end A104723.P9682068037877740048

namespace A104723

/-- `floor((A027375(n)+A000035(n))/3)` -/
def P9682068037877740048.Spec : Prop :=
  ∀ n, P9682068037877740048.a n = A104723 n

end A104723

/-! ## A104723.P5558964649908638563

`floor((A027375(n)+A010052(n))/3)`
-/

namespace A104723.P5558964649908638563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A027375 n + A010052 n : ℚ) / 3⌋

end

end A104723.P5558964649908638563

namespace A104723

/-- `floor((A027375(n)+A010052(n))/3)` -/
def P5558964649908638563.Spec : Prop :=
  ∀ n, P5558964649908638563.a n = A104723 n

end A104723

/-! ## A104723.P9440473872615935626

`floor(A027375(n)/A165024(n+1))`
-/

namespace A104723.P9440473872615935626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A027375 n : ℚ) / (A165024 (n + 1) : ℚ)⌋

end

end A104723.P9440473872615935626

namespace A104723

/-- `floor(A027375(n)/A165024(n+1))` -/
def P9440473872615935626.Spec : Prop :=
  ∀ n, P9440473872615935626.a n = A104723 n

end A104723

/-!
# A104725: Number of complementing systems of subsets of {0, 1, ..., n-1}.

The programs for A104725, there is no canonical definition to state claims against.
-/

/-! ## A104725.P16280868478749873495

`A160086(n)+A074206(n)`
-/

namespace A104725.P16280868478749873495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160086 n + A074206 n

end

end A104725.P16280868478749873495

/-! ## A104725.P14686827706106157816

`Δ[A173492(A004273(n)-n)]`
-/

namespace A104725.P14686827706106157816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173492 (A004273 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A104725.P14686827706106157816

/-! ## A104725.P960737693757491711

`A160086(n)+∑{d}[n, A174725(#)]`
-/

namespace A104725.P960737693757491711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160086 n + ∑ d ∈ Nat.divisors (f1 n), A174725 d

end

end A104725.P960737693757491711

/-! ## A104725.P15880411141809048484

`A160086(n)+A002033(abs(1-n))%∑[n+1]`
-/

namespace A104725.P15880411141809048484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160086 n + Int.tmod (A002033 |1 - (n : ℤ)|.toNat) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A104725.P15880411141809048484

/-! ## A104725.P15651239952234247470

`A173492(n)-A173492(A004273(n)-n)`
-/

namespace A104725.P15651239952234247470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173492 n - A173492 (A004273 n - (n : ℤ)).toNat

end

end A104725.P15651239952234247470

/-! ## A104725.P13670273658454138742

`A173492(n)-A173492(n-A057427(n))`
-/

namespace A104725.P13670273658454138742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173492 n - A173492 ((n : ℤ) - A057427 n).toNat

end

end A104725.P13670273658454138742

/-! ## A104725.P830156496015761165

`A074206(n)-A057428(n)*A160086(n)`
-/

namespace A104725.P830156496015761165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 n - A057428 n * A160086 n

end

end A104725.P830156496015761165

/-! ## A104725.P8260122395356012031

`A074206(n)-A134824(n)*A160086(n)`
-/

namespace A104725.P8260122395356012031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 n - A134824 n * A160086 n

end

end A104725.P8260122395356012031

/-! ## A104725.P17657451781229329786

`Δ[A173492(n-A057427(n))]`
-/

namespace A104725.P17657451781229329786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173492 ((n : ℤ) - A057427 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A104725.P17657451781229329786

/-! ## A104725.P15550212556359193936

`Δ[A173492(A004526(A004273(n)))]`
-/

namespace A104725.P15550212556359193936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173492 (A004526 (A004273 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A104725.P15550212556359193936

/-! ## A104725.P2907117062025778416

`Δ[A173492(A003056(A007590(n)))]`
-/

namespace A104725.P2907117062025778416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173492 (A003056 (A007590 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A104725.P2907117062025778416

/-! ## A104725.P14247395992131126211

`Δ[A173492(A004247(A000124(n)))]`
-/

namespace A104725.P14247395992131126211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173492 (A004247 (A000124 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A104725.P14247395992131126211

/-! ## A104725.P3579605989082011197

`Δ[A173492(A002262(A027379(n)))]`
-/

namespace A104725.P3579605989082011197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173492 (A002262 (A027379 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A104725.P3579605989082011197

/-!
# A104726: Triangle generated as the matrix product of A026729 and A000012 (triangular views), read by rows.

The programs for A104726, the canonical program `A104726.P11075139423896299412` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104726 has offset 0).

The definition of A104726 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A104726.P11075139423896299412

`T(n-1,k)+T(n-2,k)+C(col(n), row(n)-col(n))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104726

/-- `T(n-1,k)+T(n-2,k)+C(col(n), row(n)-col(n))` -/
def P11075139423896299412.Spec : Prop :=
  ∀ n, (P11075139423896299412.a n : ℤ) = A104726 n

theorem P11075139423896299412.correct : P11075139423896299412.Spec := by
  intro n
  simp only [A104726]

end A104726

/-! ## A104726.P15489196381640830941

`A294453(A061579(n))`
-/

namespace A104726.P15489196381640830941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294453 (A061579 n).toNat

end

end A104726.P15489196381640830941

namespace A104726

/-- `A294453(A061579(n))` -/
def P15489196381640830941.Spec : Prop :=
  ∀ n, P15489196381640830941.a n = A104726 n

end A104726

/-! ## A104726.P6872535673799137161

`A054450(n-A004197(n))`
-/

namespace A104726.P6872535673799137161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054450 ((n : ℤ) - A004197 n).toNat

end

end A104726.P6872535673799137161

namespace A104726

/-- `A054450(n-A004197(n))` -/
def P6872535673799137161.Spec : Prop :=
  ∀ n, P6872535673799137161.a n = A104726 n

end A104726

/-!
# A104728: Triangle T(n,k) = (k-1-n)*(k-2-n)*(k-2+2*n)/2 read by rows, 1<=k<=n.

The programs for A104728, the canonical program `A104728.P11054080648943115040` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104728 has offset 1).

The definition of A104728 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A104728.anchor (n : ℕ) : (A104728 (n + 1) : ℚ) = (((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n + 1 : ℤ)) * ((SequenceMachineLib.triCol n : ℤ) - 1 - (SequenceMachineLib.triRow n + 1 : ℤ)) * ((SequenceMachineLib.triCol n : ℤ) - 1 + (2 * (SequenceMachineLib.triRow n + 1) : ℤ)) : ℚ) / 2` in `Proof.A104.A104728`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104728.P11054080648943115040

`(col(n)-(row(n)+1))*(col(n)-1-(row(n)+1))*(col(n)-1+2*(row(n)+1))/2`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104728

/-- `(col(n)-(row(n)+1))*(col(n)-1-(row(n)+1))*(col(n)-1+2*(row(n)+1))/2` -/
def P11054080648943115040.Spec : Prop :=
  ∀ n, P11054080648943115040.a n = (A104728 (n + 1) : ℚ)

end A104728

/-! ## A104728.P13928348646976407776

`2*A104716(n+1)-A104634(n+1)`
-/

namespace A104728.P13928348646976407776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A104716 (n + 1) - A104634 (n + 1)

end

end A104728.P13928348646976407776

namespace A104728

/-- `2*A104716(n+1)-A104634(n+1)` -/
def P13928348646976407776.Spec : Prop :=
  ∀ n, P13928348646976407776.a n = A104728 (n + 1)

end A104728

/-! ## A104728.P10134506061229563934

`A213761(1+n)+A027480(A025581(n))`
-/

namespace A104728.P10134506061229563934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213761 (1 + n) + A027480 (A025581 n).toNat

end

end A104728.P10134506061229563934

namespace A104728

/-- `A213761(1+n)+A027480(A025581(n))` -/
def P10134506061229563934.Spec : Prop :=
  ∀ n, P10134506061229563934.a n = A104728 (n + 1)

end A104728

/-! ## A104728.P7825498747466602504

`A213761(n+1)+A135503(A004736(n+1))`
-/

namespace A104728.P7825498747466602504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213761 (n + 1) + A135503 (A004736 (n + 1)).toNat

end

end A104728.P7825498747466602504

namespace A104728

/-- `A213761(n+1)+A135503(A004736(n+1))` -/
def P7825498747466602504.Spec : Prop :=
  ∀ n, P7825498747466602504.a n = A104728 (n + 1)

end A104728

/-! ## A104728.P11614269948296278655

`A000217(A004736(n+1))*A134483(n+1)`
-/

namespace A104728.P11614269948296278655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A004736 (n + 1)).toNat * A134483 (n + 1)

end

end A104728.P11614269948296278655

namespace A104728

/-- `A000217(A004736(n+1))*A134483(n+1)` -/
def P11614269948296278655.Spec : Prop :=
  ∀ n, P11614269948296278655.a n = A104728 (n + 1)

end A104728

/-! ## A104728.P11783115400000467384

`A000217(A025581(n)+1)*A134483(n+1)`
-/

namespace A104728.P11783115400000467384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A025581 n + 1).toNat * A134483 (n + 1)

end

end A104728.P11783115400000467384

namespace A104728

/-- `A000217(A025581(n)+1)*A134483(n+1)` -/
def P11783115400000467384.Spec : Prop :=
  ∀ n, P11783115400000467384.a n = A104728 (n + 1)

end A104728

/-! ## A104728.P17291314268221965429

`A007401(n+1)*A212012(n+1)-A095729(n+1)`
-/

namespace A104728.P17291314268221965429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007401 (n + 1) * A212012 (n + 1) - A095729 (n + 1)

end

end A104728.P17291314268221965429

namespace A104728

/-- `A007401(n+1)*A212012(n+1)-A095729(n+1)` -/
def P17291314268221965429.Spec : Prop :=
  ∀ n, P17291314268221965429.a n = A104728 (n + 1)

end A104728

/-! ## A104728.P6072525636014882269

`A004277(A104716(n+1))-A104634(n+1)`
-/

namespace A104728.P6072525636014882269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A104716 (n + 1)).toNat - A104634 (n + 1)

end

end A104728.P6072525636014882269

namespace A104728

/-- `A004277(A104716(n+1))-A104634(n+1)` -/
def P6072525636014882269.Spec : Prop :=
  ∀ n, P6072525636014882269.a n = A104728 (n + 1)

end A104728

/-! ## A104728.P10561395379346365958

`A134483(n+1)*A253552(A130321(n))`
-/

namespace A104728.P10561395379346365958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134483 (n + 1) * A253552 (A130321 n).toNat

end

end A104728.P10561395379346365958

namespace A104728

/-- `A134483(n+1)*A253552(A130321(n))` -/
def P10561395379346365958.Spec : Prop :=
  ∀ n, P10561395379346365958.a n = A104728 (n + 1)

end A104728

/-! ## A104728.P16915204575823840516

`A029931(A130330(n))*A134483(n+1)`
-/

namespace A104728.P16915204575823840516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (A130330 n).toNat * A134483 (n + 1)

end

end A104728.P16915204575823840516

namespace A104728

/-- `A029931(A130330(n))*A134483(n+1)` -/
def P16915204575823840516.Spec : Prop :=
  ∀ n, P16915204575823840516.a n = A104728 (n + 1)

end A104728

/-!
# A104730: Triangle read by rows: T(n,k)=C(n+1,k)-C(k,n-k+1).

The programs for A104730, the canonical program `A104730.P2249964671235836248` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104730 has offset 1).

The definition of A104730 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(row(n)+1, col(n))-C(col(n), row(n)-col(n)+1)` (program `A104730.P2249964671235836248`, by `A104730.P2249964671235836248.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104730.P2249964671235836248

`C(row(n)+1, col(n))-C(col(n), row(n)-col(n)+1)`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104730

/-- `C(row(n)+1, col(n))-C(col(n), row(n)-col(n)+1)` -/
def P2249964671235836248.Spec : Prop :=
  ∀ n, P2249964671235836248.a n = A104730 (n + 1)

theorem P2249964671235836248.correct : P2249964671235836248.Spec := by
  intro n
  simp only [A104730, Nat.add_sub_cancel]

end A104730

/-! ## A104730.P11380372281601278869

`A085391(comp[∑[n-1]])`
-/

namespace A104730.P11380372281601278869
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085391 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A104730.P11380372281601278869

namespace A104730

/-- `A085391(comp[∑[n-1]])` -/
def P11380372281601278869.Spec : Prop :=
  ∀ n, P11380372281601278869.a n = A104730 (n + 1)

end A104730

/-! ## A104730.P8201820820241999363

`C(∑[char[∑[n]]], n-C(∑[char[∑[n]]], 2))-A026729(comp[∑[n-1]])`
-/

namespace A104730.P8201820820241999363
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

open Classical in
def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f5 j = n then 1 else 0

def f8 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f7 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f8 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f4 j) 2 : ℤ)).toNat : ℤ) - A026729 (SequenceMachineLib.nth (fun x => ∀ j, f7 j ≠ (x : ℤ)) n)

end

end A104730.P8201820820241999363

namespace A104730

/-- `C(∑[char[∑[n]]], n-C(∑[char[∑[n]]], 2))-A026729(comp[∑[n-1]])` -/
def P8201820820241999363.Spec : Prop :=
  ∀ n, P8201820820241999363.a n = A104730 (n + 1)

end A104730

/-! ## A104730.P14957697738821157083

`A074909(n)-A026729(A007401(n+1))`
-/

namespace A104730.P14957697738821157083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 n - A026729 (A007401 (n + 1)).toNat

end

end A104730.P14957697738821157083

namespace A104730

/-- `A074909(n)-A026729(A007401(n+1))` -/
def P14957697738821157083.Spec : Prop :=
  ∀ n, P14957697738821157083.a n = A104730 (n + 1)

end A104730

/-! ## A104730.P3398842588144560935

`A118978(n+1)-A135278(n)`
-/

namespace A104730.P3398842588144560935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118978 (n + 1) - A135278 n

end

end A104730.P3398842588144560935

namespace A104730

/-- `A118978(n+1)-A135278(n)` -/
def P3398842588144560935.Spec : Prop :=
  ∀ n, P3398842588144560935.a n = A104730 (n + 1)

end A104730

/-! ## A104730.P13744048368134855828

`A118978(n+1)-A074909(n+1)`
-/

namespace A104730.P13744048368134855828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118978 (n + 1) - A074909 (n + 1)

end

end A104730.P13744048368134855828

namespace A104730

/-- `A118978(n+1)-A074909(n+1)` -/
def P13744048368134855828.Spec : Prop :=
  ∀ n, P13744048368134855828.a n = A104730 (n + 1)

end A104730

/-!
# A104731: Triangle T(n,k) = sum_{j=k..n} (j+1)*binomial(k,j-k), read by rows, 0<=k<=n.

The programs for A104731, there is no canonical definition to state claims against.
-/

/-! ## A104731.P16179111890155498657

`A343252(A011268(n+2))`
-/

namespace A104731.P16179111890155498657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343252 (A011268 (n + 2)).toNat

end

end A104731.P16179111890155498657

/-! ## A104731.P15837279574015458797

`A126712(3*A112358(n))`
-/

namespace A104731.P15837279574015458797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126712 (3 * A112358 n).toNat

end

end A104731.P15837279574015458797

/-! ## A104731.P8912682178877133405

`A038548(A269479(n+1)²)`
-/

namespace A104731.P8912682178877133405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (A269479 (n + 1) ^ 2).toNat

end

end A104731.P8912682178877133405

/-!
# A104732: Square array T[i,j]=T[i-1,j]+T[i-1,j-1], T[1,j]=j, T[i,1]=1, read by antidiagonals.

The programs for A104732, the canonical program `A104732.P5917207482934830902` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104732 has offset 1).

The definition of A104732 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A104732.P5917207482934830902

`A004070(n)+T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A104732

/-- `A004070(n)+T(n-1,k)` -/
def P5917207482934830902.Spec : Prop :=
  ∀ n, P5917207482934830902.a n = A104732 (n + 1)

theorem P5917207482934830902.correct : P5917207482934830902.Spec := by
  intro n
  simp only [A104732, Nat.add_sub_cancel]

end A104732

/-! ## A104732.P6076632786184356556

`A052509(A061579(n))+T(n-1,k)` with `a(0)=1`
-/

namespace A104732.P6076632786184356556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A052509 (A061579 n).toNat + SequenceMachineLib.triUp a n

end

end A104732.P6076632786184356556

namespace A104732

/-- `A052509(A061579(n))+T(n-1,k)` -/
def P6076632786184356556.Spec : Prop :=
  ∀ n, P6076632786184356556.a n = A104732 (n + 1)

end A104732

/-! ## A104732.P8259424872882152427

`A210489(∑[2*n]%comp[∑[n]])`
-/

namespace A104732.P8259424872882152427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210489 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A104732.P8259424872882152427

namespace A104732

/-- `A210489(∑[2*n]%comp[∑[n]])` -/
def P8259424872882152427.Spec : Prop :=
  ∀ n, P8259424872882152427.a n = A104732 (n + 1)

end A104732

/-! ## A104732.P13589551913783010363

`A058394(lt[6, (col(n)+1)^2])`
-/

namespace A104732.P13589551913783010363
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058394 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A104732.P13589551913783010363

namespace A104732

/-- `A058394(lt[6, (col(n)+1)^2])` -/
def P13589551913783010363.Spec : Prop :=
  ∀ n, P13589551913783010363.a n = A104732 (n + 1)

end A104732

/-! ## A104732.P5914244036132375317

`A252464(A066119(n+1))`
-/

namespace A104732.P5914244036132375317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252464 (A066119 (n + 1)).toNat

end

end A104732.P5914244036132375317

namespace A104732

/-- `A252464(A066119(n+1))` -/
def P5914244036132375317.Spec : Prop :=
  ∀ n, P5914244036132375317.a n = A104732 (n + 1)

end A104732

/-!
# A104733: Triangle T(n,k) = sum_{j=k..n} Fibonacci(n-j+1)*Fibonacci(k+1), read by rows, 0<=k<=n.

The programs for A104733, the canonical program `A104733.P14033359084981660770` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104733 has offset 0).

The definition of A104733 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A104733.P16524929883984435708

`A058071(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A104733.P16524929883984435708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A058071 n + SequenceMachineLib.triUp a n

end

end A104733.P16524929883984435708

namespace A104733

/-- `A058071(n)+T(n-1,k)` -/
def P16524929883984435708.Spec : Prop :=
  ∀ n, P16524929883984435708.a n = A104733 n

end A104733

/-! ## A104733.P13553933800547408058

`A193999(n+1)-(T(n-1,k)+T(n-1,k-1))` with `a(0)=1`
-/

namespace A104733.P13553933800547408058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A193999 (n + 1) - (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A104733.P13553933800547408058

namespace A104733

/-- `A193999(n+1)-(T(n-1,k)+T(n-1,k-1))` -/
def P13553933800547408058.Spec : Prop :=
  ∀ n, P13553933800547408058.a n = A104733 n

end A104733

/-! ## A104733.P15250439221512317701

`A104582(n+1)*A104763(n+1)`
-/

namespace A104733.P15250439221512317701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104582 (n + 1) * A104763 (n + 1)

end

end A104733.P15250439221512317701

namespace A104733

/-- `A104582(n+1)*A104763(n+1)` -/
def P15250439221512317701.Spec : Prop :=
  ∀ n, P15250439221512317701.a n = A104733 n

end A104733

/-! ## A104733.P9404502183762737403

`A000045(col(n)+1)*A104582(n+1)`
-/

namespace A104733.P9404502183762737403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.triCol n + 1) * A104582 (n + 1)

end

end A104733.P9404502183762737403

namespace A104733

/-- `A000045(col(n)+1)*A104582(n+1)` -/
def P9404502183762737403.Spec : Prop :=
  ∀ n, P9404502183762737403.a n = A104733 n

end A104733

/-! ## A104733.P11103116917943325316

`A000045(n+1-C(∑[char[∑[n]]], 2))*A104582(n+1)`
-/

namespace A104733.P11103116917943325316
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1 - Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2) * A104582 (n + 1)

end

end A104733.P11103116917943325316

namespace A104733

/-- `A000045(n+1-C(∑[char[∑[n]]], 2))*A104582(n+1)` -/
def P11103116917943325316.Spec : Prop :=
  ∀ n, P11103116917943325316.a n = A104733 n

end A104733

/-! ## A104733.P14033359084981660770

`A058071(A112367(n))*A104582(n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A104733

/-- `A058071(A112367(n))*A104582(n+1)` -/
def P14033359084981660770.Spec : Prop :=
  ∀ n, P14033359084981660770.a n = A104733 n

theorem P14033359084981660770.correct : P14033359084981660770.Spec := by
  intro n
  simp only [A104733]

end A104733

/-! ## A104733.P3406119764403246583

`A000045(A002260(1+n))*A104582(n+1)`
-/

namespace A104733.P3406119764403246583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A002260 (1 + n)).toNat * A104582 (n + 1)

end

end A104733.P3406119764403246583

namespace A104733

/-- `A000045(A002260(1+n))*A104582(n+1)` -/
def P3406119764403246583.Spec : Prop :=
  ∀ n, P3406119764403246583.a n = A104733 n

end A104733

/-! ## A104733.P13558916080162886004

`A000045(A002262(n)+1)*A104582(n+1)`
-/

namespace A104733.P13558916080162886004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A002262 n + 1).toNat * A104582 (n + 1)

end

end A104733.P13558916080162886004

namespace A104733

/-- `A000045(A002262(n)+1)*A104582(n+1)` -/
def P13558916080162886004.Spec : Prop :=
  ∀ n, P13558916080162886004.a n = A104733 n

end A104733

/-! ## A104733.P10282262013193640008

`A000045(A134868(n+1))*A104582(n+1)`
-/

namespace A104733.P10282262013193640008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A134868 (n + 1)).toNat * A104582 (n + 1)

end

end A104733.P10282262013193640008

namespace A104733

/-- `A000045(A134868(n+1))*A104582(n+1)` -/
def P10282262013193640008.Spec : Prop :=
  ∀ n, P10282262013193640008.a n = A104733 n

end A104733

/-! ## A104733.P14074006890937541071

`A000045(sqrt(A133819(n+1)))*A104582(n+1)`
-/

namespace A104733.P14074006890937541071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.roundAway (Real.sqrt (A133819 (n + 1) : ℝ))).toNat * A104582 (n + 1)

end

end A104733.P14074006890937541071

namespace A104733

/-- `A000045(sqrt(A133819(n+1)))*A104582(n+1)` -/
def P14074006890937541071.Spec : Prop :=
  ∀ n, P14074006890937541071.a n = A104733 n

end A104733

/-! ## A104733.P11732487529197761359

`A104582(n+1)*A104762(A038722(n+1))`
-/

namespace A104733.P11732487529197761359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104582 (n + 1) * A104762 (A038722 (n + 1)).toNat

end

end A104733.P11732487529197761359

namespace A104733

/-- `A104582(n+1)*A104762(A038722(n+1))` -/
def P11732487529197761359.Spec : Prop :=
  ∀ n, P11732487529197761359.a n = A104733 n

end A104733

/-! ## A104733.P8664852659702890722

`A027926(A063656(n))*A104582(n+1)`
-/

namespace A104733.P8664852659702890722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027926 (A063656 n).toNat * A104582 (n + 1)

end

end A104733.P8664852659702890722

namespace A104733

/-- `A027926(A063656(n))*A104582(n+1)` -/
def P8664852659702890722.Spec : Prop :=
  ∀ n, P8664852659702890722.a n = A104733 n

end A104733

/-! ## A104733.P5673031296821808535

`A104582(n+1)*A245327(A059268(n))`
-/

namespace A104733.P5673031296821808535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104582 (n + 1) * A245327 (A059268 n).toNat

end

end A104733.P5673031296821808535

namespace A104733

/-- `A104582(n+1)*A245327(A059268(n))` -/
def P5673031296821808535.Spec : Prop :=
  ∀ n, P5673031296821808535.a n = A104733 n

end A104733

/-!
# A104734: Triangle T(n,k) = sum_{j=k..n} (2n-2j+1)*binomial(k,j-k), read by rows, 0<=k<=n.

The programs for A104734, the canonical program `A104734.P992030025902733125` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104734 has offset 0).

The definition of A104734 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9859 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A104734.P992030025902733125

`A104732(1+comp[∑[n]])`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A104734

/-- `A104732(1+comp[∑[n]])` -/
def P992030025902733125.Spec : Prop :=
  ∀ n, P992030025902733125.a n = A104734 n

theorem P992030025902733125.correct : P992030025902733125.Spec := by
  intro n
  simp only [A104734]

end A104734

/-! ## A104734.P17243745948834917645

`A210489(2*(C(comp[∑[n]]-n, 2)-n)-1+n)`
-/

namespace A104734.P17243745948834917645
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210489 (2 * ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ)) - 1 + (n : ℤ)).toNat

end

end A104734.P17243745948834917645

namespace A104734

/-- `A210489(2*(C(comp[∑[n]]-n, 2)-n)-1+n)` -/
def P17243745948834917645.Spec : Prop :=
  ∀ n, P17243745948834917645.a n = A104734 n

end A104734

/-! ## A104734.P17792048763364730944

`A058394(lt[2, A002262(n)])`
-/

namespace A104734.P17792048763364730944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058394 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A104734.P17792048763364730944

namespace A104734

/-- `A058394(lt[2, A002262(n)])` -/
def P17792048763364730944.Spec : Prop :=
  ∀ n, P17792048763364730944.a n = A104734 n

end A104734

/-!
# A104735: Numbers n such that n and digital sum of n-th prime are primes.

The programs for A104735, there is no canonical definition to state claims against.
-/

/-! ## A104735.P7762366565457915972

`p?[A075177(n+1)]`
-/

namespace A104735.P7762366565457915972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075177 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A104735.P7762366565457915972

/-! ## A104735.P13754049399033105606

`A000720(A162250(n+1))`
-/

namespace A104735.P13754049399033105606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A162250 (n + 1)).toNat

end

end A104735.P13754049399033105606

/-! ## A104735.P5738559863369479891

`record[A006530(A200260(1+n))]`
-/

namespace A104735.P5738559863369479891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A200260 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A104735.P5738559863369479891

/-! ## A104735.P5614469897947511365

`p?[A000720(A046704(n+1))]`
-/

namespace A104735.P5614469897947511365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A046704 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A104735.P5614469897947511365

/-! ## A104735.P12193932501720850515

`record[A006530(A075177(n+2))]`
-/

namespace A104735.P12193932501720850515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A075177 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A104735.P12193932501720850515

/-! ## A104735.P17068883421803330048

`p?[A003963(A046704(n+2))]`
-/

namespace A104735.P17068883421803330048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A046704 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A104735.P17068883421803330048

/-! ## A104735.P2449086867479033458

`filter[A075177(n+1), A010051(#)]`
-/

namespace A104735.P2449086867479033458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075177 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A104735.P2449086867479033458

/-! ## A104735.P2074975403443029263

`filter[A075177(n+2), A080339(#)]`
-/

namespace A104735.P2074975403443029263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075177 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A104735.P2074975403443029263

/-! ## A104735.P1436503123301229529

`p?[A000720(p?[A028834(n+1)])]`
-/

namespace A104735.P1436503123301229529
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028834 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A104735.P1436503123301229529

/-! ## A104735.P4570819452075017620

`∩[A000040(n+1), A075177(n+1)]`
-/

namespace A104735.P4570819452075017620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075177 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A104735.P4570819452075017620

/-!
# A104736: Numbers n such that n and digital sums of n and n-th prime are primes.

The programs for A104736, there is no canonical definition to state claims against.
-/

/-! ## A104736.P15218776173011769331

`∩[A046704(n+1), A075177(n+1)]`
-/

namespace A104736.P15218776173011769331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046704 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075177 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A104736.P15218776173011769331

/-! ## A104736.P791338613142288325

`∩[A075177(n+1), A156756(n+1)]`
-/

namespace A104736.P791338613142288325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075177 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156756 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A104736.P791338613142288325

/-! ## A104736.P2658956887587996460

`∩[A028834(n+1), p?[A075177(n+1)]]`
-/

namespace A104736.P2658956887587996460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028834 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075177 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A104736.P2658956887587996460

/-! ## A104736.P1704346701755515373

`∩[A182986(A075177(n+1)+1), A075177(n+1)]`
-/

namespace A104736.P1704346701755515373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A075177 (n + 1) + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075177 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A104736.P1704346701755515373

/-! ## A104736.P17951627818703850194

`∩[A028834(n+1), A104735(n+1)]`
-/

namespace A104736.P17951627818703850194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028834 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104735 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A104736.P17951627818703850194

/-!
# A104737: Positions of records in A104705.

The programs for A104737, there is no canonical definition to state claims against.
-/

/-! ## A104737.P6556096444095146034

`fp[A104705(n+1)]+1`
-/

namespace A104737.P6556096444095146034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104705 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A104737.P6556096444095146034

/-! ## A104737.P2305093880910492058

`A001489(n)+record[A104705(n+1)+n]`
-/

namespace A104737.P2305093880910492058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104705 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A104737.P2305093880910492058

/-! ## A104737.P18276157743917366093

`record[A104705(n+1)-(n-A005843(n))]-n`
-/

namespace A104737.P18276157743917366093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104705 (n + 1) - ((n : ℤ) - A005843 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A104737.P18276157743917366093

/-! ## A104737.P6020602377296246760

`record[A000027(n+1)%A000096(A104705(n+1))]`
-/

namespace A104737.P6020602377296246760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (n + 1)) (A000096 (A104705 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A104737.P6020602377296246760

/-! ## A104737.P9783193920438447812

`record[A069782(n+1)%A000096(A104705(n+1))]`
-/

namespace A104737.P9783193920438447812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069782 (n + 1)) (A000096 (A104705 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A104737.P9783193920438447812

/-!
# A104738: Positions of records in A104706.

The programs for A104738, there is no canonical definition to state claims against.
-/

/-! ## A104738.P5328949528452635193

`A002491(n+2)/2`
-/

namespace A104738.P5328949528452635193
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002491 (n + 2) : ℚ) / 2

end

end A104738.P5328949528452635193

/-! ## A104738.P9423442212846831066

`∑[A204539(2+n)]`
-/

namespace A104738.P9423442212846831066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204539 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104738.P9423442212846831066

/-! ## A104738.P9982793128450297574

`∑[ceil(A028913(n)/2)]`
-/

namespace A104738.P9982793128450297574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A028913 n : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104738.P9982793128450297574

/-! ## A104738.P5893552759571434372

`ceil(A007952(n+1)/2)`
-/

namespace A104738.P5893552759571434372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A007952 (n + 1) : ℚ) / 2⌉

end

end A104738.P5893552759571434372

/-! ## A104738.P3212085051339088931

`floor(A108696(n+3)/2)`
-/

namespace A104738.P3212085051339088931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A108696 (n + 3) : ℚ) / 2⌋

end

end A104738.P3212085051339088931

/-! ## A104738.P16144647788449633679

`A028914(n)+a(n-1)` with `a(0)=1`
-/

namespace A104738.P16144647788449633679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A028914 n + a (n - 1)

end

end A104738.P16144647788449633679

/-! ## A104738.P13518391807861417493

`∑[A028914(n+1)]+1-A028914(n+1)`
-/

namespace A104738.P13518391807861417493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028914 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A028914 (n + 1))

end

end A104738.P13518391807861417493

/-! ## A104738.P16801186257214778110

`∑[A004525(A028913(n))]`
-/

namespace A104738.P16801186257214778110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A028913 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104738.P16801186257214778110

/-! ## A104738.P17093076677253601886

`∑[A004526(A028913(n)+1)]`
-/

namespace A104738.P17093076677253601886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A028913 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104738.P17093076677253601886

/-! ## A104738.P15132673613326628963

`∑[A278529(Δ[A002491(n+1)])]+1`
-/

namespace A104738.P15132673613326628963
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002491 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278529 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A104738.P15132673613326628963

/-! ## A104738.P2754661924401277540

`fp[A104706(n+1)]+1`
-/

namespace A104738.P2754661924401277540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104706 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A104738.P2754661924401277540

/-! ## A104738.P18167452543557028585

`A278529(A002491(n+2))`
-/

namespace A104738.P18167452543557028585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278529 (A002491 (n + 2)).toNat

end

end A104738.P18167452543557028585

/-! ## A104738.P12889808688323014294

`∑[runs[A073047(2*n+1)]]`
-/

namespace A104738.P12889808688323014294
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073047 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104738.P12889808688323014294

/-! ## A104738.P17061437988327370666

`eq[1, A130747(2*(n+1))]+1`
-/

namespace A104738.P17061437988327370666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130747 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A104738.P17061437988327370666

/-! ## A104738.P18106128738768790759

`A130747(∑[A028913(n)])`
-/

namespace A104738.P18106128738768790759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028913 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130747 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A104738.P18106128738768790759

/-! ## A104738.P15337527486197271305

`A000463(A007952(n+1))`
-/

namespace A104738.P15337527486197271305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A007952 (n + 1)).toNat

end

end A104738.P15337527486197271305

/-! ## A104738.P988343428481426563

`A001281(A002491(n+2))`
-/

namespace A104738.P988343428481426563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A002491 (n + 2)).toNat

end

end A104738.P988343428481426563

/-! ## A104738.P13860716699937723351

`A064680(∑[A028913(n)]+1)`
-/

namespace A104738.P13860716699937723351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028913 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064680 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A104738.P13860716699937723351

/-! ## A104738.P6305218954449147304

`A004525(A007952(n+1)+1)`
-/

namespace A104738.P6305218954449147304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A007952 (n + 1) + 1).toNat

end

end A104738.P6305218954449147304

/-! ## A104738.P1909988618193420879

`A004526(A007952(n+1)+1)`
-/

namespace A104738.P1909988618193420879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A007952 (n + 1) + 1).toNat

end

end A104738.P1909988618193420879

/-!
# A104739: Positions of records in A104717.

The programs for A104739, there is no canonical definition to state claims against.
-/

/-! ## A104739.P7251018083160461559

`fp[A104717(n+1)]+1`
-/

namespace A104739.P7251018083160461559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104717 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A104739.P7251018083160461559

/-! ## A104739.P7433937029396107540

`A001489(n)+record[A104717(n+1)+n]`
-/

namespace A104739.P7433937029396107540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104717 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A104739.P7433937029396107540

/-! ## A104739.P401298802894424193

`A196199(n²)+record[A104717(n+1)+n]`
-/

namespace A104739.P401298802894424193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104717 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196199 (n ^ 2) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A104739.P401298802894424193

/-! ## A104739.P4429809973786971594

`record[A000027(n+1)%A000040(A104717(n+1))]`
-/

namespace A104739.P4429809973786971594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (n + 1)) (A000040 (A104717 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A104739.P4429809973786971594

/-! ## A104739.P6638366983264206352

`record[A028242(2*n)%A000096(A104717(n+1))]`
-/

namespace A104739.P6638366983264206352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028242 (2 * n)) (A000096 (A104717 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A104739.P6638366983264206352

/-!
# A104740: a(1) = 1; for n > 1: if n is even, a(n) = least k > 0 such that sum(i=1,n/2,a(2*i-1))/sum(j=1,n,a(j))>=1/4, or 1 if there is no such k; if n is odd, a(n) = largest k > 0 such that sum(i=1,(n+1)/2,a(2*i-1))/sum(j=1,n,a(j))<=1/3, or 1 if there is no such k.

The programs for A104740, there is no canonical definition to state claims against.
-/

/-! ## A104740.P145203514980288475

`3^(n%2)*A074944(A108411(n))`
-/

namespace A104740.P145203514980288475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n % 2) : ℤ) * A074944 (A108411 n).toNat

end

end A104740.P145203514980288475

/-! ## A104740.P7639405178060631121

`A010684(n)*A076984(A146873(n+1))`
-/

namespace A104740.P7639405178060631121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n * A076984 (A146873 (n + 1)).toNat

end

end A104740.P7639405178060631121

/-! ## A104740.P5201144949066410255

`A010873(A001317(n))*A121653(A004526(n))`
-/

namespace A104740.P5201144949066410255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A001317 n).toNat * A121653 (A004526 n).toNat

end

end A104740.P5201144949066410255

/-! ## A104740.P17883895624214070122

`A003586(A025161(n+1))*A010873(A001317(n))`
-/

namespace A104740.P17883895624214070122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003586 (A025161 (n + 1)).toNat * A010873 (A001317 n).toNat

end

end A104740.P17883895624214070122

/-! ## A104740.P13134240734754944609

`A010684(n)*A055642(A000393(n+1))`
-/

namespace A104740.P13134240734754944609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n * A055642 (A000393 (n + 1)).toNat

end

end A104740.P13134240734754944609

/-!
# A104741: First terms in the rearrangements of integer numbers (see comments).

The programs for A104741, there is no canonical definition to state claims against.
-/

/-! ## A104741.P14439586846431878126

`A336934(A334111(n+1)%A190881(n+3))`
-/

namespace A104741.P14439586846431878126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336934 (Int.tmod (A334111 (n + 1)) (A190881 (n + 3))).toNat

end

end A104741.P14439586846431878126

/-!
# A104742: Number of rooted maps of (orientable) genus 3 containing n edges.

The programs for A104742, there is no canonical definition to state claims against.
-/

/-! ## A104742.P16550187543075937613

`A238396(A167614(n+5))`
-/

namespace A104742.P16550187543075937613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238396 (A167614 (n + 5)).toNat

end

end A104742.P16550187543075937613

/-!
# A104743: a(n) = 3^n + n.

The programs for A104743, the canonical program `A104743.P17964489936834295293` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104743 has offset 0).

The definition of A104743 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n+n` (program `A104743.P17964489936834295293`, by `A104743.P17964489936834295293.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104743.P17964489936834295293

`3^n+n`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104743

/-- `3^n+n` -/
def P17964489936834295293.Spec : Prop :=
  ∀ n, (P17964489936834295293.a n : ℤ) = A104743 n

theorem P17964489936834295293.correct : P17964489936834295293.Spec := by
  intro n
  simp only [A104743]

end A104743

/-!
# A104745: a(n) = 5^n + n.

The programs for A104745, the canonical program `A104745.P954463826829694829` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104745 has offset 0).

The definition of A104745 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5^n+n` (program `A104745.P954463826829694829`, by `A104745.P954463826829694829.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104745.P954463826829694829

`5^n+n`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104745

/-- `5^n+n` -/
def P954463826829694829.Spec : Prop :=
  ∀ n, (P954463826829694829.a n : ℤ) = A104745 n

theorem P954463826829694829.correct : P954463826829694829.Spec := by
  intro n
  simp only [A104745]

end A104745

/-!
# A104746: Array T(n,k) read by antidiagonals: T(1,k) = 2^k-1 and recursively T(n,k) = T(n-1,k) + A000337(k-1), n,k >= 1.

The programs for A104746, there is no canonical definition to state claims against.
-/

/-! ## A104746.P659871240227472448

`A054143(n)+A002864(A247026(n))`
-/

namespace A104746.P659871240227472448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054143 n + A002864 (A247026 n).toNat

end

end A104746.P659871240227472448

/-! ## A104746.P12929292568012107360

`A235145(A027913(n))+A054143(n)`
-/

namespace A104746.P12929292568012107360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235145 (A027913 n).toNat + A054143 n

end

end A104746.P12929292568012107360

/-! ## A104746.P2067864447610948567

`A172471(A013612(n)^A172371(n))`
-/

namespace A104746.P2067864447610948567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (SequenceMachineLib.roundAway ((A013612 n : ℚ) ^ (A172371 n : ℤ))).toNat

end

end A104746.P2067864447610948567

/-! ## A104746.P16035211758245914855

`A102683(A008590(n)²)+A054143(n)`
-/

namespace A104746.P16035211758245914855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102683 (A008590 n ^ 2).toNat + A054143 n

end

end A104746.P16035211758245914855

/-!
# A104747: a(n) = (n-3)*2^n + n*(n+3)/2 + 3.

The programs for A104747, the canonical program `A104747.P7849291554087070091` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104747 has offset 1).

The definition of A104747 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A104747.anchor (n : ℕ) : (A104747 (n + 1) : ℚ) = (((n : ℤ) - 2) * (2 ^ (n + 1) : ℤ) : ℚ) + ((n + 1) * (n + 4) : ℚ) / 2 + 3` in `Proof.A104.A104747`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104747.P12235622232936944358

`∑{#}[n, (2^(n+1-#)-1)*(2^#-#)]`
-/

namespace A104747.P12235622232936944358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((2 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) - 1) * ((2 ^ k : ℤ) - (k : ℤ) : ℚ)

end

end A104747.P12235622232936944358

namespace A104747

/-- `∑{#}[n, (2^(n+1-#)-1)*(2^#-#)]` -/
def P12235622232936944358.Spec : Prop :=
  ∀ n, P12235622232936944358.a n = (A104747 (n + 1) : ℚ)

end A104747

/-! ## A104747.P7849291554087070091

`(n-2)*2^(n+1)+(n+1)*(n+4)/2+3`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104747

/-- `(n-2)*2^(n+1)+(n+1)*(n+4)/2+3` -/
def P7849291554087070091.Spec : Prop :=
  ∀ n, P7849291554087070091.a n = (A104747 (n + 1) : ℚ)

end A104747

/-! ## A104747.P13711830975671440692

`∑[∑[∑{#}[n, (2-C(#, n))^(n-1)]]]`
-/

namespace A104747.P13711830975671440692
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f3 n + 1), (2 - (Nat.choose k n : ℤ) : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104747.P13711830975671440692

namespace A104747

/-- `∑[∑[∑{#}[n, (2-C(#, n))^(n-1)]]]` -/
def P13711830975671440692.Spec : Prop :=
  ∀ n, P13711830975671440692.a n = (A104747 (n + 1) : ℚ)

end A104747

/-! ## A104747.P1527431275916437061

`∑[2^n-n]+2*a(n-1)` with `a(0)=1`
-/

namespace A104747.P1527431275916437061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * a (n - 1)

end

end A104747.P1527431275916437061

namespace A104747

/-- `∑[2^n-n]+2*a(n-1)` -/
def P1527431275916437061.Spec : Prop :=
  ∀ n, P1527431275916437061.a n = A104747 (n + 1)

end A104747

/-! ## A104747.P15233745592177482214

`∑[∑[lcm(n, n/2*(-2)^n)+1]]`
-/

namespace A104747.P15233745592177482214
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (SequenceMachineLib.roundAway ((n : ℚ) / 2 * ((-2) ^ n : ℚ))) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104747.P15233745592177482214

namespace A104747

/-- `∑[∑[lcm(n, n/2*(-2)^n)+1]]` -/
def P15233745592177482214.Spec : Prop :=
  ∀ n, (P15233745592177482214.a n : ℤ) = A104747 (n + 1)

end A104747

/-! ## A104747.P7075355604053286087

`∑[∑[A005183(n)]]`
-/

namespace A104747.P7075355604053286087
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005183 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104747.P7075355604053286087

namespace A104747

/-- `∑[∑[A005183(n)]]` -/
def P7075355604053286087.Spec : Prop :=
  ∀ n, P7075355604053286087.a n = A104747 (n + 1)

end A104747

/-! ## A104747.P18023293333099324874

`∑[n+A048495(n)]`
-/

namespace A104747.P18023293333099324874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A048495 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104747.P18023293333099324874

namespace A104747

/-- `∑[n+A048495(n)]` -/
def P18023293333099324874.Spec : Prop :=
  ∀ n, P18023293333099324874.a n = A104747 (n + 1)

end A104747

/-! ## A104747.P332140066411979132

`∑[∑[1+A001787(n)]]`
-/

namespace A104747.P332140066411979132
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A001787 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104747.P332140066411979132

namespace A104747

/-- `∑[∑[1+A001787(n)]]` -/
def P332140066411979132.Spec : Prop :=
  ∀ n, P332140066411979132.a n = A104747 (n + 1)

end A104747

/-! ## A104747.P509041743768844388

`∑[A343291(n+1)-1]`
-/

namespace A104747.P509041743768844388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343291 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104747.P509041743768844388

namespace A104747

/-- `∑[A343291(n+1)-1]` -/
def P509041743768844388.Spec : Prop :=
  ∀ n, P509041743768844388.a n = A104747 (n + 1)

end A104747

/-! ## A104747.P7190473774590306797

`∑[A000337(n)+n+1]`
-/

namespace A104747.P7190473774590306797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000337 n + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104747.P7190473774590306797

namespace A104747

/-- `∑[A000337(n)+n+1]` -/
def P7190473774590306797.Spec : Prop :=
  ∀ n, P7190473774590306797.a n = A104747 (n + 1)

end A104747

/-! ## A104747.P2796207665867969865

`∑[∑[A048494(∑[n])]]`
-/

namespace A104747.P2796207665867969865
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048494 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104747.P2796207665867969865

namespace A104747

/-- `∑[∑[A048494(∑[n])]]` -/
def P2796207665867969865.Spec : Prop :=
  ∀ n, P2796207665867969865.a n = A104747 (n + 1)

end A104747

/-!
# A104758: Number of cubes m = k^3 such that n <= m <= (n+1)^2.

The programs for A104758, there is no canonical definition to state claims against.
-/

/-! ## A104758.P3050772343860571609

`A100196(n)+A100204(n)-A048766(n)`
-/

namespace A104758.P3050772343860571609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 n + (A100204 n - A048766 n)

end

end A104758.P3050772343860571609

/-!
# A104759: Concatenation of digits of natural numbers from n down to 1.

The programs for A104759, there is no canonical definition to state claims against.
-/

/-! ## A104759.P14012307655666550143

`A138793(n+1)%(10^(n+1))`
-/

namespace A104759.P14012307655666550143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A138793 (n + 1)) (10 ^ (n + 1) : ℤ)

end

end A104759.P14012307655666550143

/-! ## A104759.P4187272052171124607

`∑[10^n*A033307(n)]`
-/

namespace A104759.P4187272052171124607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) * A033307 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104759.P4187272052171124607

/-! ## A104759.P12083712116618413415

`∑[Δ[A054632(n)]*A011557(n)]`
-/

namespace A104759.P12083712116618413415
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054632 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * A011557 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104759.P12083712116618413415

/-! ## A104759.P2384678355898694422

`∑[A007376(n+1)*A011557(n)]`
-/

namespace A104759.P2384678355898694422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 (n + 1) * A011557 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104759.P2384678355898694422

/-! ## A104759.P2238473361493121417

`∑[A007376(n+1)*A178501(n+1)]`
-/

namespace A104759.P2238473361493121417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 (n + 1) * A178501 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104759.P2238473361493121417

/-! ## A104759.P18369104822278322902

`∑[A011557(n)*A244426(A038722(n+1))]`
-/

namespace A104759.P18369104822278322902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 n * A244426 (A038722 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104759.P18369104822278322902

/-! ## A104759.P11089221702631838998

`∑[A000030(A259434(n+1))*A011557(n)]`
-/

namespace A104759.P11089221702631838998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000030 (A259434 (n + 1)).toNat * A011557 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104759.P11089221702631838998

/-!
# A104760: Smallest semiprime containing exactly n 7's.

The programs for A104760, there is no canonical definition to state claims against.
-/

/-! ## A104760.P2049129121262472701

`A106662(n+1)^C(n, 6)!`
-/

namespace A104760.P2049129121262472701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106662 (n + 1) ^ Nat.factorial (Nat.choose n 6)

end

end A104760.P2049129121262472701

/-! ## A104760.P3370476861481972450

`A106662(A143796(∑[n]))`
-/

namespace A104760.P3370476861481972450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106662 (A143796 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A104760.P3370476861481972450

/-!
# A104762: Triangle read by rows: row n contains first n nonzero Fibonacci numbers in decreasing order.

The programs for A104762, the canonical program `A104762.P3269042206724362753` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104762 has offset 1).

The definition of A104762 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A104762.P3269042206724362753

`A000045(row(n)+1-col(n))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A104762

/-- `A000045(row(n)+1-col(n))` -/
def P3269042206724362753.Spec : Prop :=
  ∀ n, P3269042206724362753.a n = A104762 (n + 1)

theorem P3269042206724362753.correct : P3269042206724362753.Spec := by
  intro n
  simp only [A104762, Nat.add_sub_cancel]

end A104762

/-! ## A104762.P9383049068967858797

`gcd(T(n-2,k)+T(n-1,k), T(n-1,k-1))` with `a(0)=1`
-/

namespace A104762.P9383049068967858797
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.gcd (SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp a n) (SequenceMachineLib.triUpLeft a n)

end

end A104762.P9383049068967858797

namespace A104762

/-- `gcd(T(n-2,k)+T(n-1,k), T(n-1,k-1))` -/
def P9383049068967858797.Spec : Prop :=
  ∀ n, (P9383049068967858797.a n : ℤ) = A104762 (n + 1)

end A104762

/-! ## A104762.P13676386888216657606

`or(T(n-1,k)+T(n-2,k), T(n-1,k-1))` with `a(0)=1`
-/

namespace A104762.P13676386888216657606
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (SequenceMachineLib.triUp a n + SequenceMachineLib.triUp2 a n) (SequenceMachineLib.triUpLeft a n)

end

end A104762.P13676386888216657606

namespace A104762

/-- `or(T(n-1,k)+T(n-2,k), T(n-1,k-1))` -/
def P13676386888216657606.Spec : Prop :=
  ∀ n, (P13676386888216657606.a n : ℤ) = A104762 (n + 1)

end A104762

/-! ## A104762.P7118181779136533398

`Δ[row(n)]+T(n-1,k)+T(n-1,k+1)` with `a(0)=1`
-/

namespace A104762.P7118181779136533398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + SequenceMachineLib.triUp a n + SequenceMachineLib.triUpRight a n

end

end A104762.P7118181779136533398

namespace A104762

/-- `Δ[row(n)]+T(n-1,k)+T(n-1,k+1)` -/
def P7118181779136533398.Spec : Prop :=
  ∀ n, P7118181779136533398.a n = A104762 (n + 1)

end A104762

/-! ## A104762.P18086431629994950144

`T(n-2,k)+T(n-1,k)+Δ[row(n)]` with `a(0)=1`
-/

namespace A104762.P18086431629994950144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp a n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A104762.P18086431629994950144

namespace A104762

/-- `T(n-2,k)+T(n-1,k)+Δ[row(n)]` -/
def P18086431629994950144.Spec : Prop :=
  ∀ n, P18086431629994950144.a n = A104762 (n + 1)

end A104762

/-! ## A104762.P12595329433215129266

`round(sqrt((T(n-2,k)+T(n-1,k))²+1))` with `a(0)=1, a(1)=1`
-/

namespace A104762.P12595329433215129266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.roundAway (Real.sqrt ((SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp a n) ^ 2 + 1 : ℝ))

end

end A104762.P12595329433215129266

namespace A104762

/-- `round(sqrt((T(n-2,k)+T(n-1,k))²+1))` -/
def P12595329433215129266.Spec : Prop :=
  ∀ n, P12595329433215129266.a n = A104762 (n + 1)

end A104762

/-! ## A104762.P4694644075793283034

`T(1, 2*T(n-1,k))+T(n-1,k)+T(n-1,k+1)` with `a(0)=1`
-/

namespace A104762.P4694644075793283034
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a 1 (2 * SequenceMachineLib.triUp a n : ℤ) + SequenceMachineLib.triUp a n + SequenceMachineLib.triUpRight a n

end

end A104762.P4694644075793283034

namespace A104762

/-- `T(1, 2*T(n-1,k))+T(n-1,k)+T(n-1,k+1)` -/
def P4694644075793283034.Spec : Prop :=
  ∀ n, (P4694644075793283034.a n : ℤ) = A104762 (n + 1)

end A104762

/-! ## A104762.P9779907743643929428

`T(1-T(n-1,k), T(n-1,k))+T(n-1,k)+T(n-1,k+1)` with `a(0)=1`
-/

namespace A104762.P9779907743643929428
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (1 - ((SequenceMachineLib.triUp a n : ℕ) : ℤ)) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) + SequenceMachineLib.triUp a n + SequenceMachineLib.triUpRight a n

end

end A104762.P9779907743643929428

namespace A104762

/-- `T(1-T(n-1,k), T(n-1,k))+T(n-1,k)+T(n-1,k+1)` -/
def P9779907743643929428.Spec : Prop :=
  ∀ n, (P9779907743643929428.a n : ℤ) = A104762 (n + 1)

end A104762

/-! ## A104762.P691358194378542423

`T(T(n-1,k+1), T(n-1,k)+T(n-1,k+1))+T(n-1,k)+T(n-1,k+1)` with `a(0)=1`
-/

namespace A104762.P691358194378542423
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpRight a n : ℤ) + SequenceMachineLib.triUp a n + SequenceMachineLib.triUpRight a n

end

end A104762.P691358194378542423

namespace A104762

/-- `T(T(n-1,k+1), T(n-1,k)+T(n-1,k+1))+T(n-1,k)+T(n-1,k+1)` -/
def P691358194378542423.Spec : Prop :=
  ∀ n, (P691358194378542423.a n : ℤ) = A104762 (n + 1)

end A104762

/-! ## A104762.P13349599011410745717

`T(n-1,k-1)+(1-T(n-1,k-1))*(T(n-1,k)+T(n-1,k+1)-T(n-1,k-1))` with `a(0)=1`
-/

namespace A104762.P13349599011410745717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (1 - SequenceMachineLib.triUpLeft a n) * (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpRight a n - SequenceMachineLib.triUpLeft a n)

end

end A104762.P13349599011410745717

namespace A104762

/-- `T(n-1,k-1)+(1-T(n-1,k-1))*(T(n-1,k)+T(n-1,k+1)-T(n-1,k-1))` -/
def P13349599011410745717.Spec : Prop :=
  ∀ n, P13349599011410745717.a n = A104762 (n + 1)

end A104762

/-! ## A104762.P15639940252542537090

`T(n-1,k-1)+(1-T(n-1,k-1))*(T(n-2,k)+T(n-1,k)-T(n-1,k-1))` with `a(0)=1`
-/

namespace A104762.P15639940252542537090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (1 - SequenceMachineLib.triUpLeft a n) * (SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A104762.P15639940252542537090

namespace A104762

/-- `T(n-1,k-1)+(1-T(n-1,k-1))*(T(n-2,k)+T(n-1,k)-T(n-1,k-1))` -/
def P15639940252542537090.Spec : Prop :=
  ∀ n, P15639940252542537090.a n = A104762 (n + 1)

end A104762

/-! ## A104762.P17555359938886270533

`T(n-2,k)+T(n-1,k-1)+T(n-1,k)-(T(row(n)-3, col(n)-1)+T(n-2,k-1))` with `a(0)=1`
-/

namespace A104762.P17555359938886270533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n - (SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 3) ((SequenceMachineLib.triCol n : ℤ) - 1) + SequenceMachineLib.triUp2Left a n)

end

end A104762.P17555359938886270533

namespace A104762

/-- `T(n-2,k)+T(n-1,k-1)+T(n-1,k)-(T(row(n)-3, col(n)-1)+T(n-2,k-1))` -/
def P17555359938886270533.Spec : Prop :=
  ∀ n, P17555359938886270533.a n = A104762 (n + 1)

end A104762

/-! ## A104762.P1235310272189492750

`A129713(n)+T(n-2,k)` with `a(0)=1`
-/

namespace A104762.P1235310272189492750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A129713 n + SequenceMachineLib.triUp2 a n

end

end A104762.P1235310272189492750

namespace A104762

/-- `A129713(n)+T(n-2,k)` -/
def P1235310272189492750.Spec : Prop :=
  ∀ n, P1235310272189492750.a n = A104762 (n + 1)

end A104762

/-! ## A104762.P5654102464853426713

`gcd(T(n-1,k-1), A058071(n))` with `a(0)=1`
-/

namespace A104762.P5654102464853426713
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.gcd ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) (A058071 n)

end

end A104762.P5654102464853426713

namespace A104762

/-- `gcd(T(n-1,k-1), A058071(n))` -/
def P5654102464853426713.Spec : Prop :=
  ∀ n, (P5654102464853426713.a n : ℤ) = A104762 (n + 1)

end A104762

/-! ## A104762.P5947559203117198952

`A000045(1+row(n)-col(n))`
-/

namespace A104762.P5947559203117198952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (1 + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A104762.P5947559203117198952

namespace A104762

/-- `A000045(1+row(n)-col(n))` -/
def P5947559203117198952.Spec : Prop :=
  ∀ n, P5947559203117198952.a n = A104762 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5947559203117198952.correct : P5947559203117198952.Spec := by
  sequence_tactic Tactics.offset_window_closers [A104762] [A104762.P5947559203117198952.a, A104762.P3269042206724362753.a] []

end A104762

/-! ## A104762.P13760942426816146885

`A212804(row(n)-col(n)+2)`
-/

namespace A104762.P13760942426816146885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 2).toNat

end

end A104762.P13760942426816146885

namespace A104762

/-- `A212804(row(n)-col(n)+2)` -/
def P13760942426816146885.Spec : Prop :=
  ∀ n, P13760942426816146885.a n = A104762 (n + 1)

end A104762

/-! ## A104762.P17027989488132899519

`A123231(A099375(n))`
-/

namespace A104762.P17027989488132899519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123231 (A099375 n).toNat

end

end A104762.P17027989488132899519

namespace A104762

/-- `A123231(A099375(n))` -/
def P17027989488132899519.Spec : Prop :=
  ∀ n, P17027989488132899519.a n = A104762 (n + 1)

end A104762

/-! ## A104762.P2914158612771401969

`A059974(A104887(n+1))`
-/

namespace A104762.P2914158612771401969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059974 (A104887 (n + 1)).toNat

end

end A104762.P2914158612771401969

namespace A104762

/-- `A059974(A104887(n+1))` -/
def P2914158612771401969.Spec : Prop :=
  ∀ n, P2914158612771401969.a n = A104762 (n + 1)

end A104762

/-! ## A104762.P1927967375137609694

`A094441(n)/A007318(n)`
-/

namespace A104762.P1927967375137609694
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094441 n : ℚ) / (A007318 n : ℚ)

end

end A104762.P1927967375137609694

namespace A104762

/-- `A094441(n)/A007318(n)` -/
def P1927967375137609694.Spec : Prop :=
  ∀ n, P1927967375137609694.a n = (A104762 (n + 1) : ℚ)

end A104762

/-! ## A104762.P562363715001893553

`A109906(n)/A094436(n)`
-/

namespace A104762.P562363715001893553
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109906 n : ℚ) / (A094436 n : ℚ)

end

end A104762.P562363715001893553

namespace A104762

/-- `A109906(n)/A094436(n)` -/
def P562363715001893553.Spec : Prop :=
  ∀ n, P562363715001893553.a n = (A104762 (n + 1) : ℚ)

end A104762

/-!
# A104763: Triangle read by rows: Fibonacci(1), Fibonacci(2), ..., Fibonacci(n) in row n.

The programs for A104763, the canonical program `A104763.P8153138766110593277` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104763 has offset 1).

The definition of A104763 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A104763.P8153138766110593277

`A000045(col(n)+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A104763

/-- `A000045(col(n)+1)` -/
def P8153138766110593277.Spec : Prop :=
  ∀ n, P8153138766110593277.a n = A104763 (n + 1)

theorem P8153138766110593277.correct : P8153138766110593277.Spec := by
  intro n
  simp only [A104763, Nat.add_sub_cancel]

end A104763

/-! ## A104763.P5940968475510924820

`gcd(T(n-1,k), a(n-1)+a(n-2))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A104763.P5940968475510924820
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  Nat.gcd (SequenceMachineLib.triUp a n) (a (n - 1) + a (n - 2))

end

end A104763.P5940968475510924820

namespace A104763

/-- `gcd(T(n-1,k), a(n-1)+a(n-2))` -/
def P5940968475510924820.Spec : Prop :=
  ∀ n, (P5940968475510924820.a n : ℤ) = A104763 (n + 1)

end A104763

/-! ## A104763.P17270070365532439233

`A212804(2+col(n))`
-/

namespace A104763.P17270070365532439233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (2 + SequenceMachineLib.triCol n)

end

end A104763.P17270070365532439233

namespace A104763

/-- `A212804(2+col(n))` -/
def P17270070365532439233.Spec : Prop :=
  ∀ n, P17270070365532439233.a n = A104763 (n + 1)

end A104763

/-! ## A104763.P4209499263692035705

`A324969(2+col(n))`
-/

namespace A104763.P4209499263692035705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324969 (2 + SequenceMachineLib.triCol n)

end

end A104763.P4209499263692035705

namespace A104763

/-- `A324969(2+col(n))` -/
def P4209499263692035705.Spec : Prop :=
  ∀ n, P4209499263692035705.a n = A104763 (n + 1)

end A104763

/-! ## A104763.P1786305763708428833

`A193588(n)-T(n-1,k-1)` with `a(0)=1`
-/

namespace A104763.P1786305763708428833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A193588 n - SequenceMachineLib.triUpLeft a n

end

end A104763.P1786305763708428833

namespace A104763

/-- `A193588(n)-T(n-1,k-1)` -/
def P1786305763708428833.Spec : Prop :=
  ∀ n, P1786305763708428833.a n = A104763 (n + 1)

end A104763

/-! ## A104763.P1790122526540579303

`A122075(C(col(n), 2))`
-/

namespace A104763.P1790122526540579303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122075 (Nat.choose (SequenceMachineLib.triCol n) 2)

end

end A104763.P1790122526540579303

namespace A104763

/-- `A122075(C(col(n), 2))` -/
def P1790122526540579303.Spec : Prop :=
  ∀ n, P1790122526540579303.a n = A104763 (n + 1)

end A104763

/-! ## A104763.P5452622128258527536

`or(T(n-1,k), A128541(n))` with `a(0)=1`
-/

namespace A104763.P5452622128258527536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (SequenceMachineLib.triUp a n) (A128541 n)

end

end A104763.P5452622128258527536

namespace A104763

/-- `or(T(n-1,k), A128541(n))` -/
def P5452622128258527536.Spec : Prop :=
  ∀ n, P5452622128258527536.a n = A104763 (n + 1)

end A104763

/-! ## A104763.P3887736757808914321

`A037027(∑{#}[col(n), #])`
-/

namespace A104763.P3887736757808914321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037027 (∑ k ∈ Finset.range (f1 n + 1), k)

end

end A104763.P3887736757808914321

namespace A104763

/-- `A037027(∑{#}[col(n), #])` -/
def P3887736757808914321.Spec : Prop :=
  ∀ n, P3887736757808914321.a n = A104763 (n + 1)

end A104763

/-! ## A104763.P9413644588519791576

`sqrt(A007598(col(n)+1))`
-/

namespace A104763.P9413644588519791576
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A007598 (SequenceMachineLib.triCol n + 1) : ℝ)

end

end A104763.P9413644588519791576

namespace A104763

/-- `sqrt(A007598(col(n)+1))` -/
def P9413644588519791576.Spec : Prop :=
  ∀ n, P9413644588519791576.a n = (A104763 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9413644588519791576.correct : P9413644588519791576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104763] [A104763.P9413644588519791576.a, A104763.P8153138766110593277.a] [A000045, A000045.P11838749114346432762.a, A007598, A007598.P12226372241189459830.a]

end A104763

/-! ## A104763.P7684123019603732312

`1+A000071(col(n)+1)`
-/

namespace A104763.P7684123019603732312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A000071 (SequenceMachineLib.triCol n + 1)

end

end A104763.P7684123019603732312

namespace A104763

/-- `1+A000071(col(n)+1)` -/
def P7684123019603732312.Spec : Prop :=
  ∀ n, P7684123019603732312.a n = A104763 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7684123019603732312.correct : P7684123019603732312.Spec := by
  intro n
  simp only [A104763, Nat.add_sub_cancel, A104763.P7684123019603732312.a, A104763.P8153138766110593277.a, A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A104763

/-! ## A104763.P12636258319976916243

`A204922(∑{#}[col(n)+1, #])`
-/

namespace A104763.P12636258319976916243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204922 (∑ k ∈ Finset.range (f1 n + 1), k)

end

end A104763.P12636258319976916243

namespace A104763

/-- `A204922(∑{#}[col(n)+1, #])` -/
def P12636258319976916243.Spec : Prop :=
  ∀ n, P12636258319976916243.a n = A104763 (n + 1)

end A104763

/-! ## A104763.P10136104618796810871

`A016095(A112367(n))`
-/

namespace A104763.P10136104618796810871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016095 (A112367 n).toNat

end

end A104763.P10136104618796810871

namespace A104763

/-- `A016095(A112367(n))` -/
def P10136104618796810871.Spec : Prop :=
  ∀ n, P10136104618796810871.a n = A104763 (n + 1)

end A104763

/-! ## A104763.P18293874303828672565

`A059974(A037126(n+1))`
-/

namespace A104763.P18293874303828672565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059974 (A037126 (n + 1)).toNat

end

end A104763.P18293874303828672565

namespace A104763

/-- `A059974(A037126(n+1))` -/
def P18293874303828672565.Spec : Prop :=
  ∀ n, P18293874303828672565.a n = A104763 (n + 1)

end A104763

/-! ## A104763.P18129079860833173718

`A097575(A174028(n)-2)`
-/

namespace A104763.P18129079860833173718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097575 (A174028 n - 2).toNat

end

end A104763.P18129079860833173718

namespace A104763

/-- `A097575(A174028(n)-2)` -/
def P18129079860833173718.Spec : Prop :=
  ∀ n, P18129079860833173718.a n = A104763 (n + 1)

end A104763

/-! ## A104763.P3558269849059600602

`A193588(n-A123578(n))`
-/

namespace A104763.P3558269849059600602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193588 ((n : ℤ) - A123578 n).toNat

end

end A104763.P3558269849059600602

namespace A104763

/-- `A193588(n-A123578(n))` -/
def P3558269849059600602.Spec : Prop :=
  ∀ n, P3558269849059600602.a n = A104763 (n + 1)

end A104763

/-! ## A104763.P874157982319828130

`A193588(n)-A141169(n)`
-/

namespace A104763.P874157982319828130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193588 n - A141169 n

end

end A104763.P874157982319828130

namespace A104763

/-- `A193588(n)-A141169(n)` -/
def P874157982319828130.Spec : Prop :=
  ∀ n, P874157982319828130.a n = A104763 (n + 1)

end A104763

/-! ## A104763.P7484022973136519025

`A094436(n)/A007318(n)`
-/

namespace A104763.P7484022973136519025
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094436 n : ℚ) / (A007318 n : ℚ)

end

end A104763.P7484022973136519025

namespace A104763

/-- `A094436(n)/A007318(n)` -/
def P7484022973136519025.Spec : Prop :=
  ∀ n, P7484022973136519025.a n = (A104763 (n + 1) : ℚ)

end A104763

/-! ## A104763.P7050988955548970506

`A109906(n)/A094441(n)`
-/

namespace A104763.P7050988955548970506
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109906 n : ℚ) / (A094441 n : ℚ)

end

end A104763.P7050988955548970506

namespace A104763

/-- `A109906(n)/A094441(n)` -/
def P7050988955548970506.Spec : Prop :=
  ∀ n, P7050988955548970506.a n = (A104763 (n + 1) : ℚ)

end A104763

/-! ## A104763.P7597573106491401484

`A153281(n)/A130321(n)`
-/

namespace A104763.P7597573106491401484
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153281 n : ℚ) / (A130321 n : ℚ)

end

end A104763.P7597573106491401484

namespace A104763

/-- `A153281(n)/A130321(n)` -/
def P7597573106491401484.Spec : Prop :=
  ∀ n, P7597573106491401484.a n = (A104763 (n + 1) : ℚ)

end A104763

/-! ## A104763.P10438505090467848672

`A132921(n+1)-A003056(n)`
-/

namespace A104763.P10438505090467848672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132921 (n + 1) - A003056 n

end

end A104763.P10438505090467848672

namespace A104763

/-- `A132921(n+1)-A003056(n)` -/
def P10438505090467848672.Spec : Prop :=
  ∀ n, P10438505090467848672.a n = A104763 (n + 1)

end A104763

/-!
# A104764: Triangle T(n,k) = Lucas(n-k+1) read by rows, 1<=k<=n.

The programs for A104764, the canonical program `A104764.P2074096875796144284` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104764 has offset 1).

The definition of A104764 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000032(row(n)+1-col(n))` (program `A104764.P2074096875796144284`, by `A104764.P2074096875796144284.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104764.P2074096875796144284

`A000032(row(n)+1-col(n))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A104764

/-- `A000032(row(n)+1-col(n))` -/
def P2074096875796144284.Spec : Prop :=
  ∀ n, P2074096875796144284.a n = A104764 (n + 1)

theorem P2074096875796144284.correct : P2074096875796144284.Spec := by
  intro n
  simp only [A104764, Nat.add_sub_cancel]

end A104764

/-! ## A104764.P3878457934454578657

`A000032(row(n)-col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A104764.P3878457934454578657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1).toNat

end

end A104764.P3878457934454578657

namespace A104764

/-- `A000032(row(n)-col(n)+1)` -/
def P3878457934454578657.Spec : Prop :=
  ∀ n, P3878457934454578657.a n = A104764 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P3878457934454578657.correct : P3878457934454578657.Spec := by
  sequence_tactic Tactics.offset_window_closers [A104764] [A104764.P3878457934454578657.a, A104764.P2074096875796144284.a] []

end A104764

/-! ## A104764.P236717115748949564

`A000204(row(n)+1-col(n))`
-/

namespace A104764.P236717115748949564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (SequenceMachineLib.triRow n + 1 - SequenceMachineLib.triCol n)

end

end A104764.P236717115748949564

namespace A104764

/-- `A000204(row(n)+1-col(n))` -/
def P236717115748949564.Spec : Prop :=
  ∀ n, P236717115748949564.a n = A104764 (n + 1)

end A104764

/-! ## A104764.P2869561447224601961

`A000032(row(n)+1-(col(n)+1)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A104764.P2869561447224601961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ) + 1).toNat

end

end A104764.P2869561447224601961

namespace A104764

/-- `A000032(row(n)+1-(col(n)+1)+1)` -/
def P2869561447224601961.Spec : Prop :=
  ∀ n, P2869561447224601961.a n = A104764 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2869561447224601961.correct : P2869561447224601961.Spec := by
  sequence_tactic Tactics.offset_window_closers [A104764] [A104764.P2869561447224601961.a, A104764.P2074096875796144284.a] []

end A104764

/-! ## A104764.P14368264109472430045

`or(T(n-1,k)+T(n-2,k), T(n-1,k-1))` with `a(0)=1, a(1)=3`
-/

namespace A104764.P14368264109472430045
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  Nat.lor (SequenceMachineLib.triUp a n + SequenceMachineLib.triUp2 a n) (SequenceMachineLib.triUpLeft a n)

end

end A104764.P14368264109472430045

namespace A104764

/-- `or(T(n-1,k)+T(n-2,k), T(n-1,k-1))` -/
def P14368264109472430045.Spec : Prop :=
  ∀ n, (P14368264109472430045.a n : ℤ) = A104764 (n + 1)

end A104764

/-! ## A104764.P9796798941021254782

`T(n-2,k)+T(n-1,k-1)+T(n-1,k)-(T(row(n)-3, col(n)-1)+T(n-2,k-1))` with `a(0)=1, a(1)=3`
-/

namespace A104764.P9796798941021254782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n - (SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 3) ((SequenceMachineLib.triCol n : ℤ) - 1) + SequenceMachineLib.triUp2Left a n)

end

end A104764.P9796798941021254782

namespace A104764

/-- `T(n-2,k)+T(n-1,k-1)+T(n-1,k)-(T(row(n)-3, col(n)-1)+T(n-2,k-1))` -/
def P9796798941021254782.Spec : Prop :=
  ∀ n, P9796798941021254782.a n = A104764 (n + 1)

end A104764

/-! ## A104764.P1961858696966872354

`abs(A075193(row(n)-col(n)))`
-/

namespace A104764.P1961858696966872354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A075193 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n)|

end

end A104764.P1961858696966872354

namespace A104764

/-- `abs(A075193(row(n)-col(n)))` -/
def P1961858696966872354.Spec : Prop :=
  ∀ n, P1961858696966872354.a n = A104764 (n + 1)

end A104764

/-! ## A104764.P5712246509042344153

`A000204(1+row(n)-col(n))`
-/

namespace A104764.P5712246509042344153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (1 + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A104764.P5712246509042344153

namespace A104764

/-- `A000204(1+row(n)-col(n))` -/
def P5712246509042344153.Spec : Prop :=
  ∀ n, P5712246509042344153.a n = A104764 (n + 1)

end A104764

/-! ## A104764.P13309196248286650282

`A001610(row(n)-col(n))+1`
-/

namespace A104764.P13309196248286650282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001610 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n) + 1

end

end A104764.P13309196248286650282

namespace A104764

/-- `A001610(row(n)-col(n))+1` -/
def P13309196248286650282.Spec : Prop :=
  ∀ n, P13309196248286650282.a n = A104764 (n + 1)

end A104764

/-! ## A104764.P11554254844731257147

`A001612(C(comp[∑[n]]-n, 2)-n)-1`
-/

namespace A104764.P11554254844731257147
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001612 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n) - 1

end

end A104764.P11554254844731257147

namespace A104764

/-- `A001612(C(comp[∑[n]]-n, 2)-n)-1` -/
def P11554254844731257147.Spec : Prop :=
  ∀ n, P11554254844731257147.a n = A104764 (n + 1)

end A104764

/-! ## A104764.P3122385799855915708

`A000211(C(comp[∑[n]]-n, 2)-n)-2`
-/

namespace A104764.P3122385799855915708
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000211 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n) - 2

end

end A104764.P3122385799855915708

namespace A104764

/-- `A000211(C(comp[∑[n]]-n, 2)-n)-2` -/
def P3122385799855915708.Spec : Prop :=
  ∀ n, P3122385799855915708.a n = A104764 (n + 1)

end A104764

/-! ## A104764.P698396728436062613

`A280690(2*(C(comp[∑[n]]-n, 2)-n))`
-/

namespace A104764.P698396728436062613
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280690 (2 * ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ))).toNat

end

end A104764.P698396728436062613

namespace A104764

/-- `A280690(2*(C(comp[∑[n]]-n, 2)-n))` -/
def P698396728436062613.Spec : Prop :=
  ∀ n, P698396728436062613.a n = A104764 (n + 1)

end A104764

/-! ## A104764.P8075580729702792421

`A280689(4*(C(comp[∑[n]]-n, 2)-n))`
-/

namespace A104764.P8075580729702792421
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280689 (4 * ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ))).toNat

end

end A104764.P8075580729702792421

namespace A104764

/-- `A280689(4*(C(comp[∑[n]]-n, 2)-n))` -/
def P8075580729702792421.Spec : Prop :=
  ∀ n, P8075580729702792421.a n = A104764 (n + 1)

end A104764

/-! ## A104764.P8319299072663463972

`A280154(C(comp[∑[n]]-n, 2)-n)/5`
-/

namespace A104764.P8319299072663463972
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A280154 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n) : ℚ) / 5

end

end A104764.P8319299072663463972

namespace A104764

/-- `A280154(C(comp[∑[n]]-n, 2)-n)/5` -/
def P8319299072663463972.Spec : Prop :=
  ∀ n, P8319299072663463972.a n = (A104764 (n + 1) : ℚ)

end A104764

/-! ## A104764.P16979466702257698421

`A001610(C(comp[∑[n]]-n, 2)-(n+1))+1`
-/

namespace A104764.P16979466702257698421
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001610 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - (n + 1)) + 1

end

end A104764.P16979466702257698421

namespace A104764

/-- `A001610(C(comp[∑[n]]-n, 2)-(n+1))+1` -/
def P16979466702257698421.Spec : Prop :=
  ∀ n, P16979466702257698421.a n = A104764 (n + 1)

end A104764

/-! ## A104764.P7769304778768287080

`A022112(C(comp[∑[n]]-n, 2)-(n+1))/2`
-/

namespace A104764.P7769304778768287080
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022112 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - (n + 1)) : ℚ) / 2

end

end A104764.P7769304778768287080

namespace A104764

/-- `A022112(C(comp[∑[n]]-n, 2)-(n+1))/2` -/
def P7769304778768287080.Spec : Prop :=
  ∀ n, P7769304778768287080.a n = (A104764 (n + 1) : ℚ)

end A104764

/-! ## A104764.P125420061018971658

`A082587(A099375(n))`
-/

namespace A104764.P125420061018971658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082587 (A099375 n).toNat

end

end A104764.P125420061018971658

namespace A104764

/-- `A082587(A099375(n))` -/
def P125420061018971658.Spec : Prop :=
  ∀ n, P125420061018971658.a n = A104764 (n + 1)

end A104764

/-! ## A104764.P4977404378522977839

`A115339(A212012(n+1))`
-/

namespace A104764.P4977404378522977839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115339 (A212012 (n + 1)).toNat

end

end A104764.P4977404378522977839

namespace A104764

/-- `A115339(A212012(n+1))` -/
def P4977404378522977839.Spec : Prop :=
  ∀ n, P4977404378522977839.a n = A104764 (n + 1)

end A104764

/-! ## A104764.P14218143050028795883

`A245962(A128177(n+1))`
-/

namespace A104764.P14218143050028795883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245962 (A128177 (n + 1)).toNat

end

end A104764.P14218143050028795883

namespace A104764

/-- `A245962(A128177(n+1))` -/
def P14218143050028795883.Spec : Prop :=
  ∀ n, P14218143050028795883.a n = A104764 (n + 1)

end A104764

/-! ## A104764.P3885711088221832678

`A284115(n+1)/A104765(n+1)`
-/

namespace A104764.P3885711088221832678
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A284115 (n + 1) : ℚ) / (A104765 (n + 1) : ℚ)

end

end A104764.P3885711088221832678

namespace A104764

/-- `A284115(n+1)/A104765(n+1)` -/
def P3885711088221832678.Spec : Prop :=
  ∀ n, P3885711088221832678.a n = (A104764 (n + 1) : ℚ)

end A104764

/-!
# A104765: Triangle T(n,k) read by rows: row n contains the first n Lucas numbers A000204.

The programs for A104765, the canonical program `A104765.P13090306459850075409` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104765 has offset 1).

The definition of A104765 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A104765.P13090306459850075409

`A000204(col(n)+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A104765

/-- `A000204(col(n)+1)` -/
def P13090306459850075409.Spec : Prop :=
  ∀ n, P13090306459850075409.a n = A104765 (n + 1)

theorem P13090306459850075409.correct : P13090306459850075409.Spec := by
  intro n
  simp only [A104765, Nat.add_sub_cancel]

end A104765

/-! ## A104765.P1970320964246795566

`abs(A075193(col(n)))`
-/

namespace A104765.P1970320964246795566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A075193 (SequenceMachineLib.triCol n)|

end

end A104765.P1970320964246795566

namespace A104765

/-- `abs(A075193(col(n)))` -/
def P1970320964246795566.Spec : Prop :=
  ∀ n, P1970320964246795566.a n = A104765 (n + 1)

end A104765

/-! ## A104765.P10550339648426633521

`A000032(1+col(n))`
-/

namespace A104765.P10550339648426633521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (1 + SequenceMachineLib.triCol n)

end

end A104765.P10550339648426633521

namespace A104765

/-- `A000032(1+col(n))` -/
def P10550339648426633521.Spec : Prop :=
  ∀ n, P10550339648426633521.a n = A104765 (n + 1)

end A104765

/-! ## A104765.P6609144099493525412

`A001610(col(n))+1`
-/

namespace A104765.P6609144099493525412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001610 (SequenceMachineLib.triCol n) + 1

end

end A104765.P6609144099493525412

namespace A104765

/-- `A001610(col(n))+1` -/
def P6609144099493525412.Spec : Prop :=
  ∀ n, P6609144099493525412.a n = A104765 (n + 1)

end A104765

/-! ## A104765.P9497224302683063337

`sqrt(A001254(col(n)+1))`
-/

namespace A104765.P9497224302683063337
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001254 (SequenceMachineLib.triCol n + 1) : ℝ)

end

end A104765.P9497224302683063337

namespace A104765

/-- `sqrt(A001254(col(n)+1))` -/
def P9497224302683063337.Spec : Prop :=
  ∀ n, P9497224302683063337.a n = (A104765 (n + 1) : ℝ)

end A104765

/-! ## A104765.P15330153352433416401

`A060922(A112367(n))`
-/

namespace A104765.P15330153352433416401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060922 (A112367 n).toNat

end

end A104765.P15330153352433416401

namespace A104765

/-- `A060922(A112367(n))` -/
def P15330153352433416401.Spec : Prop :=
  ∀ n, P15330153352433416401.a n = A104765 (n + 1)

end A104765

/-! ## A104765.P18282024818191995764

`abs(A075193(A002262(n)))`
-/

namespace A104765.P18282024818191995764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A075193 (A002262 n).toNat|

end

end A104765.P18282024818191995764

namespace A104765

/-- `abs(A075193(A002262(n)))` -/
def P18282024818191995764.Spec : Prop :=
  ∀ n, P18282024818191995764.a n = A104765 (n + 1)

end A104765

/-! ## A104765.P7673953772623433098

`A082587(A158405(n+1))`
-/

namespace A104765.P7673953772623433098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082587 (A158405 (n + 1)).toNat

end

end A104765.P7673953772623433098

namespace A104765

/-- `A082587(A158405(n+1))` -/
def P7673953772623433098.Spec : Prop :=
  ∀ n, P7673953772623433098.a n = A104765 (n + 1)

end A104765

/-! ## A104765.P7715024929882092030

`A193588(n)+A141169(n)`
-/

namespace A104765.P7715024929882092030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193588 n + A141169 n

end

end A104765.P7715024929882092030

namespace A104765

/-- `A193588(n)+A141169(n)` -/
def P7715024929882092030.Spec : Prop :=
  ∀ n, P7715024929882092030.a n = A104765 (n + 1)

end A104765

/-! ## A104765.P13715116091399157888

`A104763(n+1)+2*A141169(n)`
-/

namespace A104765.P13715116091399157888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104763 (n + 1) + 2 * A141169 n

end

end A104765.P13715116091399157888

namespace A104765

/-- `A104763(n+1)+2*A141169(n)` -/
def P13715116091399157888.Spec : Prop :=
  ∀ n, P13715116091399157888.a n = A104765 (n + 1)

end A104765

/-! ## A104765.P1535343162849784412

`A284115(n+1)/A104764(n+1)`
-/

namespace A104765.P1535343162849784412
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A284115 (n + 1) : ℚ) / (A104764 (n + 1) : ℚ)

end

end A104765.P1535343162849784412

namespace A104765

/-- `A284115(n+1)/A104764(n+1)` -/
def P1535343162849784412.Spec : Prop :=
  ∀ n, P1535343162849784412.a n = (A104765 (n + 1) : ℚ)

end A104765

/-! ## A104765.P2476331694170012157

`A000045(col(n)+2)+A000045(col(n))`
-/

namespace A104765.P2476331694170012157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.triCol n + 2) + A000045 (SequenceMachineLib.triCol n)

end

end A104765.P2476331694170012157

namespace A104765

/-- `A000045(col(n)+2)+A000045(col(n))` -/
def P2476331694170012157.Spec : Prop :=
  ∀ n, P2476331694170012157.a n = A104765 (n + 1)

end A104765

/-! ## A104765.P16961715884111667808

`A104764(A038722(n+1))`
-/

namespace A104765.P16961715884111667808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104764 (A038722 (n + 1)).toNat

end

end A104765.P16961715884111667808

namespace A104765

/-- `A104764(A038722(n+1))` -/
def P16961715884111667808.Spec : Prop :=
  ∀ n, P16961715884111667808.a n = A104765 (n + 1)

end A104765

/-! ## A104765.P18364062088388294535

`A027960(A063656(n))`
-/

namespace A104765.P18364062088388294535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027960 (A063656 n).toNat

end

end A104765.P18364062088388294535

namespace A104765

/-- `A027960(A063656(n))` -/
def P18364062088388294535.Spec : Prop :=
  ∀ n, P18364062088388294535.a n = A104765 (n + 1)

end A104765

/-! ## A104765.P13725897990773017242

`A090244(A158894(n+1))`
-/

namespace A104765.P13725897990773017242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090244 (A158894 (n + 1)).toNat

end

end A104765.P13725897990773017242

namespace A104765

/-- `A090244(A158894(n+1))` -/
def P13725897990773017242.Spec : Prop :=
  ∀ n, P13725897990773017242.a n = A104765 (n + 1)

end A104765

/-! ## A104765.P800894664601703418

`A351348(A059268(n))`
-/

namespace A104765.P800894664601703418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351348 (A059268 n).toNat

end

end A104765.P800894664601703418

namespace A104765

/-- `A351348(A059268(n))` -/
def P800894664601703418.Spec : Prop :=
  ∀ n, P800894664601703418.a n = A104765 (n + 1)

end A104765

/-!
# A104766: Triangle T(n,k) = A001629(n-k+2) read by rows, 1<=k<=n.

The programs for A104766, the canonical program `A104766.P279134133613112961` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104766 has offset 1).

The definition of A104766 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A104766.P279134133613112961

`A001629(row(n)-col(n)+2)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A104766

/-- `A001629(row(n)-col(n)+2)` -/
def P279134133613112961.Spec : Prop :=
  ∀ n, P279134133613112961.a n = A104766 (n + 1)

theorem P279134133613112961.correct : P279134133613112961.Spec := by
  intro n
  simp only [A104766, Nat.add_sub_cancel]

end A104766

/-! ## A104766.P7617526424339368560

`A001629(row(n)+1-(col(n)+1)+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A104766.P7617526424339368560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001629 ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ) + 2).toNat

end

end A104766.P7617526424339368560

namespace A104766

/-- `A001629(row(n)+1-(col(n)+1)+2)` -/
def P7617526424339368560.Spec : Prop :=
  ∀ n, P7617526424339368560.a n = A104766 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P7617526424339368560.correct : P7617526424339368560.Spec := by
  intro n
  simp only [A104766, Nat.add_sub_cancel, A104766.P7617526424339368560.a, A104766.P279134133613112961.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A104766

/-! ## A104766.P1610406961034279947

`A092565((C(comp[∑[n]]-n, 2)-n)²+1)`
-/

namespace A104766.P1610406961034279947
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092565 (((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ)) ^ 2 + 1).toNat

end

end A104766.P1610406961034279947

namespace A104766

/-- `A092565((C(comp[∑[n]]-n, 2)-n)²+1)` -/
def P1610406961034279947.Spec : Prop :=
  ∀ n, P1610406961034279947.a n = A104766 (n + 1)

end A104766

/-! ## A104766.P11444189853235149829

`A179180(A104582(n+1))`
-/

namespace A104766.P11444189853235149829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179180 (A104582 (n + 1)).toNat

end

end A104766.P11444189853235149829

namespace A104766

/-- `A179180(A104582(n+1))` -/
def P11444189853235149829.Spec : Prop :=
  ∀ n, P11444189853235149829.a n = A104766 (n + 1)

end A104766

/-! ## A104766.P662865102890636416

`A357873(A146023(n))`
-/

namespace A104766.P662865102890636416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357873 (A146023 n).toNat

end

end A104766.P662865102890636416

namespace A104766

/-- `A357873(A146023(n))` -/
def P662865102890636416.Spec : Prop :=
  ∀ n, P662865102890636416.a n = A104766 (n + 1)

end A104766

/-!
# A104767: a(n)=n for n <= 3, a(n) = 2a(n-1) - 2a(n-2) + 2a(n-3) for n >= 4.

The programs for A104767, the canonical program `A104767.P3105381102247423062` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104767 has offset 0).

The definition of A104767 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)-2*a(n-2)+2*a(n-3)` (program `A104767.P3105381102247423062`, by `A104767.P3105381102247423062.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104767.P11435267961767499650

`ogf((x+x^3)/(1-2x+2x^2-2x^3))`
-/

namespace A104767.P11435267961767499650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 1] [1, -2, 2, -2] n

end

end A104767.P11435267961767499650

namespace A104767

/-- `ogf((x+x^3)/(1-2x+2x^2-2x^3))` -/
def P11435267961767499650.Spec : Prop :=
  ∀ n, P11435267961767499650.a n = A104767 n

/-- Found by the tactic `generating_function`. -/
theorem P11435267961767499650.correct : P11435267961767499650.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104767, Nat.add_sub_cancel, A104767.P11435267961767499650.a, A104767.P3105381102247423062.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A104767

/-! ## A104767.P6219675919945861300

`2*a(n-4)+a(n-1)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=4`
-/

namespace A104767.P6219675919945861300
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 3, 4] fun n a =>
  2 * a (n - 4) + a (n - 1)

end

end A104767.P6219675919945861300

namespace A104767

/-- `2*a(n-4)+a(n-1)` -/
def P6219675919945861300.Spec : Prop :=
  ∀ n, (P6219675919945861300.a n : ℤ) = A104767 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6219675919945861300.correct : P6219675919945861300.Spec := by
  sequence_tactic Tactics.keepers_merged [A104767] [A104767.P6219675919945861300.a, A104767.P3105381102247423062.a] []

end A104767

/-! ## A104767.P3105381102247423062

`2*a(n-1)-2*a(n-2)+2*a(n-3)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104767

/-- `2*a(n-1)-2*a(n-2)+2*a(n-3)` -/
def P3105381102247423062.Spec : Prop :=
  ∀ n, P3105381102247423062.a n = A104767 n

theorem P3105381102247423062.correct : P3105381102247423062.Spec := by
  intro n
  simp only [A104767]

end A104767

/-! ## A104767.P7443246463926073146

`a(n-4)+a(n-1)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=4`
-/

namespace A104767.P7443246463926073146
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 3, 4] fun n a =>
  a (n - 4) + (a (n - 1) + a (n - 4))

end

end A104767.P7443246463926073146

namespace A104767

/-- `a(n-4)+a(n-1)+a(n-4)` -/
def P7443246463926073146.Spec : Prop :=
  ∀ n, (P7443246463926073146.a n : ℤ) = A104767 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7443246463926073146.correct : P7443246463926073146.Spec := by
  sequence_tactic Tactics.keepers_merged [A104767] [A104767.P7443246463926073146.a, A104767.P3105381102247423062.a] []

end A104767

/-! ## A104767.P2985037023226370313

`2*(a(n-1)-(a(n-2)-a(n-3)))` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3`
-/

namespace A104767.P2985037023226370313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2, 3] fun n a =>
  2 * (a (n - 1) - (a (n - 2) - a (n - 3)))

end

end A104767.P2985037023226370313

namespace A104767

/-- `2*(a(n-1)-(a(n-2)-a(n-3)))` -/
def P2985037023226370313.Spec : Prop :=
  ∀ n, P2985037023226370313.a n = A104767 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2985037023226370313.correct : P2985037023226370313.Spec := by
  intro n
  simp only [A104767, Nat.add_sub_cancel, A104767.P2985037023226370313.a, A104767.P3105381102247423062.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A104767

/-! ## A104767.P12204687584468015582

`floor(A077943(n+3)/4)`
-/

namespace A104767.P12204687584468015582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077943 (n + 3) : ℚ) / 4⌋

end

end A104767.P12204687584468015582

namespace A104767

/-- `floor(A077943(n+3)/4)` -/
def P12204687584468015582.Spec : Prop :=
  ∀ n, P12204687584468015582.a n = A104767 n

end A104767

/-! ## A104767.P3052476145443438026

`floor(A078003(n+7)/8)`
-/

namespace A104767.P3052476145443438026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A078003 (n + 7) : ℚ) / 8⌋

end

end A104767.P3052476145443438026

namespace A104767

/-- `floor(A078003(n+7)/8)` -/
def P3052476145443438026.Spec : Prop :=
  ∀ n, P3052476145443438026.a n = A104767 n

end A104767

/-! ## A104767.P14559255076168794469

`floor(A122788(n+8)/8)`
-/

namespace A104767.P14559255076168794469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A122788 (n + 8) : ℚ) / 8⌋

end

end A104767.P14559255076168794469

namespace A104767

/-- `floor(A122788(n+8)/8)` -/
def P14559255076168794469.Spec : Prop :=
  ∀ n, P14559255076168794469.a n = A104767 n

end A104767

/-! ## A104767.P16359068343719877029

`ceil(A122788(n+8)/8-A000007(n))`
-/

namespace A104767.P16359068343719877029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A122788 (n + 8) : ℚ) / 8 - (A000007 n : ℚ)⌉

end

end A104767.P16359068343719877029

namespace A104767

/-- `ceil(A122788(n+8)/8-A000007(n))` -/
def P16359068343719877029.Spec : Prop :=
  ∀ n, P16359068343719877029.a n = A104767 n

end A104767

/-! ## A104767.P15752284548054570975

`A393945(n)-A011782(n)`
-/

namespace A104767.P15752284548054570975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393945 n - A011782 n

end

end A104767.P15752284548054570975

namespace A104767

/-- `A393945(n)-A011782(n)` -/
def P15752284548054570975.Spec : Prop :=
  ∀ n, P15752284548054570975.a n = A104767 n

end A104767

/-!
# A104768: Number of matrices G with entries in Z satisfying G^2=G+1 and having the form 2G=[1+p q-2n | q+2n 1-p].

The programs for A104768, the canonical program `A104768.P16790131426723885557` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104768 has offset 0).

The definition of A104768 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A104768.P1557932978475685609

`A005883(fp[sqrt(n)])`
-/

namespace A104768.P1557932978475685609
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005883 (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0)

end

end A104768.P1557932978475685609

namespace A104768

/-- `A005883(fp[sqrt(n)])` -/
def P1557932978475685609.Spec : Prop :=
  ∀ n, P1557932978475685609.a n = A104768 n

end A104768

/-! ## A104768.P11473408729156423278

`2*A004020(n²+1)`
-/

namespace A104768.P11473408729156423278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004020 (n ^ 2 + 1)

end

end A104768.P11473408729156423278

namespace A104768

/-- `2*A004020(n²+1)` -/
def P11473408729156423278.Spec : Prop :=
  ∀ n, P11473408729156423278.a n = A104768 n

/-- Found by the tactic `unfold_references`. -/
theorem P11473408729156423278.correct : P11473408729156423278.Spec := by
  intro n
  simp only [A104768, Nat.add_sub_cancel, A104768.P11473408729156423278.a, A104768.P16790131426723885557.a, A004020, A004020.P12808183263529079992.a, A008441, A008441.P257068461411472066.a, A002654, A002654.P11574922253888480122.a, A001826, A001826.P1518250824516108745.a, A001842, A001842.P7159875081872045936.f1, A001842.P7159875081872045936.a, A001227, A001227.P17291574635237243988.f1, A001227.P17291574635237243988.a, A121262, A121262.P5808261376347758400.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A104768

/-! ## A104768.P16790131426723885557

`4*A008441(n²+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A104768

/-- `4*A008441(n²+1)` -/
def P16790131426723885557.Spec : Prop :=
  ∀ n, P16790131426723885557.a n = A104768 n

theorem P16790131426723885557.correct : P16790131426723885557.Spec := by
  intro n
  simp only [A104768]

end A104768

/-! ## A104768.P8975222266994364045

`abs(4*A134343(n²+1))`
-/

namespace A104768.P8975222266994364045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |4 * A134343 (n ^ 2 + 1)|

end

end A104768.P8975222266994364045

namespace A104768

/-- `abs(4*A134343(n²+1))` -/
def P8975222266994364045.Spec : Prop :=
  ∀ n, P8975222266994364045.a n = A104768 n

end A104768

/-! ## A104768.P18389691852047117248

`A004976(A008441(n²+1))`
-/

namespace A104768.P18389691852047117248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004976 (A008441 (n ^ 2 + 1)).toNat

end

end A104768.P18389691852047117248

namespace A104768

/-- `A004976(A008441(n²+1))` -/
def P18389691852047117248.Spec : Prop :=
  ∀ n, P18389691852047117248.a n = A104768 n

end A104768

/-! ## A104768.P869266616914090192

`4*abs(A134343(A002522(n)))`
-/

namespace A104768.P869266616914090192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * |A134343 (A002522 n).toNat|

end

end A104768.P869266616914090192

namespace A104768

/-- `4*abs(A134343(A002522(n)))` -/
def P869266616914090192.Spec : Prop :=
  ∀ n, P869266616914090192.a n = A104768 n

end A104768

/-! ## A104768.P14815734532242118086

`A027709(A134343(n²+1)²)`
-/

namespace A104768.P14815734532242118086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027709 (A134343 (n ^ 2 + 1) ^ 2).toNat

end

end A104768.P14815734532242118086

namespace A104768

/-- `A027709(A134343(n²+1)²)` -/
def P14815734532242118086.Spec : Prop :=
  ∀ n, P14815734532242118086.a n = A104768 n

end A104768

/-! ## A104768.P1098493065241408577

`A001951(lcm(3, A008441(n²+1)))`
-/

namespace A104768.P1098493065241408577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 (Int.lcm 3 (A008441 (n ^ 2 + 1)))

end

end A104768.P1098493065241408577

namespace A104768

/-- `A001951(lcm(3, A008441(n²+1)))` -/
def P1098493065241408577.Spec : Prop :=
  ∀ n, P1098493065241408577.a n = A104768 n

end A104768

/-! ## A104768.P16055128733280016074

`A004018(A087475(2*n)+1)`
-/

namespace A104768.P16055128733280016074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004018 (A087475 (2 * n) + 1).toNat

end

end A104768.P16055128733280016074

namespace A104768

/-- `A004018(A087475(2*n)+1)` -/
def P16055128733280016074.Spec : Prop :=
  ∀ n, P16055128733280016074.a n = A104768 n

end A104768

/-!
# A104769: Expansion of g.f. -x/(1+x-x^3).

The programs for A104769, the canonical program `A104769.P13020420248925921246` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104769 has offset 0).

The definition of A104769 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(-x/(1+x-x^3))` (program `A104769.P13020420248925921246`, by `A104769.P13020420248925921246.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104769.P13020420248925921246

`ogf(-x/(1+x-x^3))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104769

/-- `ogf(-x/(1+x-x^3))` -/
def P13020420248925921246.Spec : Prop :=
  ∀ n, P13020420248925921246.a n = A104769 n

theorem P13020420248925921246.correct : P13020420248925921246.Spec := by
  intro n
  simp only [A104769]

end A104769

/-! ## A104769.P1152706327967591794

`(-1)^n*A050935(n+2)`
-/

namespace A104769.P1152706327967591794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A050935 (n + 2)

end

end A104769.P1152706327967591794

namespace A104769

/-- `(-1)^n*A050935(n+2)` -/
def P1152706327967591794.Spec : Prop :=
  ∀ n, P1152706327967591794.a n = A104769 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1152706327967591794.correct : P1152706327967591794.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104769] [A104769.P1152706327967591794.a, A104769.P13020420248925921246.a] [A050935, A050935.P3233222883992199911.a]

end A104769

/-! ## A104769.P12488709937100099527

`A104771(n)-A104770(n)`
-/

namespace A104769.P12488709937100099527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104771 n - A104770 n

end

end A104769.P12488709937100099527

namespace A104769

/-- `A104771(n)-A104770(n)` -/
def P12488709937100099527.Spec : Prop :=
  ∀ n, P12488709937100099527.a n = A104769 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12488709937100099527.correct : P12488709937100099527.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104769, Nat.add_sub_cancel, A104769.P12488709937100099527.a, A104769.P13020420248925921246.a, A104770, A104770.P17769809335594638599.a, A104771, A104771.P7213436736650707971.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104769

/-! ## A104769.P17516907490701683373

`a(n-3)-a(n-1)` with `a(0)=0, a(1)=-1, a(2)=1`
-/

namespace A104769.P17516907490701683373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, -1, 1] fun n a =>
  a (n - 3) - a (n - 1)

end

end A104769.P17516907490701683373

namespace A104769

/-- `a(n-3)-a(n-1)` -/
def P17516907490701683373.Spec : Prop :=
  ∀ n, P17516907490701683373.a n = A104769 n

/-- Found by the tactic `generating_function`. -/
theorem P17516907490701683373.correct : P17516907490701683373.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104769, Nat.add_sub_cancel, A104769.P17516907490701683373.a, A104769.P13020420248925921246.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A104769

/-! ## A104769.P5159473599541979160

`-A176971(n+2)`
-/

namespace A104769.P5159473599541979160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A176971 (n + 2)

end

end A104769.P5159473599541979160

namespace A104769

/-- `-A176971(n+2)` -/
def P5159473599541979160.Spec : Prop :=
  ∀ n, P5159473599541979160.a n = A104769 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5159473599541979160.correct : P5159473599541979160.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104769, Nat.add_sub_cancel, A104769.P5159473599541979160.a, A104769.P13020420248925921246.a, A176971, A176971.P7047627818100232272.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104769

/-! ## A104769.P7654452546199319909

`A050935(n+2)*A062157(n+1)`
-/

namespace A104769.P7654452546199319909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050935 (n + 2) * A062157 (n + 1)

end

end A104769.P7654452546199319909

namespace A104769

/-- `A050935(n+2)*A062157(n+1)` -/
def P7654452546199319909.Spec : Prop :=
  ∀ n, P7654452546199319909.a n = A104769 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7654452546199319909.correct : P7654452546199319909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104769] [A104769.P7654452546199319909.a, A104769.P13020420248925921246.a] [A050935, A050935.P3233222883992199911.a, A062157, A062157.P13834877263571195293.a]

end A104769

/-! ## A104769.P1234687888272409096

`A050935(n+2)*A156872(2*n)`
-/

namespace A104769.P1234687888272409096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050935 (n + 2) * A156872 (2 * n)

end

end A104769.P1234687888272409096

namespace A104769

/-- `A050935(n+2)*A156872(2*n)` -/
def P1234687888272409096.Spec : Prop :=
  ∀ n, P1234687888272409096.a n = A104769 n

end A104769

/-! ## A104769.P1562412953283017075

`A176971(n+3)-A176971(n)`
-/

namespace A104769.P1562412953283017075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176971 (n + 3) - A176971 n

end

end A104769.P1562412953283017075

namespace A104769

/-- `A176971(n+3)-A176971(n)` -/
def P1562412953283017075.Spec : Prop :=
  ∀ n, P1562412953283017075.a n = A104769 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1562412953283017075.correct : P1562412953283017075.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104769, Nat.add_sub_cancel, A104769.P1562412953283017075.a, A104769.P13020420248925921246.a, A176971, A176971.P7047627818100232272.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104769

/-! ## A104769.P6962902564289357900

`A077905(n)-(a(n-1)+1)` with `a(0)=0`
-/

namespace A104769.P6962902564289357900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A077905 n - (a (n - 1) + 1)

end

end A104769.P6962902564289357900

namespace A104769

/-- `A077905(n)-(a(n-1)+1)` -/
def P6962902564289357900.Spec : Prop :=
  ∀ n, P6962902564289357900.a n = A104769 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6962902564289357900.correct : P6962902564289357900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104769] [A104769.P6962902564289357900.a, A104769.P13020420248925921246.a] [A077905, A077905.P8208939492686418724.a]

end A104769

/-! ## A104769.P2103503384421658619

`A077905(n)-A077905(n+2)`
-/

namespace A104769.P2103503384421658619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077905 n - A077905 (n + 2)

end

end A104769.P2103503384421658619

namespace A104769

/-- `A077905(n)-A077905(n+2)` -/
def P2103503384421658619.Spec : Prop :=
  ∀ n, P2103503384421658619.a n = A104769 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2103503384421658619.correct : P2103503384421658619.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104769, Nat.add_sub_cancel, A104769.P2103503384421658619.a, A104769.P13020420248925921246.a, A077905, A077905.P8208939492686418724.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, -1] [1, 1, 0, -1] [1, 0, -1, -1, 1] [1, 1, -1, -3, 0, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, 0, -1, -1, 1] [1, 1, 0, -1] [1, 1, -1, -3, 0, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, 0, -1, -1, 1] [1, 1, 0, -1] [1, 1, -1, -3, 0, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104769

/-! ## A104769.P14234715560032836024

`A077905(n+3)-1`
-/

namespace A104769.P14234715560032836024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077905 (n + 3) - 1

end

end A104769.P14234715560032836024

namespace A104769

/-- `A077905(n+3)-1` -/
def P14234715560032836024.Spec : Prop :=
  ∀ n, P14234715560032836024.a n = A104769 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14234715560032836024.correct : P14234715560032836024.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104769, Nat.add_sub_cancel, A104769.P14234715560032836024.a, A104769.P13020420248925921246.a, A077905, A077905.P8208939492686418724.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, -1] [1, 1, 0, -1] [1, 0, -1, -1, 1] [1, 1, -1, -3, 0, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, 0, -1, -1, 1] [1, 1, 0, -1] [1, 1, -1, -3, 0, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104769

/-! ## A104769.P11292576087284379279

`A062157(n)*A078013(n+2)`
-/

namespace A104769.P11292576087284379279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 n * A078013 (n + 2)

end

end A104769.P11292576087284379279

namespace A104769

/-- `A062157(n)*A078013(n+2)` -/
def P11292576087284379279.Spec : Prop :=
  ∀ n, P11292576087284379279.a n = A104769 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11292576087284379279.correct : P11292576087284379279.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104769] [A104769.P11292576087284379279.a, A104769.P13020420248925921246.a] [A062157, A062157.P13834877263571195293.a, A078013, A078013.P13412860991180577886.a]

end A104769

/-! ## A104769.P1136469687424465608

`A247917(n)-A176971(n)`
-/

namespace A104769.P1136469687424465608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247917 n - A176971 n

end

end A104769.P1136469687424465608

namespace A104769

/-- `A247917(n)-A176971(n)` -/
def P1136469687424465608.Spec : Prop :=
  ∀ n, P1136469687424465608.a n = A104769 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1136469687424465608.correct : P1136469687424465608.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104769, Nat.add_sub_cancel, A104769.P1136469687424465608.a, A104769.P13020420248925921246.a, A176971, A176971.P7047627818100232272.a, A247917, A247917.P12149414272013412902.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104769

/-! ## A104769.P12427224150039783517

`A247917(n)+∑[A247917(n+1)]`
-/

namespace A104769.P12427224150039783517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247917 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247917 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104769.P12427224150039783517

namespace A104769

/-- `A247917(n)+∑[A247917(n+1)]` -/
def P12427224150039783517.Spec : Prop :=
  ∀ n, P12427224150039783517.a n = A104769 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12427224150039783517.correct : P12427224150039783517.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104769] [A104769.P12427224150039783517.f1, A104769.P12427224150039783517.a, A104769.P13020420248925921246.a] [A247917, A247917.P12149414272013412902.a]

end A104769

/-! ## A104769.P14026990629048206930

`∑[A247917(n+3)]`
-/

namespace A104769.P14026990629048206930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247917 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104769.P14026990629048206930

namespace A104769

/-- `∑[A247917(n+3)]` -/
def P14026990629048206930.Spec : Prop :=
  ∀ n, P14026990629048206930.a n = A104769 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14026990629048206930.correct : P14026990629048206930.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104769, Nat.add_sub_cancel, A104769.P14026990629048206930.f1, A104769.P14026990629048206930.a, A104769.P13020420248925921246.a, A247917, A247917.P12149414272013412902.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1] [1, 1, 0, -1] [1, -1] [1, 0, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104769

/-! ## A104769.P13027664836921390022

`A247917(n+1)-A104770(n+1)`
-/

namespace A104769.P13027664836921390022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247917 (n + 1) - A104770 (n + 1)

end

end A104769.P13027664836921390022

namespace A104769

/-- `A247917(n+1)-A104770(n+1)` -/
def P13027664836921390022.Spec : Prop :=
  ∀ n, P13027664836921390022.a n = A104769 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13027664836921390022.correct : P13027664836921390022.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104769, Nat.add_sub_cancel, A104769.P13027664836921390022.a, A104769.P13020420248925921246.a, A104770, A104770.P17769809335594638599.a, A247917, A247917.P12149414272013412902.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104769

/-! ## A104769.P17583073501482301158

`∑[A104771(n)-A247917(n)]`
-/

namespace A104769.P17583073501482301158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104771 n - A247917 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104769.P17583073501482301158

namespace A104769

/-- `∑[A104771(n)-A247917(n)]` -/
def P17583073501482301158.Spec : Prop :=
  ∀ n, P17583073501482301158.a n = A104769 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17583073501482301158.correct : P17583073501482301158.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104769, Nat.add_sub_cancel, A104769.P17583073501482301158.f1, A104769.P17583073501482301158.a, A104769.P13020420248925921246.a, A104771, A104771.P7213436736650707971.a, A247917, A247917.P12149414272013412902.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1] [1, 1, 0, -1] [1, -1] [1, 0, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104769

/-! ## A104769.P3506922798343738799

`A247917(n+1)-(A247917(n)+A104771(n+1))`
-/

namespace A104769.P3506922798343738799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247917 (n + 1) - (A247917 n + A104771 (n + 1))

end

end A104769.P3506922798343738799

namespace A104769

/-- `A247917(n+1)-(A247917(n)+A104771(n+1))` -/
def P3506922798343738799.Spec : Prop :=
  ∀ n, P3506922798343738799.a n = A104769 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3506922798343738799.correct : P3506922798343738799.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104769, Nat.add_sub_cancel, A104769.P3506922798343738799.a, A104769.P13020420248925921246.a, A104771, A104771.P7213436736650707971.a, A247917, A247917.P12149414272013412902.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104769

/-! ## A104769.P12845020691838714534

`A000931(n+1)*A001608(n)-A005251(n)`
-/

namespace A104769.P12845020691838714534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (n + 1) * A001608 n - A005251 n

end

end A104769.P12845020691838714534

namespace A104769

/-- `A000931(n+1)*A001608(n)-A005251(n)` -/
def P12845020691838714534.Spec : Prop :=
  ∀ n, P12845020691838714534.a n = A104769 n

end A104769

/-!
# A104770: Expansion of g.f. (1+x^2)/(1+x-x^3).

The programs for A104770, the canonical program `A104770.P17769809335594638599` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104770 has offset 0).

The definition of A104770 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^2)/(1+x-x^3))` (program `A104770.P17769809335594638599`, by `A104770.P17769809335594638599.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104770.P17769809335594638599

`ogf((1+x^2)/(1+x-x^3))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104770

/-- `ogf((1+x^2)/(1+x-x^3))` -/
def P17769809335594638599.Spec : Prop :=
  ∀ n, P17769809335594638599.a n = A104770 n

theorem P17769809335594638599.correct : P17769809335594638599.Spec := by
  intro n
  simp only [A104770]

end A104770

/-! ## A104770.P2899914640807217230

`A104771(n)-A104769(n)`
-/

namespace A104770.P2899914640807217230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104771 n - A104769 n

end

end A104770.P2899914640807217230

namespace A104770

/-- `A104771(n)-A104769(n)` -/
def P2899914640807217230.Spec : Prop :=
  ∀ n, P2899914640807217230.a n = A104770 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2899914640807217230.correct : P2899914640807217230.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104770, Nat.add_sub_cancel, A104770.P2899914640807217230.a, A104770.P17769809335594638599.a, A104769, A104769.P13020420248925921246.a, A104771, A104771.P7213436736650707971.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104770

/-! ## A104770.P13925006695557994019

`a(n-3)-a(n-1)` with `a(0)=1, a(1)=-1, a(2)=2`
-/

namespace A104770.P13925006695557994019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 2] fun n a =>
  a (n - 3) - a (n - 1)

end

end A104770.P13925006695557994019

namespace A104770

/-- `a(n-3)-a(n-1)` -/
def P13925006695557994019.Spec : Prop :=
  ∀ n, P13925006695557994019.a n = A104770 n

/-- Found by the tactic `generating_function`. -/
theorem P13925006695557994019.correct : P13925006695557994019.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104770, Nat.add_sub_cancel, A104770.P13925006695557994019.a, A104770.P17769809335594638599.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A104770

/-! ## A104770.P15748732348369547909

`A247917(n)+A176971(n+1)`
-/

namespace A104770.P15748732348369547909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247917 n + A176971 (n + 1)

end

end A104770.P15748732348369547909

namespace A104770

/-- `A247917(n)+A176971(n+1)` -/
def P15748732348369547909.Spec : Prop :=
  ∀ n, P15748732348369547909.a n = A104770 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15748732348369547909.correct : P15748732348369547909.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104770, Nat.add_sub_cancel, A104770.P15748732348369547909.a, A104770.P17769809335594638599.a, A176971, A176971.P7047627818100232272.a, A247917, A247917.P12149414272013412902.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104770

/-! ## A104770.P16558131988365153044

`A176971(n+6)+A176971(n)`
-/

namespace A104770.P16558131988365153044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176971 (n + 6) + A176971 n

end

end A104770.P16558131988365153044

namespace A104770

/-- `A176971(n+6)+A176971(n)` -/
def P16558131988365153044.Spec : Prop :=
  ∀ n, P16558131988365153044.a n = A104770 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16558131988365153044.correct : P16558131988365153044.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104770, Nat.add_sub_cancel, A104770.P16558131988365153044.a, A104770.P17769809335594638599.a, A176971, A176971.P7047627818100232272.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104770

/-! ## A104770.P13926937470999553309

`A077905(n+8)-A077905(n)`
-/

namespace A104770.P13926937470999553309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077905 (n + 8) - A077905 n

end

end A104770.P13926937470999553309

namespace A104770

/-- `A077905(n+8)-A077905(n)` -/
def P13926937470999553309.Spec : Prop :=
  ∀ n, P13926937470999553309.a n = A104770 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13926937470999553309.correct : P13926937470999553309.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104770, Nat.add_sub_cancel, A104770.P13926937470999553309.a, A104770.P17769809335594638599.a, A077905, A077905.P8208939492686418724.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 1] [1, 1, 0, -1] [1, 0, -1, -1, 1] [1, 1, -1, -3, 0, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [1] [1, 0, -1, -1, 1] [1, 1, 0, -1] [1, 1, -1, -3, 0, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, 0, -1, -1, 1] [1, 1, 0, -1] [1, 1, -1, -3, 0, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104770

/-! ## A104770.P14973320262350211731

`A247917(n+1)+2*A247917(n)`
-/

namespace A104770.P14973320262350211731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247917 (n + 1) + 2 * A247917 n

end

end A104770.P14973320262350211731

namespace A104770

/-- `A247917(n+1)+2*A247917(n)` -/
def P14973320262350211731.Spec : Prop :=
  ∀ n, P14973320262350211731.a n = A104770 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14973320262350211731.correct : P14973320262350211731.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104770, Nat.add_sub_cancel, A104770.P14973320262350211731.a, A104770.P17769809335594638599.a, A247917, A247917.P12149414272013412902.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104770

/-! ## A104770.P14416343575229374685

`A247917(n+1)+A247917(n)-A104769(n+1)`
-/

namespace A104770.P14416343575229374685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247917 (n + 1) + (A247917 n - A104769 (n + 1))

end

end A104770.P14416343575229374685

namespace A104770

/-- `A247917(n+1)+A247917(n)-A104769(n+1)` -/
def P14416343575229374685.Spec : Prop :=
  ∀ n, P14416343575229374685.a n = A104770 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14416343575229374685.correct : P14416343575229374685.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104770, Nat.add_sub_cancel, A104770.P14416343575229374685.a, A104770.P17769809335594638599.a, A104769, A104769.P13020420248925921246.a, A247917, A247917.P12149414272013412902.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104770

/-! ## A104770.P8537213214131797911

`A176971(n+2)+A104771(n)`
-/

namespace A104770.P8537213214131797911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176971 (n + 2) + A104771 n

end

end A104770.P8537213214131797911

namespace A104770

/-- `A176971(n+2)+A104771(n)` -/
def P8537213214131797911.Spec : Prop :=
  ∀ n, P8537213214131797911.a n = A104770 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8537213214131797911.correct : P8537213214131797911.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104770, Nat.add_sub_cancel, A104770.P8537213214131797911.a, A104770.P17769809335594638599.a, A104771, A104771.P7213436736650707971.a, A176971, A176971.P7047627818100232272.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104770

/-! ## A104770.P8683986202811457007

`A104771(n)+∑[A247917(n)-A104771(n)]`
-/

namespace A104770.P8683986202811457007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247917 n - A104771 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104771 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A104770.P8683986202811457007

namespace A104770

/-- `A104771(n)+∑[A247917(n)-A104771(n)]` -/
def P8683986202811457007.Spec : Prop :=
  ∀ n, P8683986202811457007.a n = A104770 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8683986202811457007.correct : P8683986202811457007.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104770] [A104770.P8683986202811457007.f1, A104770.P8683986202811457007.a, A104770.P17769809335594638599.a] [A104771, A104771.P7213436736650707971.a, A247917, A247917.P12149414272013412902.a]

end A104770

/-! ## A104770.P13242515046453767518

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A049853(#)]`
-/

namespace A104770.P13242515046453767518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 1) k : ℚ) * (A049853 k : ℚ)

end

end A104770.P13242515046453767518

namespace A104770

/-- `∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A049853(#)]` -/
def P13242515046453767518.Spec : Prop :=
  ∀ n, P13242515046453767518.a n = (A104770 n : ℚ)

end A104770

/-!
# A104771: Expansion of g.f. (1-x+x^2)/(1+x-x^3).

The programs for A104771, the canonical program `A104771.P7213436736650707971` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104771 has offset 0).

The definition of A104771 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x+x^2)/(1+x-x^3))` (program `A104771.P7213436736650707971`, by `A104771.P7213436736650707971.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104771.P7213436736650707971

`ogf((1-x+x^2)/(1+x-x^3))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104771

/-- `ogf((1-x+x^2)/(1+x-x^3))` -/
def P7213436736650707971.Spec : Prop :=
  ∀ n, P7213436736650707971.a n = A104771 n

theorem P7213436736650707971.correct : P7213436736650707971.Spec := by
  intro n
  simp only [A104771]

end A104771

/-! ## A104771.P3549521955747714606

`A104769(n)+A104770(n)`
-/

namespace A104771.P3549521955747714606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104769 n + A104770 n

end

end A104771.P3549521955747714606

namespace A104771

/-- `A104769(n)+A104770(n)` -/
def P3549521955747714606.Spec : Prop :=
  ∀ n, P3549521955747714606.a n = A104771 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3549521955747714606.correct : P3549521955747714606.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104771, Nat.add_sub_cancel, A104771.P3549521955747714606.a, A104771.P7213436736650707971.a, A104769, A104769.P13020420248925921246.a, A104770, A104770.P17769809335594638599.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104771

/-! ## A104771.P16503031587388100691

`a(n-3)-a(n-1)` with `a(0)=1, a(1)=-2, a(2)=3`
-/

namespace A104771.P16503031587388100691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -2, 3] fun n a =>
  a (n - 3) - a (n - 1)

end

end A104771.P16503031587388100691

namespace A104771

/-- `a(n-3)-a(n-1)` -/
def P16503031587388100691.Spec : Prop :=
  ∀ n, P16503031587388100691.a n = A104771 n

/-- Found by the tactic `generating_function`. -/
theorem P16503031587388100691.correct : P16503031587388100691.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104771, Nat.add_sub_cancel, A104771.P16503031587388100691.a, A104771.P7213436736650707971.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A104771

/-! ## A104771.P5041658657122977571

`A033999(n)*A165192(n)`
-/

namespace A104771.P5041658657122977571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A165192 n

end

end A104771.P5041658657122977571

namespace A104771

/-- `A033999(n)*A165192(n)` -/
def P5041658657122977571.Spec : Prop :=
  ∀ n, P5041658657122977571.a n = A104771 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5041658657122977571.correct : P5041658657122977571.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104771] [A104771.P5041658657122977571.a, A104771.P7213436736650707971.a] [A033999, A033999.P17703899380244199787.a, A165192, A165192.P5693163484177958761.a]

end A104771

/-! ## A104771.P9288271723697740276

`A104770(n)-A176971(n+2)`
-/

namespace A104771.P9288271723697740276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104770 n - A176971 (n + 2)

end

end A104771.P9288271723697740276

namespace A104771

/-- `A104770(n)-A176971(n+2)` -/
def P9288271723697740276.Spec : Prop :=
  ∀ n, P9288271723697740276.a n = A104771 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9288271723697740276.correct : P9288271723697740276.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104771, Nat.add_sub_cancel, A104771.P9288271723697740276.a, A104771.P7213436736650707971.a, A104770, A104770.P17769809335594638599.a, A176971, A176971.P7047627818100232272.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104771

/-! ## A104771.P16325556184057730990

`A247917(n+3)+A247917(n)`
-/

namespace A104771.P16325556184057730990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247917 (n + 3) + A247917 n

end

end A104771.P16325556184057730990

namespace A104771

/-- `A247917(n+3)+A247917(n)` -/
def P16325556184057730990.Spec : Prop :=
  ∀ n, P16325556184057730990.a n = A104771 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16325556184057730990.correct : P16325556184057730990.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104771, Nat.add_sub_cancel, A104771.P16325556184057730990.a, A104771.P7213436736650707971.a, A247917, A247917.P12149414272013412902.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104771

/-! ## A104771.P17236524077825319933

`-(A104769(n+9)+A104769(n))`
-/

namespace A104771.P17236524077825319933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A104769 (n + 9) + A104769 n)

end

end A104771.P17236524077825319933

namespace A104771

/-- `-(A104769(n+9)+A104769(n))` -/
def P17236524077825319933.Spec : Prop :=
  ∀ n, P17236524077825319933.a n = A104771 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17236524077825319933.correct : P17236524077825319933.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104771, Nat.add_sub_cancel, A104771.P17236524077825319933.a, A104771.P7213436736650707971.a, A104769, A104769.P13020420248925921246.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104771

/-! ## A104771.P13671982799574112519

`A104770(n)-(A176971(n)-A247917(n))`
-/

namespace A104771.P13671982799574112519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104770 n - (A176971 n - A247917 n)

end

end A104771.P13671982799574112519

namespace A104771

/-- `A104770(n)-(A176971(n)-A247917(n))` -/
def P13671982799574112519.Spec : Prop :=
  ∀ n, P13671982799574112519.a n = A104771 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13671982799574112519.correct : P13671982799574112519.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104771, Nat.add_sub_cancel, A104771.P13671982799574112519.a, A104771.P7213436736650707971.a, A104770, A104770.P17769809335594638599.a, A176971, A176971.P7047627818100232272.a, A247917, A247917.P12149414272013412902.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104771

/-! ## A104771.P14704266688873180221

`A176971(n+1)+A104769(n)-A104769(n+1)`
-/

namespace A104771.P14704266688873180221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176971 (n + 1) + (A104769 n - A104769 (n + 1))

end

end A104771.P14704266688873180221

namespace A104771

/-- `A176971(n+1)+A104769(n)-A104769(n+1)` -/
def P14704266688873180221.Spec : Prop :=
  ∀ n, P14704266688873180221.a n = A104771 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14704266688873180221.correct : P14704266688873180221.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A104771, Nat.add_sub_cancel, A104771.P14704266688873180221.a, A104771.P7213436736650707971.a, A104769, A104769.P13020420248925921246.a, A176971, A176971.P7047627818100232272.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A104771

/-!
# A104772: If n<=2 then n else (if n is odd then 2*a(n+1) else p*q, where n=p+q, p<=q, primes).

The programs for A104772, there is no canonical definition to state claims against.
-/

/-! ## A104772.P18045262055709637397

`fo[A104774(n+1)-1]+1`
-/

namespace A104772.P18045262055709637397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104774 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A104772.P18045262055709637397

/-! ## A104772.P16183293129985093371

`A104774(A104773(1+n))`
-/

namespace A104772.P16183293129985093371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104774 (A104773 (1 + n)).toNat

end

end A104772.P16183293129985093371

/-!
# A104773: A104772(A104772(n)).

The programs for A104773, there is no canonical definition to state claims against.
-/

/-! ## A104773.P10583273043990467131

`A104772(A104772(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A104773.P10583273043990467131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104772 (A104772 (n + 1)).toNat

end

end A104773.P10583273043990467131

/-!
# A104776: Numbers n such that n+2*prime(n) is a perfect square.

The programs for A104776, there is no canonical definition to state claims against.
-/

/-! ## A104776.P7934492871866060128

`A104788(n+1)²%A104783(n+1)`
-/

namespace A104776.P7934492871866060128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A104788 (n + 1) ^ 2) (A104783 (n + 1))

end

end A104776.P7934492871866060128

/-! ## A104776.P5703025166685343892

`A000720(A104783(n+1))`
-/

namespace A104776.P5703025166685343892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A104783 (n + 1)).toNat

end

end A104776.P5703025166685343892

/-! ## A104776.P15681888068701224559

`A061395(or(1, A104783(n+1)))`
-/

namespace A104776.P15681888068701224559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (Int.lor 1 (A104783 (n + 1))).toNat

end

end A104776.P15681888068701224559

/-! ## A104776.P15737644487846198650

`∑{d}[A104783(n+1), A061395(#)]`
-/

namespace A104776.P15737644487846198650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104783 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A061395 d

end

end A104776.P15737644487846198650

/-! ## A104776.P5965619763399990527

`lt[A007913(2*A000040(n+1)+n+1), 2]+1`
-/

namespace A104776.P5965619763399990527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (2 * A000040 (n + 1) + (n + 1 : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A104776.P5965619763399990527

/-!
# A104777: Integer squares congruent to 1 mod 6.

The programs for A104777, the canonical program `A104777.P15788971021228334833` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104777 has offset 1).

The definition of A104777 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A104777.P14383333237455412847

`ogf((1+24x+22x^2+24x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A104777.P14383333237455412847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 24, 22, 24, 1] [1, -1, -2, 2, 1, -1] n

end

end A104777.P14383333237455412847

namespace A104777

/-- `ogf((1+24x+22x^2+24x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P14383333237455412847.Spec : Prop :=
  ∀ n, P14383333237455412847.a n = A104777 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14383333237455412847.correct : P14383333237455412847.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104777] [A104777.P14383333237455412847.a, A104777.P15788971021228334833.a] [A007310, A007310.P9946423629536973135.a]

end A104777

/-! ## A104777.P12075444991103897419

`(3*(n+1)-1-(n+1)%2)²`
-/

namespace A104777.P12075444991103897419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((3 * (n + 1) : ℤ) - 1 - (((n + 1) % 2 : ℕ) : ℤ)) ^ 2

end

end A104777.P12075444991103897419

namespace A104777

/-- `(3*(n+1)-1-(n+1)%2)²` -/
def P12075444991103897419.Spec : Prop :=
  ∀ n, P12075444991103897419.a n = A104777 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12075444991103897419.correct : P12075444991103897419.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104777] [A104777.P12075444991103897419.a, A104777.P15788971021228334833.a] [A007310, A007310.P9946423629536973135.a]

end A104777

/-! ## A104777.P2689789989304511141

`9*(n+1-1/2)²+1/4+(-1)^(n+1)*(3*(n+1)-3/2)`
-/

namespace A104777.P2689789989304511141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  9 * ((n + 1 : ℚ) - (1 : ℚ) / 2) ^ 2 + (1 : ℚ) / 4 + ((-1) ^ (n + 1) : ℚ) * ((3 * (n + 1) : ℚ) - (3 : ℚ) / 2)

end

end A104777.P2689789989304511141

namespace A104777

/-- `9*(n+1-1/2)²+1/4+(-1)^(n+1)*(3*(n+1)-3/2)` -/
def P2689789989304511141.Spec : Prop :=
  ∀ n, P2689789989304511141.a n = (A104777 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2689789989304511141.correct : P2689789989304511141.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104777] [A104777.P2689789989304511141.a, A104777.P15788971021228334833.a] [A007310, A007310.P9946423629536973135.a]

end A104777

/-! ## A104777.P15788971021228334833

`A007310(n+1)²`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A104777

/-- `A007310(n+1)²` -/
def P15788971021228334833.Spec : Prop :=
  ∀ n, P15788971021228334833.a n = A104777 (n + 1)

theorem P15788971021228334833.correct : P15788971021228334833.Spec := by
  intro n
  simp only [A104777, Nat.add_sub_cancel]

end A104777

/-! ## A104777.P8695642586868425883

`filter[n², #%6]`
-/

namespace A104777.P8695642586868425883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => f1 j % 6 = 1) n)

end

end A104777.P8695642586868425883

namespace A104777

/-- `filter[n², #%6]` -/
def P8695642586868425883.Spec : Prop :=
  ∀ n, (P8695642586868425883.a n : ℤ) = A104777 (n + 1)

end A104777

/-! ## A104777.P4099623635316592406

`filter[n², gcd(6, #)]`
-/

namespace A104777.P4099623635316592406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Nat.gcd 6 (f1 j) = 1) n)

end

end A104777.P4099623635316592406

namespace A104777

/-- `filter[n², gcd(6, #)]` -/
def P4099623635316592406.Spec : Prop :=
  ∀ n, (P4099623635316592406.a n : ℤ) = A104777 (n + 1)

end A104777

/-! ## A104777.P5982073775277330432

`fp[lcm(2, n)/6]²`
-/

namespace A104777.P5982073775277330432
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 ^ 2

end

end A104777.P5982073775277330432

namespace A104777

/-- `fp[lcm(2, n)/6]²` -/
def P5982073775277330432.Spec : Prop :=
  ∀ n, (P5982073775277330432.a n : ℤ) = A104777 (n + 1)

end A104777

/-! ## A104777.P6446010944666700601

`or(1, 3*n+1)²`
-/

namespace A104777.P6446010944666700601
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (3 * n + 1) ^ 2

end

end A104777.P6446010944666700601

namespace A104777

/-- `or(1, 3*n+1)²` -/
def P6446010944666700601.Spec : Prop :=
  ∀ n, (P6446010944666700601.a n : ℤ) = A104777 (n + 1)

end A104777

/-! ## A104777.P4842965429703165561

`or(1, 3*n+1)^2`
-/

namespace A104777.P4842965429703165561
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (3 * n + 1) ^ 2

end

end A104777.P4842965429703165561

namespace A104777

/-- `or(1, 3*n+1)^2` -/
def P4842965429703165561.Spec : Prop :=
  ∀ n, (P4842965429703165561.a n : ℤ) = A104777 (n + 1)

end A104777

/-! ## A104777.P16272446708397010350

`(2-or(1, -(3*n)))²`
-/

namespace A104777.P16272446708397010350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - Int.lor 1 (-(3 * n : ℤ))) ^ 2

end

end A104777.P16272446708397010350

namespace A104777

/-- `(2-or(1, -(3*n)))²` -/
def P16272446708397010350.Spec : Prop :=
  ∀ n, P16272446708397010350.a n = A104777 (n + 1)

end A104777

/-! ## A104777.P17193445867923788146

`(1-∑[4/gcd(2, n)])²`
-/

namespace A104777.P17193445867923788146
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 / (Nat.gcd 2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - ∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A104777.P17193445867923788146

namespace A104777

/-- `(1-∑[4/gcd(2, n)])²` -/
def P17193445867923788146.Spec : Prop :=
  ∀ n, P17193445867923788146.a n = (A104777 (n + 1) : ℚ)

end A104777

/-! ## A104777.P703966944694598547

`record[lcm(3, or(1, n))²]/9`
-/

namespace A104777.P703966944694598547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 (Nat.lor 1 n) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 9

end

end A104777.P703966944694598547

namespace A104777

/-- `record[lcm(3, or(1, n))²]/9` -/
def P703966944694598547.Spec : Prop :=
  ∀ n, P703966944694598547.a n = (A104777 (n + 1) : ℚ)

end A104777

/-! ## A104777.P3042051905837632918

`fp[or(1, n-1)/3]²`
-/

namespace A104777.P3042051905837632918
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor 1 ((n : ℤ) - 1) : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 ^ 2

end

end A104777.P3042051905837632918

namespace A104777

/-- `fp[or(1, n-1)/3]²` -/
def P3042051905837632918.Spec : Prop :=
  ∀ n, (P3042051905837632918.a n : ℤ) = A104777 (n + 1)

end A104777

/-! ## A104777.P6320780131373429672

`fp[xor(1, n-1)/3]²`
-/

namespace A104777.P6320780131373429672
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.xor 1 ((n : ℤ) - 1) : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 ^ 2

end

end A104777.P6320780131373429672

namespace A104777

/-- `fp[xor(1, n-1)/3]²` -/
def P6320780131373429672.Spec : Prop :=
  ∀ n, (P6320780131373429672.a n : ℤ) = A104777 (n + 1)

end A104777

/-! ## A104777.P3633399629156044856

`(∑[3^(n%2)]+n)²`
-/

namespace A104777.P3633399629156044856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ (n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + n) ^ 2

end

end A104777.P3633399629156044856

namespace A104777

/-- `(∑[3^(n%2)]+n)²` -/
def P3633399629156044856.Spec : Prop :=
  ∀ n, (P3633399629156044856.a n : ℤ) = A104777 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3633399629156044856.correct : P3633399629156044856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104777] [A104777.P3633399629156044856.f1, A104777.P3633399629156044856.a, A104777.P15788971021228334833.a] [A007310, A007310.P9946423629536973135.a]

end A104777

/-! ## A104777.P3609002356969734158

`∑[6-a(n-1)]²` with `a(0)=1, a(1)=4`
-/

namespace A104777.P3609002356969734158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  6 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A104777.P3609002356969734158

namespace A104777

/-- `∑[6-a(n-1)]²` -/
def P3609002356969734158.Spec : Prop :=
  ∀ n, P3609002356969734158.a n = A104777 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3609002356969734158.correct : P3609002356969734158.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104777] [A104777.P3609002356969734158.f1, A104777.P3609002356969734158.a, A104777.P15788971021228334833.a] [A007310, A007310.P9946423629536973135.a]

end A104777

/-! ## A104777.P14667916882526642684

`(or(1, n+1)+n+n)²`
-/

namespace A104777.P14667916882526642684
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (n + 1) + n + n) ^ 2

end

end A104777.P14667916882526642684

namespace A104777

/-- `(or(1, n+1)+n+n)²` -/
def P14667916882526642684.Spec : Prop :=
  ∀ n, (P14667916882526642684.a n : ℤ) = A104777 (n + 1)

end A104777

/-! ## A104777.P12846954476326742794

`(record[and(n+1, -3)]+n)²`
-/

namespace A104777.P12846954476326742794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (-3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n : ℤ)) ^ 2

end

end A104777.P12846954476326742794

namespace A104777

/-- `(record[and(n+1, -3)]+n)²` -/
def P12846954476326742794.Spec : Prop :=
  ∀ n, P12846954476326742794.a n = A104777 (n + 1)

end A104777

/-! ## A104777.P10687103760891723274

`∑[floor(a(n-2))]^2` with `a(0)=1, a(1)=4, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A104777.P10687103760891723274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 2] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A104777.P10687103760891723274

namespace A104777

/-- `∑[floor(a(n-2))]^2` -/
def P10687103760891723274.Spec : Prop :=
  ∀ n, (P10687103760891723274.a n : ℤ) = A104777 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10687103760891723274.correct : P10687103760891723274.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A104777] [A104777.P10687103760891723274.f1, A104777.P10687103760891723274.a, A104777.P15788971021228334833.a] [A007310, A007310.P9946423629536973135.a]

end A104777

/-! ## A104777.P18217076918790649903

`(1-∑[2*and(1, n)+2])²`
-/

namespace A104777.P18217076918790649903
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.land 1 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) ^ 2

end

end A104777.P18217076918790649903

namespace A104777

/-- `(1-∑[2*and(1, n)+2])²` -/
def P18217076918790649903.Spec : Prop :=
  ∀ n, P18217076918790649903.a n = A104777 (n + 1)

end A104777

/-!
# A104778: Table of values with shape sequence A000041 related to involutions and multinomials. Also column sums of the Kostka matrices associated with the partitions (in Abramowitz & Stegun ordering).

The programs for A104778, there is no canonical definition to state claims against.
-/

/-! ## A104778.P8937188981674881717

`∑{d}[A059901(n), A320656(#)]`
-/

namespace A104778.P8937188981674881717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059901 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A320656 d

end

end A104778.P8937188981674881717

/-! ## A104778.P2120759241397561139

`A321757(A185974(n))`
-/

namespace A104778.P2120759241397561139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321757 (A185974 n).toNat

end

end A104778.P2120759241397561139

/-! ## A104778.P7589593228326515720

`A194980(gcd(A061868(n+1), A194480(n+1)))`
-/

namespace A104778.P7589593228326515720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194980 (Int.gcd (A061868 (n + 1)) (A194480 (n + 1)))

end

end A104778.P7589593228326515720

/-!
# A104779: a(n) is the sum of entries of n-th Kostka matrix for the partitions of n.

The programs for A104779, there is no canonical definition to state claims against.
-/

/-! ## A104779.P12373805534577664562

`A184415(A148192(n))`
-/

namespace A104779.P12373805534577664562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184415 (A148192 n).toNat

end

end A104779.P12373805534577664562

/-! ## A104779.P6509625515142976789

`A156689(A359721(n))`
-/

namespace A104779.P6509625515142976789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156689 (A359721 n).toNat

end

end A104779.P6509625515142976789

/-! ## A104779.P8639068341823001928

`A319558(n)+A259019(A322276(n))`
-/

namespace A104779.P8639068341823001928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319558 n + A259019 (A322276 n).toNat

end

end A104779.P8639068341823001928

/-!
# A104782: Smallest n^e (e>1) containing n in decimal representation.

The programs for A104782, there is no canonical definition to state claims against.
-/

/-! ## A104782.P11743137932338499076

`(1+n)^A045537(1+n)`
-/

namespace A104782.P11743137932338499076
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) ^ (A045537 (1 + n) : ℤ)

end

end A104782.P11743137932338499076

/-! ## A104782.P13538571444458978866

`A111442(A156136(∑[n]))`
-/

namespace A104782.P13538571444458978866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111442 (A156136 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A104782.P13538571444458978866

/-! ## A104782.P7531239588849478763

`A373291(A043315(n+1))`
-/

namespace A104782.P7531239588849478763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373291 (A043315 (n + 1)).toNat

end

end A104782.P7531239588849478763

/-! ## A104782.P13492205142771127108

`A373291(A082743(n))`
-/

namespace A104782.P13492205142771127108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373291 (A082743 n).toNat

end

end A104782.P13492205142771127108

/-!
# A104783: Prime numbers p such that pi(p) + 2*p is a square.

The programs for A104783, there is no canonical definition to state claims against.
-/

/-! ## A104783.P9002021659126890133

`A000040(A104776(n+1))`
-/

namespace A104783.P9002021659126890133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A104776 (n + 1)).toNat

end

end A104783.P9002021659126890133

/-! ## A104783.P14755261034088548011

`A008578(A104776(n+1)+1)`
-/

namespace A104783.P14755261034088548011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A104776 (n + 1) + 1).toNat

end

end A104783.P14755261034088548011

/-! ## A104783.P5085155977227476852

`A065091(A104776(n+1)-1)`
-/

namespace A104783.P5085155977227476852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A104776 (n + 1) - 1).toNat

end

end A104783.P5085155977227476852

/-! ## A104783.P5888598834020476423

`A158611(A104776(n+1)+2)`
-/

namespace A104783.P5888598834020476423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A104776 (n + 1) + 2).toNat

end

end A104783.P5888598834020476423

/-! ## A104783.P14895224435181277243

`A215848(A104776(n+1)-2)`
-/

namespace A104783.P14895224435181277243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (A104776 (n + 1) - 2).toNat

end

end A104783.P14895224435181277243

/-!
# A104788: Numbers q such that q^2 = 2*prime(n) + n for some n.

The programs for A104788, there is no canonical definition to state claims against.
-/

/-! ## A104788.P10154454878786998306

`sqrt(A104776(n+1)+2*A104783(n+1))`
-/

namespace A104788.P10154454878786998306
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A104776 (n + 1) + 2 * A104783 (n + 1) : ℝ)

end

end A104788.P10154454878786998306

/-!
# A104792: Triangle T(n,k) = A000330(n-k), n>=1, 0<=k<n, read by rows.

The programs for A104792, the canonical program `A104792.P1798916067318034261` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104792 has offset 1).

The definition of A104792 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000330(row(n)+1-col(n))` (program `A104792.P1798916067318034261`, by `A104792.P1798916067318034261.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104792.P1798916067318034261

`A000330(row(n)+1-col(n))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A104792

/-- `A000330(row(n)+1-col(n))` -/
def P1798916067318034261.Spec : Prop :=
  ∀ n, P1798916067318034261.a n = A104792 (n + 1)

theorem P1798916067318034261.correct : P1798916067318034261.Spec := by
  intro n
  simp only [A104792, Nat.add_sub_cancel]

end A104792

/-! ## A104792.P5386533902808268783

`A000330(row(n)-col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A104792.P5386533902808268783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1).toNat

end

end A104792.P5386533902808268783

namespace A104792

/-- `A000330(row(n)-col(n)+1)` -/
def P5386533902808268783.Spec : Prop :=
  ∀ n, P5386533902808268783.a n = A104792 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5386533902808268783.correct : P5386533902808268783.Spec := by
  sequence_tactic Tactics.offset_window_closers [A104792] [A104792.P5386533902808268783.a, A104792.P1798916067318034261.a] []

end A104792

/-! ## A104792.P15780514001539090027

`A000330(A004736(n+1))`
-/

namespace A104792.P15780514001539090027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 (A004736 (n + 1)).toNat

end

end A104792.P15780514001539090027

namespace A104792

/-- `A000330(A004736(n+1))` -/
def P15780514001539090027.Spec : Prop :=
  ∀ n, P15780514001539090027.a n = A104792 (n + 1)

end A104792

/-! ## A104792.P10559975277461829984

`∑{#}[1-col(n)+row(n), #²]`
-/

namespace A104792.P10559975277461829984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (SequenceMachineLib.triCol n : ℤ) + (SequenceMachineLib.triRow n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, k ^ 2

end

end A104792.P10559975277461829984

namespace A104792

/-- `∑{#}[1-col(n)+row(n), #²]` -/
def P10559975277461829984.Spec : Prop :=
  ∀ n, (P10559975277461829984.a n : ℤ) = A104792 (n + 1)

end A104792

/-! ## A104792.P8080958691956440921

`(1-col(n)+row(n))²+T(n-1,k)` with `a(0)=1`
-/

namespace A104792.P8080958691956440921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 - (SequenceMachineLib.triCol n : ℤ) + (SequenceMachineLib.triRow n : ℤ)) ^ 2 + SequenceMachineLib.triUp a n

end

end A104792.P8080958691956440921

namespace A104792

/-- `(1-col(n)+row(n))²+T(n-1,k)` -/
def P8080958691956440921.Spec : Prop :=
  ∀ n, P8080958691956440921.a n = A104792 (n + 1)

end A104792

/-! ## A104792.P12027832401994156104

`1-(T(n-1,k+1)+2*(col(n)-(T(n-1,k)+row(n))))` with `a(0)=1`
-/

namespace A104792.P12027832401994156104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (SequenceMachineLib.triUpRight a n + 2 * ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n : ℤ))))

end

end A104792.P12027832401994156104

namespace A104792

/-- `1-(T(n-1,k+1)+2*(col(n)-(T(n-1,k)+row(n))))` -/
def P12027832401994156104.Spec : Prop :=
  ∀ n, P12027832401994156104.a n = A104792 (n + 1)

end A104792

/-! ## A104792.P16872439243279077816

`1-(T(n-2,k)+2*(col(n)-(T(n-1,k)+row(n))))` with `a(0)=1`
-/

namespace A104792.P16872439243279077816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (SequenceMachineLib.triUp2 a n + 2 * ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n : ℤ))))

end

end A104792.P16872439243279077816

namespace A104792

/-- `1-(T(n-2,k)+2*(col(n)-(T(n-1,k)+row(n))))` -/
def P16872439243279077816.Spec : Prop :=
  ∀ n, P16872439243279077816.a n = A104792 (n + 1)

end A104792

/-! ## A104792.P17215363022888387550

`T(n-1,k)+(row(n)-col(n)+1)*(row(n)-col(n)+1)` with `a(0)=1`
-/

namespace A104792.P17215363022888387550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1)

end

end A104792.P17215363022888387550

namespace A104792

/-- `T(n-1,k)+(row(n)-col(n)+1)*(row(n)-col(n)+1)` -/
def P17215363022888387550.Spec : Prop :=
  ∀ n, P17215363022888387550.a n = A104792 (n + 1)

end A104792

/-! ## A104792.P13292887748830128143

`C(A099375(n)+3, 3)/4`
-/

namespace A104792.P13292887748830128143
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A099375 n + 3).toNat 3 : ℚ) / 4

end

end A104792.P13292887748830128143

namespace A104792

/-- `C(A099375(n)+3, 3)/4` -/
def P13292887748830128143.Spec : Prop :=
  ∀ n, P13292887748830128143.a n = (A104792 (n + 1) : ℚ)

end A104792

/-! ## A104792.P7387531557927709829

`A056520(C(comp[∑[n]]-n, 2)-n)-1`
-/

namespace A104792.P7387531557927709829
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056520 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n) - 1

end

end A104792.P7387531557927709829

namespace A104792

/-- `A056520(C(comp[∑[n]]-n, 2)-n)-1` -/
def P7387531557927709829.Spec : Prop :=
  ∀ n, P7387531557927709829.a n = A104792 (n + 1)

end A104792

/-! ## A104792.P3628151583735245058

`A153056(C(comp[∑[n]]-n, 2)-n)-2`
-/

namespace A104792.P3628151583735245058
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153056 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n) - 2

end

end A104792.P3628151583735245058

namespace A104792

/-- `A153056(C(comp[∑[n]]-n, 2)-n)-2` -/
def P3628151583735245058.Spec : Prop :=
  ∀ n, P3628151583735245058.a n = A104792 (n + 1)

end A104792

/-! ## A104792.P10649690639340291421

`A006331(C(comp[∑[n]]-n, 2)-n)/2`
-/

namespace A104792.P10649690639340291421
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006331 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n) : ℚ) / 2

end

end A104792.P10649690639340291421

namespace A104792

/-- `A006331(C(comp[∑[n]]-n, 2)-n)/2` -/
def P10649690639340291421.Spec : Prop :=
  ∀ n, P10649690639340291421.a n = (A104792 (n + 1) : ℚ)

end A104792

/-! ## A104792.P298074809777053145

`A006918(A099375(n))`
-/

namespace A104792.P298074809777053145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 (A099375 n).toNat

end

end A104792.P298074809777053145

namespace A104792

/-- `A006918(A099375(n))` -/
def P298074809777053145.Spec : Prop :=
  ∀ n, P298074809777053145.a n = A104792 (n + 1)

end A104792

/-! ## A104792.P16551625258860619928

`A193976(n)-A104633(n+1)`
-/

namespace A104792.P16551625258860619928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193976 n - A104633 (n + 1)

end

end A104792.P16551625258860619928

namespace A104792

/-- `A193976(n)-A104633(n+1)` -/
def P16551625258860619928.Spec : Prop :=
  ∀ n, P16551625258860619928.a n = A104792 (n + 1)

end A104792

/-! ## A104792.P5804528612899763545

`2*A104634(n+1)-A213750(n+1)`
-/

namespace A104792.P5804528612899763545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A104634 (n + 1) - A213750 (n + 1)

end

end A104792.P5804528612899763545

namespace A104792

/-- `2*A104634(n+1)-A213750(n+1)` -/
def P5804528612899763545.Spec : Prop :=
  ∀ n, P5804528612899763545.a n = A104792 (n + 1)

end A104792

/-! ## A104792.P5275581782935166352

`A208323(A055461(n+1))`
-/

namespace A104792.P5275581782935166352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208323 (A055461 (n + 1)).toNat

end

end A104792.P5275581782935166352

namespace A104792

/-- `A208323(A055461(n+1))` -/
def P5275581782935166352.Spec : Prop :=
  ∀ n, P5275581782935166352.a n = A104792 (n + 1)

end A104792

/-! ## A104792.P7903444918124884379

`A093127(A131782(n+1))`
-/

namespace A104792.P7903444918124884379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093127 (A131782 (n + 1)).toNat

end

end A104792.P7903444918124884379

namespace A104792

/-- `A093127(A131782(n+1))` -/
def P7903444918124884379.Spec : Prop :=
  ∀ n, P7903444918124884379.a n = A104792 (n + 1)

end A104792

/-! ## A104792.P11279739678206370807

`A154225(A212012(n+1))`
-/

namespace A104792.P11279739678206370807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154225 (A212012 (n + 1)).toNat

end

end A104792.P11279739678206370807

namespace A104792

/-- `A154225(A212012(n+1))` -/
def P11279739678206370807.Spec : Prop :=
  ∀ n, P11279739678206370807.a n = A104792 (n + 1)

end A104792

/-! ## A104792.P9822755936083094403

`A062367(A130321(n))`
-/

namespace A104792.P9822755936083094403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062367 (A130321 n).toNat

end

end A104792.P9822755936083094403

namespace A104792

/-- `A062367(A130321(n))` -/
def P9822755936083094403.Spec : Prop :=
  ∀ n, P9822755936083094403.a n = A104792 (n + 1)

end A104792

/-! ## A104792.P14489389178581977609

`A329752(A130328(n))`
-/

namespace A104792.P14489389178581977609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329752 (A130328 n).toNat

end

end A104792.P14489389178581977609

namespace A104792

/-- `A329752(A130328(n))` -/
def P14489389178581977609.Spec : Prop :=
  ∀ n, P14489389178581977609.a n = A104792 (n + 1)

end A104792

/-!
# A104793: Triangle T(n,k) = A023537(n-k), n >= 1, 0 <= k < n, read by rows.

The programs for A104793, the canonical program `A104793.P3883030209484274016` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104793 has offset 1).

The definition of A104793 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A023537(row(n)+1-col(n))` (program `A104793.P3883030209484274016`, by `A104793.P3883030209484274016.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104793.P3883030209484274016

`A023537(row(n)+1-col(n))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A104793

/-- `A023537(row(n)+1-col(n))` -/
def P3883030209484274016.Spec : Prop :=
  ∀ n, P3883030209484274016.a n = A104793 (n + 1)

theorem P3883030209484274016.correct : P3883030209484274016.Spec := by
  intro n
  simp only [A104793, Nat.add_sub_cancel]

end A104793

/-! ## A104793.P18324530766478589606

`A023537(row(n)-col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A104793.P18324530766478589606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023537 ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1).toNat

end

end A104793.P18324530766478589606

namespace A104793

/-- `A023537(row(n)-col(n)+1)` -/
def P18324530766478589606.Spec : Prop :=
  ∀ n, P18324530766478589606.a n = A104793 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P18324530766478589606.correct : P18324530766478589606.Spec := by
  sequence_tactic Tactics.offset_window_closers [A104793] [A104793.P18324530766478589606.a, A104793.P3883030209484274016.a] []

end A104793

/-! ## A104793.P11127849527871265283

`A023537(A004736(n+1))`
-/

namespace A104793.P11127849527871265283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023537 (A004736 (n + 1)).toNat

end

end A104793.P11127849527871265283

namespace A104793

/-- `A023537(A004736(n+1))` -/
def P11127849527871265283.Spec : Prop :=
  ∀ n, P11127849527871265283.a n = A104793 (n + 1)

end A104793

/-! ## A104793.P8125593956807567047

`T(n-1,k)+T(n-1,k+1)+3*(row(n)-col(n))+1` with `a(0)=1`
-/

namespace A104793.P8125593956807567047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpRight a n + 3 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) + 1

end

end A104793.P8125593956807567047

namespace A104793

/-- `T(n-1,k)+T(n-1,k+1)+3*(row(n)-col(n))+1` -/
def P8125593956807567047.Spec : Prop :=
  ∀ n, P8125593956807567047.a n = A104793 (n + 1)

end A104793

/-! ## A104793.P5669688305003853046

`A117333(A104792(n+1))`
-/

namespace A104793.P5669688305003853046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117333 (A104792 (n + 1)).toNat

end

end A104793.P5669688305003853046

namespace A104793

/-- `A117333(A104792(n+1))` -/
def P5669688305003853046.Spec : Prop :=
  ∀ n, P5669688305003853046.a n = A104793 (n + 1)

end A104793

/-!
# A104794: Expansion of theta_4(q)^2 in powers of q.

The programs for A104794, there is no canonical definition to state claims against.
-/

/-! ## A104794.P6026662494125117266

`(-1)^n*A004018(n)`
-/

namespace A104794.P6026662494125117266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A004018 n

end

end A104794.P6026662494125117266

/-! ## A104794.P11574212961598226883

`A204531(8*n)`
-/

namespace A104794.P11574212961598226883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204531 (8 * n)

end

end A104794.P11574212961598226883

/-! ## A104794.P9377492728764924066

`A246950(8*n)`
-/

namespace A104794.P9377492728764924066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246950 (8 * n)

end

end A104794.P9377492728764924066

/-! ## A104794.P16153269536964302876

`A256014(9*n)`
-/

namespace A104794.P16153269536964302876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256014 (9 * n)

end

end A104794.P16153269536964302876

/-! ## A104794.P9001836517817668891

`A258210(9*n)`
-/

namespace A104794.P9001836517817668891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258210 (9 * n)

end

end A104794.P9001836517817668891

/-! ## A104794.P17962679331909729430

`A004018(n)/(-1)^n`
-/

namespace A104794.P17962679331909729430
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004018 n : ℚ) / ((-1) ^ n : ℚ)

end

end A104794.P17962679331909729430

/-! ## A104794.P11267557050968953475

`A004018(n)*A033999(n)`
-/

namespace A104794.P11267557050968953475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004018 n * A033999 n

end

end A104794.P11267557050968953475

/-! ## A104794.P6797781356297530388

`A057079(n)*A256280(n)`
-/

namespace A104794.P6797781356297530388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057079 n * A256280 n

end

end A104794.P6797781356297530388

/-! ## A104794.P16366524334278963500

`A132954(n)*A258292(n)`
-/

namespace A104794.P16366524334278963500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132954 n * A258292 n

end

end A104794.P16366524334278963500

/-! ## A104794.P16423808927868976781

`A131714(n)*A259761(n)`
-/

namespace A104794.P16423808927868976781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131714 n * A259761 n

end

end A104794.P16423808927868976781

/-! ## A104794.P18170188261275763926

`A131714(n)²*A256282(n)`
-/

namespace A104794.P18170188261275763926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131714 n ^ 2 * A256282 n

end

end A104794.P18170188261275763926

/-! ## A104794.P15349238202465590622

`A004018(n)*A309873(n+1)`
-/

namespace A104794.P15349238202465590622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004018 n * A309873 (n + 1)

end

end A104794.P15349238202465590622

/-! ## A104794.P948039791662039996

`A004018(n)*A305575(xor(n, n+1))`
-/

namespace A104794.P948039791662039996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004018 n * A305575 (Nat.xor n (n + 1))

end

end A104794.P948039791662039996

/-! ## A104794.P7183517446588864543

`A000143(n)*A004018(n)/A035016(n)`
-/

namespace A104794.P7183517446588864543
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000143 n * A004018 n : ℚ) / (A035016 n : ℚ)

end

end A104794.P7183517446588864543

/-! ## A104794.P6141312309737518674

`2*A004018(A014601(n))-A004018(n)`
-/

namespace A104794.P6141312309737518674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004018 (A014601 n).toNat - A004018 n

end

end A104794.P6141312309737518674

/-! ## A104794.P2460530042521230205

`A004018(n)*A056594(2*n)`
-/

namespace A104794.P2460530042521230205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004018 n * A056594 (2 * n)

end

end A104794.P2460530042521230205

/-! ## A104794.P6841032003018367416

`A004018(n)*A101455(2*n+1)`
-/

namespace A104794.P6841032003018367416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004018 n * A101455 (2 * n + 1)

end

end A104794.P6841032003018367416

/-! ## A104794.P5724481220677811581

`A132367(2*n+1)*A259761(n)*A132367(n+1)`
-/

namespace A104794.P5724481220677811581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132367 (2 * n + 1) * A259761 n * A132367 (n + 1)

end

end A104794.P5724481220677811581

/-! ## A104794.P138350217220542455

`A001934(n)*A004018(n)/A004403(n)`
-/

namespace A104794.P138350217220542455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001934 n * A004018 n : ℚ) / (A004403 n : ℚ)

end

end A104794.P138350217220542455

/-! ## A104794.P6713131986621829470

`2*A004531(2*n)-A004531(4*n)`
-/

namespace A104794.P6713131986621829470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004531 (2 * n) - A004531 (4 * n)

end

end A104794.P6713131986621829470

/-!
# A104795: Triangle T(n,k) = C(n,k)+1 for k<n; T(n,k) = 1 for k=n, read by rows.

The programs for A104795, the canonical program `A104795.P8831805328203107908` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104795 has offset 0).

The definition of A104795 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A104795.P8831805328203107908

`C(row(n), col(n)+C(col(n), row(n)))+1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104795

/-- `C(row(n), col(n)+C(col(n), row(n)))+1` -/
def P8831805328203107908.Spec : Prop :=
  ∀ n, (P8831805328203107908.a n : ℤ) = A104795 n

theorem P8831805328203107908.correct : P8831805328203107908.Spec := by
  intro n
  simp only [A104795]

end A104795

/-! ## A104795.P9725627747213839512

`A198321(1+n)+1`
-/

namespace A104795.P9725627747213839512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198321 (1 + n) + 1

end

end A104795.P9725627747213839512

namespace A104795

/-- `A198321(1+n)+1` -/
def P9725627747213839512.Spec : Prop :=
  ∀ n, P9725627747213839512.a n = A104795 n

end A104795

/-! ## A104795.P8859138288277249234

`floor(A129994(n)/2)+1`
-/

namespace A104795.P8859138288277249234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A129994 n : ℚ) / 2⌋ + 1

end

end A104795.P8859138288277249234

namespace A104795

/-- `floor(A129994(n)/2)+1` -/
def P8859138288277249234.Spec : Prop :=
  ∀ n, P8859138288277249234.a n = A104795 n

end A104795

/-! ## A104795.P14211944285106345735

`floor(A131127(n)/2)+1`
-/

namespace A104795.P14211944285106345735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A131127 n : ℚ) / 2⌋ + 1

end

end A104795.P14211944285106345735

namespace A104795

/-- `floor(A131127(n)/2)+1` -/
def P14211944285106345735.Spec : Prop :=
  ∀ n, P14211944285106345735.a n = A104795 n

end A104795

/-! ## A104795.P7272614484827922006

`floor(A131111(n)/3)+1`
-/

namespace A104795.P7272614484827922006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A131111 n : ℚ) / 3⌋ + 1

end

end A104795.P7272614484827922006

namespace A104795

/-- `floor(A131111(n)/3)+1` -/
def P7272614484827922006.Spec : Prop :=
  ∀ n, P7272614484827922006.a n = A104795 n

end A104795

/-! ## A104795.P131792266522726726

`floor(A131113(n)/5)+1`
-/

namespace A104795.P131792266522726726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A131113 n : ℚ) / 5⌋ + 1

end

end A104795.P131792266522726726

namespace A104795

/-- `floor(A131113(n)/5)+1` -/
def P131792266522726726.Spec : Prop :=
  ∀ n, P131792266522726726.a n = A104795 n

end A104795

/-! ## A104795.P10897761926470231855

`A132735(n)+char[∑[n+1]]`
-/

namespace A104795.P10897761926470231855
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132735 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A104795.P10897761926470231855

namespace A104795

/-- `A132735(n)+char[∑[n+1]]` -/
def P10897761926470231855.Spec : Prop :=
  ∀ n, P10897761926470231855.a n = A104795 n

end A104795

/-! ## A104795.P3789373054690209529

`A007318(n)+1-Δ[row(n)]`
-/

namespace A104795.P3789373054690209529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + 1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A104795.P3789373054690209529

namespace A104795

/-- `A007318(n)+1-Δ[row(n)]` -/
def P3789373054690209529.Spec : Prop :=
  ∀ n, P3789373054690209529.a n = A104795 n

end A104795

/-! ## A104795.P180020244356677086

`C(row(n), col(n))+1-A023531(n)`
-/

namespace A104795.P180020244356677086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) + 1 : ℤ) - A023531 n

end

end A104795.P180020244356677086

namespace A104795

/-- `C(row(n), col(n))+1-A023531(n)` -/
def P180020244356677086.Spec : Prop :=
  ∀ n, P180020244356677086.a n = A104795 n

end A104795

/-! ## A104795.P10701348350248146263

`A023532(n)+A007318(n)`
-/

namespace A104795.P10701348350248146263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023532 n + A007318 n

end

end A104795.P10701348350248146263

namespace A104795

/-- `A023532(n)+A007318(n)` -/
def P10701348350248146263.Spec : Prop :=
  ∀ n, P10701348350248146263.a n = A104795 n

end A104795

/-! ## A104795.P16169495966972574004

`A129994(n)-A014473(n)`
-/

namespace A104795.P16169495966972574004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129994 n - A014473 n

end

end A104795.P16169495966972574004

namespace A104795

/-- `A129994(n)-A014473(n)` -/
def P16169495966972574004.Spec : Prop :=
  ∀ n, P16169495966972574004.a n = A104795 n

end A104795

/-! ## A104795.P13830825537973235580

`A023532(n)+abs(A130595(n))`
-/

namespace A104795.P13830825537973235580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023532 n + |A130595 n|

end

end A104795.P13830825537973235580

namespace A104795

/-- `A023532(n)+abs(A130595(n))` -/
def P13830825537973235580.Spec : Prop :=
  ∀ n, P13830825537973235580.a n = A104795 n

end A104795

/-! ## A104795.P6017246707421101510

`A123110(n+1)+A007318(n)`
-/

namespace A104795.P6017246707421101510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123110 (n + 1) + A007318 n

end

end A104795.P6017246707421101510

namespace A104795

/-- `A123110(n+1)+A007318(n)` -/
def P6017246707421101510.Spec : Prop :=
  ∀ n, P6017246707421101510.a n = A104795 n

end A104795

/-! ## A104795.P11100499739120018380

`A206735(A103452(n)+n)+1`
-/

namespace A104795.P11100499739120018380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 (A103452 n + (n : ℤ)).toNat + 1

end

end A104795.P11100499739120018380

namespace A104795

/-- `A206735(A103452(n)+n)+1` -/
def P11100499739120018380.Spec : Prop :=
  ∀ n, P11100499739120018380.a n = A104795 n

end A104795

/-! ## A104795.P3376306246294644908

`A007318(n)+1-A023531(n)`
-/

namespace A104795.P3376306246294644908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (1 - A023531 n)

end

end A104795.P3376306246294644908

namespace A104795

/-- `A007318(n)+1-A023531(n)` -/
def P3376306246294644908.Spec : Prop :=
  ∀ n, P3376306246294644908.a n = A104795 n

end A104795

/-! ## A104795.P10546407804245385059

`A129994(n)+1-A007318(n)`
-/

namespace A104795.P10546407804245385059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129994 n + (1 - A007318 n)

end

end A104795.P10546407804245385059

namespace A104795

/-- `A129994(n)+1-A007318(n)` -/
def P10546407804245385059.Spec : Prop :=
  ∀ n, P10546407804245385059.a n = A104795 n

end A104795

/-! ## A104795.P482666499223309297

`A131923(n)-A052146(n+1)`
-/

namespace A104795.P482666499223309297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131923 n - A052146 (n + 1)

end

end A104795.P482666499223309297

namespace A104795

/-- `A131923(n)-A052146(n+1)` -/
def P482666499223309297.Spec : Prop :=
  ∀ n, P482666499223309297.a n = A104795 n

end A104795

/-! ## A104795.P2920838755017548891

`A132749(n)+1-A103451(n)`
-/

namespace A104795.P2920838755017548891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n + (1 - A103451 n)

end

end A104795.P2920838755017548891

namespace A104795

/-- `A132749(n)+1-A103451(n)` -/
def P2920838755017548891.Spec : Prop :=
  ∀ n, P2920838755017548891.a n = A104795 n

end A104795

/-! ## A104795.P13758154114266601177

`A131111(n)+1-A129994(n)`
-/

namespace A104795.P13758154114266601177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131111 n + (1 - A129994 n)

end

end A104795.P13758154114266601177

namespace A104795

/-- `A131111(n)+1-A129994(n)` -/
def P13758154114266601177.Spec : Prop :=
  ∀ n, P13758154114266601177.a n = A104795 n

end A104795

/-! ## A104795.P15274167321920222048

`A131112(n)+1-A131111(n)`
-/

namespace A104795.P15274167321920222048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131112 n + (1 - A131111 n)

end

end A104795.P15274167321920222048

namespace A104795

/-- `A131112(n)+1-A131111(n)` -/
def P15274167321920222048.Spec : Prop :=
  ∀ n, P15274167321920222048.a n = A104795 n

end A104795

/-!
# A104796: Triangle read by rows: T(n,k) = (n+1-k)*Fibonacci(n+2-k), for n>=1, 1<=k<=n.

The programs for A104796, the canonical program `A104796.P3458125468850642598` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104796 has offset 1).

The definition of A104796 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)+1-col(n))*A000045(row(n)+2-col(n))` (program `A104796.P3458125468850642598`, by `A104796.P3458125468850642598.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104796.P3458125468850642598

`(row(n)+1-col(n))*A000045(row(n)+2-col(n))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A104796

/-- `(row(n)+1-col(n))*A000045(row(n)+2-col(n))` -/
def P3458125468850642598.Spec : Prop :=
  ∀ n, P3458125468850642598.a n = A104796 (n + 1)

theorem P3458125468850642598.correct : P3458125468850642598.Spec := by
  intro n
  simp only [A104796, Nat.add_sub_cancel]

end A104796

/-! ## A104796.P12020594306640408881

`(row(n)+2-(col(n)+1))*A000045(row(n)+3-(col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A104796.P12020594306640408881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n + 2 : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ)) * A000045 (SequenceMachineLib.triRow n + 3 - (SequenceMachineLib.triCol n + 1))

end

end A104796.P12020594306640408881

namespace A104796

/-- `(row(n)+2-(col(n)+1))*A000045(row(n)+3-(col(n)+1))` -/
def P12020594306640408881.Spec : Prop :=
  ∀ n, P12020594306640408881.a n = A104796 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P12020594306640408881.correct : P12020594306640408881.Spec := by
  intro n
  simp only [A104796, Nat.add_sub_cancel, A104796.P12020594306640408881.a, A104796.P3458125468850642598.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A104796

/-! ## A104796.P10355912412109213293

`A023607(1-(col(n)-row(n)))`
-/

namespace A104796.P10355912412109213293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023607 (1 - ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ))).toNat

end

end A104796.P10355912412109213293

namespace A104796

/-- `A023607(1-(col(n)-row(n)))` -/
def P10355912412109213293.Spec : Prop :=
  ∀ n, P10355912412109213293.a n = A104796 (n + 1)

end A104796

/-! ## A104796.P12368962188952949879

`A000045(A025581(n)+2)*A004736(n+1)`
-/

namespace A104796.P12368962188952949879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A025581 n + 2).toNat * A004736 (n + 1)

end

end A104796.P12368962188952949879

namespace A104796

/-- `A000045(A025581(n)+2)*A004736(n+1)` -/
def P12368962188952949879.Spec : Prop :=
  ∀ n, P12368962188952949879.a n = A104796 (n + 1)

end A104796

/-! ## A104796.P16579429066722524565

`A000045(A004736(n+1)+1)*A004736(n+1)`
-/

namespace A104796.P16579429066722524565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A004736 (n + 1) + 1).toNat * A004736 (n + 1)

end

end A104796.P16579429066722524565

namespace A104796

/-- `A000045(A004736(n+1)+1)*A004736(n+1)` -/
def P16579429066722524565.Spec : Prop :=
  ∀ n, P16579429066722524565.a n = A104796 (n + 1)

end A104796

/-! ## A104796.P12155900354524435781

`A004736(n+1)*A212804(A004736(n+1)+2)`
-/

namespace A104796.P12155900354524435781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) * A212804 (A004736 (n + 1) + 2).toNat

end

end A104796.P12155900354524435781

namespace A104796

/-- `A004736(n+1)*A212804(A004736(n+1)+2)` -/
def P12155900354524435781.Spec : Prop :=
  ∀ n, P12155900354524435781.a n = A104796 (n + 1)

end A104796

/-! ## A104796.P15059421327785314620

`A004736(n+1)*A324969(A004736(n+1)+2)`
-/

namespace A104796.P15059421327785314620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) * A324969 (A004736 (n + 1) + 2).toNat

end

end A104796.P15059421327785314620

namespace A104796

/-- `A004736(n+1)*A324969(A004736(n+1)+2)` -/
def P15059421327785314620.Spec : Prop :=
  ∀ n, P15059421327785314620.a n = A104796 (n + 1)

end A104796

/-! ## A104796.P2547399077954748250

`A000045(A004736(A014132(n+1)))*A004736(n+1)`
-/

namespace A104796.P2547399077954748250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A004736 (A014132 (n + 1)).toNat).toNat * A004736 (n + 1)

end

end A104796.P2547399077954748250

namespace A104796

/-- `A000045(A004736(A014132(n+1)))*A004736(n+1)` -/
def P2547399077954748250.Spec : Prop :=
  ∀ n, P2547399077954748250.a n = A104796 (n + 1)

end A104796

/-! ## A104796.P15401166261846680824

`A035612(A035513(n+1))*A139764(A035513(n+1))`
-/

namespace A104796.P15401166261846680824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035612 (A035513 (n + 1)).toNat * A139764 (A035513 (n + 1)).toNat

end

end A104796.P15401166261846680824

namespace A104796

/-- `A035612(A035513(n+1))*A139764(A035513(n+1))` -/
def P15401166261846680824.Spec : Prop :=
  ∀ n, P15401166261846680824.a n = A104796 (n + 1)

end A104796

/-!
# A104797: Triangle T(n,k) = Fib(n-k+4)-n-k-3, n>=1, 0<=k<n, read by rows.

The programs for A104797, the canonical program `A104797.P14309129992854084573` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104797 has offset 1).

The definition of A104797 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A104797.P14309129992854084573

`row(n)-col(n)+T(n-1,k+1)+1+T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A104797

/-- `row(n)-col(n)+T(n-1,k+1)+1+T(n-1,k)` -/
def P14309129992854084573.Spec : Prop :=
  ∀ n, P14309129992854084573.a n = A104797 (n + 1)

theorem P14309129992854084573.correct : P14309129992854084573.Spec := by
  intro n
  simp only [A104797, Nat.add_sub_cancel]

end A104797

/-! ## A104797.P3723525659736501846

`row(n)-col(n)+1+T(n-1,k)+T(n-2,k)` with `a(0)=1`
-/

namespace A104797.P3723525659736501846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 + SequenceMachineLib.triUp a n + SequenceMachineLib.triUp2 a n

end

end A104797.P3723525659736501846

namespace A104797

/-- `row(n)-col(n)+1+T(n-1,k)+T(n-2,k)` -/
def P3723525659736501846.Spec : Prop :=
  ∀ n, P3723525659736501846.a n = A104797 (n + 1)

end A104797

/-! ## A104797.P8403577674605797745

`2*T(n-1,k)+1-T(row(n)-3, col(n))` with `a(0)=1`
-/

namespace A104797.P8403577674605797745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUp a n + 1 - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 3) (SequenceMachineLib.triCol n : ℤ)

end

end A104797.P8403577674605797745

namespace A104797

/-- `2*T(n-1,k)+1-T(row(n)-3, col(n))` -/
def P8403577674605797745.Spec : Prop :=
  ∀ n, P8403577674605797745.a n = A104797 (n + 1)

end A104797

/-! ## A104797.P12200527997924203139

`A104582(n+1)+T(n-1,k)` with `a(0)=1`
-/

namespace A104797.P12200527997924203139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A104582 (n + 1) + SequenceMachineLib.triUp a n

end

end A104797.P12200527997924203139

namespace A104797

/-- `A104582(n+1)+T(n-1,k)` -/
def P12200527997924203139.Spec : Prop :=
  ∀ n, P12200527997924203139.a n = A104797 (n + 1)

end A104797

/-! ## A104797.P15800906456146998307

`A001924(row(n)-col(n)+1)`
-/

namespace A104797.P15800906456146998307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1).toNat

end

end A104797.P15800906456146998307

namespace A104797

/-- `A001924(row(n)-col(n)+1)` -/
def P15800906456146998307.Spec : Prop :=
  ∀ n, P15800906456146998307.a n = A104797 (n + 1)

end A104797

/-! ## A104797.P13034582370295464421

`A004736(n+1)+T(n-1,k)+T(n-1,k+1)` with `a(0)=1`
-/

namespace A104797.P13034582370295464421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004736 (n + 1) + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpRight a n)

end

end A104797.P13034582370295464421

namespace A104797

/-- `A004736(n+1)+T(n-1,k)+T(n-1,k+1)` -/
def P13034582370295464421.Spec : Prop :=
  ∀ n, P13034582370295464421.a n = A104797 (n + 1)

end A104797

/-! ## A104797.P9508011638054827405

`A065220(C(comp[∑[n]]-n, 2)-n+4)+1`
-/

namespace A104797.P9508011638054827405
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065220 ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ) + 4).toNat + 1

end

end A104797.P9508011638054827405

namespace A104797

/-- `A065220(C(comp[∑[n]]-n, 2)-n+4)+1` -/
def P9508011638054827405.Spec : Prop :=
  ∀ n, P9508011638054827405.a n = A104797 (n + 1)

end A104797

/-! ## A104797.P17346470508552501327

`∑{d}[A130321(n), A232560(#)]`
-/

namespace A104797.P17346470508552501327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A232560 d

end

end A104797.P17346470508552501327

namespace A104797

/-- `∑{d}[A130321(n), A232560(#)]` -/
def P17346470508552501327.Spec : Prop :=
  ∀ n, P17346470508552501327.a n = A104797 (n + 1)

end A104797

/-!
# A104798: Triangle T(n,k) = k*[Fib(n-k+3) - 1], read by rows.

The programs for A104798, the canonical program `A104798.P13771316982581450947` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A104798 has offset 2).

The definition of A104798 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(col(n)+1)*(A000045(row(n)+1-(col(n)+1)+3)-1)` (program `A104798.P13771316982581450947`, by `A104798.P13771316982581450947.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A104798.P13771316982581450947

`(col(n)+1)*(A000045(row(n)+1-(col(n)+1)+3)-1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A104798

/-- `(col(n)+1)*(A000045(row(n)+1-(col(n)+1)+3)-1)` -/
def P13771316982581450947.Spec : Prop :=
  ∀ n, P13771316982581450947.a n = A104798 (n + 2)

theorem P13771316982581450947.correct : P13771316982581450947.Spec := by
  intro n
  simp only [A104798, Nat.add_sub_cancel]

end A104798

/-! ## A104798.P4281879964676866427

`1+T(n-1,k)+col(n)+T(n-2,k)` with `a(0)=1`
-/

namespace A104798.P4281879964676866427
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  1 + (SequenceMachineLib.triUp a n + SequenceMachineLib.triCol n) + SequenceMachineLib.triUp2 a n

end

end A104798.P4281879964676866427

namespace A104798

/-- `1+T(n-1,k)+col(n)+T(n-2,k)` -/
def P4281879964676866427.Spec : Prop :=
  ∀ n, (P4281879964676866427.a n : ℤ) = A104798 (n + 2)

end A104798

/-! ## A104798.P16422501785584185553

`T(n-1,k-1)+T(n-1,k)+T(n-1,k+1)+1-(T(n-2,k-1)+T(n-2,k))` with `a(0)=1`
-/

namespace A104798.P16422501785584185553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + SequenceMachineLib.triUpRight a n + 1 - (SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp2 a n)

end

end A104798.P16422501785584185553

namespace A104798

/-- `T(n-1,k-1)+T(n-1,k)+T(n-1,k+1)+1-(T(n-2,k-1)+T(n-2,k))` -/
def P16422501785584185553.Spec : Prop :=
  ∀ n, P16422501785584185553.a n = A104798 (n + 2)

end A104798

/-! ## A104798.P17281873977207036861

`T(n-2,k)+T(n,k-1)+T(n-1,k)+1-(T(n-2,k-1)+T(n-1,k-1))` with `a(0)=1`
-/

namespace A104798.P17281873977207036861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2 a n + SequenceMachineLib.triLeft a n + SequenceMachineLib.triUp a n + 1 - (SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUpLeft a n)

end

end A104798.P17281873977207036861

namespace A104798

/-- `T(n-2,k)+T(n,k-1)+T(n-1,k)+1-(T(n-2,k-1)+T(n-1,k-1))` -/
def P17281873977207036861.Spec : Prop :=
  ∀ n, P17281873977207036861.a n = A104798 (n + 2)

end A104798

/-! ## A104798.P16502743748058028829

`n+1-(C(row(n)+1, 2)-T(n-2,k)-T(n-1,k))` with `a(0)=1`
-/

namespace A104798.P16502743748058028829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) - ((Nat.choose (SequenceMachineLib.triRow n + 1) 2 : ℤ) - SequenceMachineLib.triUp2 a n - SequenceMachineLib.triUp a n)

end

end A104798.P16502743748058028829

namespace A104798

/-- `n+1-(C(row(n)+1, 2)-T(n-2,k)-T(n-1,k))` -/
def P16502743748058028829.Spec : Prop :=
  ∀ n, P16502743748058028829.a n = A104798 (n + 2)

end A104798

/-! ## A104798.P13867303053883953346

`T(row(n)-2, col(n))+T(n-1,k)+col(n)+1` with `a(0)=1`
-/

namespace A104798.P13867303053883953346
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triUp a n + SequenceMachineLib.triCol n + 1

end

end A104798.P13867303053883953346

namespace A104798

/-- `T(row(n)-2, col(n))+T(n-1,k)+col(n)+1` -/
def P13867303053883953346.Spec : Prop :=
  ∀ n, (P13867303053883953346.a n : ℤ) = A104798 (n + 2)

end A104798

/-! ## A104798.P8790869070446692814

`A002260(n+1)*A104582(n+1)`
-/

namespace A104798.P8790869070446692814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A104582 (n + 1)

end

end A104798.P8790869070446692814

namespace A104798

/-- `A002260(n+1)*A104582(n+1)` -/
def P8790869070446692814.Spec : Prop :=
  ∀ n, P8790869070446692814.a n = A104798 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P8790869070446692814.correct : P8790869070446692814.Spec := by
  intro n
  simp only [A104798, Nat.add_sub_cancel, A104798.P8790869070446692814.a, A104798.P13771316982581450947.a, A000045, A000045.P11838749114346432762.a, A002260, A002260.P9170571874073898642.a, A104582, A104582.P5578058139195830800.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A104798

/-! ## A104798.P8954830224368141451

`(A002262(n)+1)*A104582(n+1)`
-/

namespace A104798.P8954830224368141451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A104582 (n + 1)

end

end A104798.P8954830224368141451

namespace A104798

/-- `(A002262(n)+1)*A104582(n+1)` -/
def P8954830224368141451.Spec : Prop :=
  ∀ n, P8954830224368141451.a n = A104798 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P8954830224368141451.correct : P8954830224368141451.Spec := by
  intro n
  simp only [A104798, Nat.add_sub_cancel, A104798.P8954830224368141451.a, A104798.P13771316982581450947.a, A000045, A000045.P11838749114346432762.a, A002262, A002262.P17823619022233514403.a, A104582, A104582.P5578058139195830800.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A104798

/-! ## A104798.P9222704058136514030

`abs(A104582(n+1)*A140756(n+1))`
-/

namespace A104798.P9222704058136514030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A104582 (n + 1) * A140756 (n + 1)|

end

end A104798.P9222704058136514030

namespace A104798

/-- `abs(A104582(n+1)*A140756(n+1))` -/
def P9222704058136514030.Spec : Prop :=
  ∀ n, P9222704058136514030.a n = A104798 (n + 2)

end A104798

/-! ## A104798.P8033808193817542629

`sqrt(A133819(n+1))*A104582(n+1)`
-/

namespace A104798.P8033808193817542629
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A133819 (n + 1) : ℝ) * (A104582 (n + 1) : ℝ)

end

end A104798.P8033808193817542629

namespace A104798

/-- `sqrt(A133819(n+1))*A104582(n+1)` -/
def P8033808193817542629.Spec : Prop :=
  ∀ n, P8033808193817542629.a n = (A104798 (n + 2) : ℝ)

end A104798

/-! ## A104798.P5299224129700347734

`(A132118(n+1)-n)*A104582(n+1)`
-/

namespace A104798.P5299224129700347734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A132118 (n + 1) - (n : ℤ)) * A104582 (n + 1)

end

end A104798.P5299224129700347734

namespace A104798

/-- `(A132118(n+1)-n)*A104582(n+1)` -/
def P5299224129700347734.Spec : Prop :=
  ∀ n, P5299224129700347734.a n = A104798 (n + 2)

end A104798

/-! ## A104798.P8569101372856453167

`(A001911(A025581(n))+1)*A002260(n+1)`
-/

namespace A104798.P8569101372856453167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001911 (A025581 n).toNat + 1) * A002260 (n + 1)

end

end A104798.P8569101372856453167

namespace A104798

/-- `(A001911(A025581(n))+1)*A002260(n+1)` -/
def P8569101372856453167.Spec : Prop :=
  ∀ n, P8569101372856453167.a n = A104798 (n + 2)

end A104798

/-! ## A104798.P1895021123451205480

`A104582(n+1)*A349520(Δ[n²])`
-/

namespace A104798.P1895021123451205480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104582 (n + 1) * A349520 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A104798.P1895021123451205480

namespace A104798

/-- `A104582(n+1)*A349520(Δ[n²])` -/
def P1895021123451205480.Spec : Prop :=
  ∀ n, P1895021123451205480.a n = A104798 (n + 2)

end A104798

/-! ## A104798.P13234965494053186424

`A097285(2*n+1)*A104582(n+1)`
-/

namespace A104798.P13234965494053186424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097285 (2 * n + 1) * A104582 (n + 1)

end

end A104798.P13234965494053186424

namespace A104798

/-- `A097285(2*n+1)*A104582(n+1)` -/
def P13234965494053186424.Spec : Prop :=
  ∀ n, P13234965494053186424.a n = A104798 (n + 2)

end A104798

/-! ## A104798.P8212253746637138960

`A000005(A059268(n))*A104582(n+1)`
-/

namespace A104798.P8212253746637138960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A059268 n).toNat * A104582 (n + 1)

end

end A104798.P8212253746637138960

namespace A104798

/-- `A000005(A059268(n))*A104582(n+1)` -/
def P8212253746637138960.Spec : Prop :=
  ∀ n, P8212253746637138960.a n = A104798 (n + 2)

end A104798

