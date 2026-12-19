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
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C049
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
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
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
import Seq.Opaque.C023
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A288900: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 525", based on the 5-celled von Neumann neighborhood.

The programs for A288900, there is no canonical definition to state claims against.
-/

/-! ## A288900.P15409237080601554724

`A007088(A288902(n))`
-/

namespace A288900.P15409237080601554724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288902 n).toNat

end

end A288900.P15409237080601554724

/-! ## A288900.P8173041415865705352

`A305989(A288901(n))`
-/

namespace A288900.P8173041415865705352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A288901 n).toNat

end

end A288900.P8173041415865705352

/-! ## A288900.P8400192044269563182

`A185544(2*A288902(n))`
-/

namespace A288900.P8400192044269563182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288902 n).toNat

end

end A288900.P8400192044269563182

/-!
# A288901: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 525", based on the 5-celled von Neumann neighborhood.

The programs for A288901, there is no canonical definition to state claims against.
-/

/-! ## A288901.P8178557847635025601

`A288831(n)+A256269(A081264(n+1))`
-/

namespace A288901.P8178557847635025601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288831 n + A256269 (A081264 (n + 1)).toNat

end

end A288901.P8178557847635025601

/-!
# A288902: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 525", based on the 5-celled von Neumann neighborhood.

The programs for A288902, there is no canonical definition to state claims against.
-/

/-! ## A288902.P11094021229068498176

`A325401(A288901(n))`
-/

namespace A288902.P11094021229068498176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 (A288901 n).toNat

end

end A288902.P11094021229068498176

/-! ## A288902.P17553670165850906695

`A030101(A288901(n))`
-/

namespace A288902.P17553670165850906695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (A288901 n).toNat

end

end A288902.P17553670165850906695

/-!
# A288903: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 529", based on the 5-celled von Neumann neighborhood.

The programs for A288903, there is no canonical definition to state claims against.
-/

/-! ## A288903.P12885183953968209322

`abs(A288503(n)-A287468(A004277(n)))`
-/

namespace A288903.P12885183953968209322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A288503 n - A287468 (A004277 n).toNat|

end

end A288903.P12885183953968209322

/-! ## A288903.P16712654316609616873

`A283372(n)+A282305(n)-A288503(n)`
-/

namespace A288903.P16712654316609616873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283372 n + A282305 n - A288503 n

end

end A288903.P16712654316609616873

/-! ## A288903.P2287322310096603782

`A289038(n)+A288050(n)-A288503(n)`
-/

namespace A288903.P2287322310096603782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289038 n + A288050 n - A288503 n

end

end A288903.P2287322310096603782

/-! ## A288903.P14965482700391975823

`A289407(n)+A288013(n)-A288503(n)`
-/

namespace A288903.P14965482700391975823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289407 n + A288013 n - A288503 n

end

end A288903.P14965482700391975823

/-! ## A288903.P15670823010882897624

`A288809(n)+A288805(n)-A288503(n)`
-/

namespace A288903.P15670823010882897624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288809 n + A288805 n - A288503 n

end

end A288903.P15670823010882897624

/-! ## A288903.P4203385264046828571

`A289375(n)+A288435(n)-A288503(n)`
-/

namespace A288903.P4203385264046828571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289375 n + A288435 n - A288503 n

end

end A288903.P4203385264046828571

/-! ## A288903.P17945208680115166497

`A289376(n)+A288436(n)-A288503(n)`
-/

namespace A288903.P17945208680115166497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289376 n + A288436 n - A288503 n

end

end A288903.P17945208680115166497

/-! ## A288903.P1271958510518228704

`A289770(n)+A288042(n)-A288503(n)`
-/

namespace A288903.P1271958510518228704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289770 n + A288042 n - A288503 n

end

end A288903.P1271958510518228704

/-! ## A288903.P989029082864376266

`A289527(n)+A288300(n)-A288503(n)`
-/

namespace A288903.P989029082864376266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289527 n + A288300 n - A288503 n

end

end A288903.P989029082864376266

/-! ## A288903.P5835216379962807526

`A289937(n)+A288121(n)-A288503(n)`
-/

namespace A288903.P5835216379962807526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289937 n + A288121 n - A288503 n

end

end A288903.P5835216379962807526

/-! ## A288903.P12874965745288217365

`A289577(n)+A288494(n)-A288503(n)`
-/

namespace A288903.P12874965745288217365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289577 n + A288494 n - A288503 n

end

end A288903.P12874965745288217365

/-! ## A288903.P5618013351409664542

`A289461(n)+A288764(n)-A288503(n)`
-/

namespace A288903.P5618013351409664542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289461 n + A288764 n - A288503 n

end

end A288903.P5618013351409664542

/-! ## A288903.P13635578169646913442

`A289964(n)+A288394(n)-A288503(n)`
-/

namespace A288903.P13635578169646913442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289964 n + A288394 n - A288503 n

end

end A288903.P13635578169646913442

/-! ## A288903.P6992647488823395438

`A000042(n+1)+A057428(n)*A288503(n)`
-/

namespace A288903.P6992647488823395438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) + A057428 n * A288503 n

end

end A288903.P6992647488823395438

/-! ## A288903.P11369880300777994969

`A000042(n+1)*A054977(n)-A288503(n)`
-/

namespace A288903.P11369880300777994969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) * A054977 n - A288503 n

end

end A288903.P11369880300777994969

/-! ## A288903.P6611960565926168810

`A010051(3*(n+1))+A000042(n+1)-A288503(n)`
-/

namespace A288903.P6611960565926168810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (3 * (n + 1)) + A000042 (n + 1) - A288503 n

end

end A288903.P6611960565926168810

/-!
# A288904: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 529", based on the 5-celled von Neumann neighborhood.

The programs for A288904, there is no canonical definition to state claims against.
-/

/-! ## A288904.P6148831715350251510

`A288050(n)-(A288504(n)-A289038(n))`
-/

namespace A288904.P6148831715350251510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288050 n - (A288504 n - A289038 n)

end

end A288904.P6148831715350251510

/-! ## A288904.P5080704165621333109

`A288643(n)-(A288504(n)-A289930(n))`
-/

namespace A288904.P5080704165621333109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288643 n - (A288504 n - A289930 n)

end

end A288904.P5080704165621333109

/-! ## A288904.P7473110694809350587

`A289930(n)+A007088(A288645(n))-A288504(n)`
-/

namespace A288904.P7473110694809350587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289930 n + A007088 (A288645 n).toNat - A288504 n

end

end A288904.P7473110694809350587

/-! ## A288904.P12075515786906339689

`A288050(n)-(A007088(A288506(n))-A289038(n))`
-/

namespace A288904.P12075515786906339689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288050 n - (A007088 (A288506 n).toNat - A289038 n)

end

end A288904.P12075515786906339689

/-! ## A288904.P8349076190164484294

`A288643(n)-(A007088(A288506(n))-A289930(n))`
-/

namespace A288904.P8349076190164484294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288643 n - (A007088 (A288506 n).toNat - A289930 n)

end

end A288904.P8349076190164484294

/-!
# A288905: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 529", based on the 5-celled von Neumann neighborhood.

The programs for A288905, there is no canonical definition to state claims against.
-/

/-! ## A288905.P16465278745046578824

`A095121(n)+1-A288505(n)`
-/

namespace A288905.P16465278745046578824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n + (1 - A288505 n)

end

end A288905.P16465278745046578824

/-! ## A288905.P12252470318918847604

`xor(record[A324821(1+n)], A288505(n))`
-/

namespace A288905.P12252470318918847604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324821 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A288505 n)

end

end A288905.P12252470318918847604

/-! ## A288905.P6281628801902271371

`A052955(A004277(n))-A288505(n)`
-/

namespace A288905.P6281628801902271371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A004277 n).toNat - A288505 n

end

end A288905.P6281628801902271371

/-! ## A288905.P13545368955868520320

`A288052(n)+A289040(n)-A288505(n)`
-/

namespace A288905.P13545368955868520320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288052 n + (A289040 n - A288505 n)

end

end A288905.P13545368955868520320

/-! ## A288905.P3175287570725001001

`A288053(n)+A289041(n)-A288505(n)`
-/

namespace A288905.P3175287570725001001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288053 n + (A289041 n - A288505 n)

end

end A288905.P3175287570725001001

/-! ## A288905.P4470902074987817581

`A288897(n)+A288338(n)-A288505(n)`
-/

namespace A288905.P4470902074987817581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288897 n + A288338 n - A288505 n

end

end A288905.P4470902074987817581

/-! ## A288905.P4493263903109204413

`A288506(n)+A288906(n)-A288505(n)`
-/

namespace A288905.P4493263903109204413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288506 n + (A288906 n - A288505 n)

end

end A288905.P4493263903109204413

/-!
# A288906: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 529", based on the 5-celled von Neumann neighborhood.

The programs for A288906, there is no canonical definition to state claims against.
-/

/-! ## A288906.P7902296693605367754

`A095121(n)+1-A288506(n)`
-/

namespace A288906.P7902296693605367754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n + (1 - A288506 n)

end

end A288906.P7902296693605367754

/-! ## A288906.P944699161250697221

`xor(record[A324713(n+1)], A288506(n))`
-/

namespace A288906.P944699161250697221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324713 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A288506 n)

end

end A288906.P944699161250697221

/-! ## A288906.P4575198090043083657

`xor(record[A324821(1+n)], A288506(n))`
-/

namespace A288906.P4575198090043083657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324821 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A288506 n)

end

end A288906.P4575198090043083657

/-! ## A288906.P14926435346230745178

`A052955(A004277(n))-A288506(n)`
-/

namespace A288906.P14926435346230745178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A004277 n).toNat - A288506 n

end

end A288906.P14926435346230745178

/-! ## A288906.P14798986968985162082

`A288052(n)+A289040(n)-A288506(n)`
-/

namespace A288906.P14798986968985162082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288052 n + (A289040 n - A288506 n)

end

end A288906.P14798986968985162082

/-! ## A288906.P537656370552616170

`A288053(n)+A289041(n)-A288506(n)`
-/

namespace A288906.P537656370552616170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288053 n + (A289041 n - A288506 n)

end

end A288906.P537656370552616170

/-! ## A288906.P6418703646252625239

`A288898(n)+A288339(n)-A288506(n)`
-/

namespace A288906.P6418703646252625239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288898 n + A288339 n - A288506 n

end

end A288906.P6418703646252625239

/-! ## A288906.P4671599653410674002

`A288505(n)+A288905(n)-A288506(n)`
-/

namespace A288906.P4671599653410674002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288505 n + (A288905 n - A288506 n)

end

end A288906.P4671599653410674002

/-! ## A288906.P1764946578462711479

`A127330(A000124(n))-A288506(n)`
-/

namespace A288906.P1764946578462711479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127330 (A000124 n).toNat - A288506 n

end

end A288906.P1764946578462711479

/-!
# A288907: Primes p whose distance from the next prime and from the previous prime is less than log(p).

The programs for A288907, there is no canonical definition to state claims against.
-/

/-! ## A288907.P5606071287821189863

`∩[A098414(n+1), A173829(n+1)]`
-/

namespace A288907.P5606071287821189863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098414 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173829 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288907.P5606071287821189863

/-! ## A288907.P9685517814907557869

`∩[A173829(n+1), A098414(A020705(n))]`
-/

namespace A288907.P9685517814907557869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173829 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098414 (A020705 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288907.P9685517814907557869

/-! ## A288907.P6888857328121259000

`A098414(A062399(n)+8)`
-/

namespace A288907.P6888857328121259000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098414 (A062399 n + 8).toNat

end

end A288907.P6888857328121259000

/-! ## A288907.P16413139564974153769

`∩[A073523(n+1), A098414(n+1)]`
-/

namespace A288907.P16413139564974153769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073523 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098414 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288907.P16413139564974153769

/-!
# A288910: Number of permutations p of [n] such that 0p has a nonincreasing up-jump sequence and also has a nonincreasing down-jump sequence.

The programs for A288910, there is no canonical definition to state claims against.
-/

/-! ## A288910.P7774509179855653655

`A286610(A109317(n+1))`
-/

namespace A288910.P7774509179855653655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286610 (A109317 (n + 1)).toNat

end

end A288910.P7774509179855653655

/-! ## A288910.P3076879971896291559

`A008647(4*A045906(n))`
-/

namespace A288910.P3076879971896291559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008647 (4 * A045906 n).toNat

end

end A288910.P3076879971896291559

/-! ## A288910.P11147927646021053481

`A008618(6*A045906(n))`
-/

namespace A288910.P11147927646021053481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 (6 * A045906 n).toNat

end

end A288910.P11147927646021053481

/-!
# A288911: Number of permutations p of [n] such that 0p has a nonincreasing up-jump sequence.

The programs for A288911, there is no canonical definition to state claims against.
-/

/-! ## A288911.P7937068014073528186

`A024417(A294384(n)-floor(sqrt(n)))`
-/

namespace A288911.P7937068014073528186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A294384 n - (Nat.sqrt n : ℤ)).toNat

end

end A288911.P7937068014073528186

/-! ## A288911.P12805377518594848011

`A127757(A062569(n))+A080405(n)`
-/

namespace A288911.P12805377518594848011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127757 (A062569 n).toNat + A080405 n

end

end A288911.P12805377518594848011

/-! ## A288911.P6054119797204173941

`A187184(A068764(n)+A055998(n))`
-/

namespace A288911.P6054119797204173941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187184 (A068764 n + A055998 n).toNat

end

end A288911.P6054119797204173941

/-!
# A288912: Number of permutations p of [n] such that 0p has a nonincreasing down-jump sequence.

The programs for A288912, there is no canonical definition to state claims against.
-/

/-! ## A288912.P7246743970171740309

`A127757(A144038(n)+A000255(n))`
-/

namespace A288912.P7246743970171740309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127757 (A144038 n + A000255 n).toNat

end

end A288912.P7246743970171740309

/-! ## A288912.P2505585455888607618

`A381718(n)+A294265(A001970(n))`
-/

namespace A288912.P2505585455888607618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381718 n + A294265 (A001970 n).toNat

end

end A288912.P2505585455888607618

/-! ## A288912.P14686290230859061949

`A000142(n)-A049639(A000699(n))`
-/

namespace A288912.P14686290230859061949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A049639 (A000699 n).toNat

end

end A288912.P14686290230859061949

/-!
# A288913: a(n) = Lucas(4*n + 3).

The programs for A288913, the canonical program `A288913.P14968980618822799758` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288913 has offset 0).

The definition of A288913 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000032(4*n+3)` (program `A288913.P14968980618822799758`, by `A288913.P14968980618822799758.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288913.P6917850989739780654

`ogf((4+x)/(1-7x+x^2))`
-/

namespace A288913.P6917850989739780654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 1] [1, -7, 1] n

end

end A288913.P6917850989739780654

namespace A288913

/-- `ogf((4+x)/(1-7x+x^2))` -/
def P6917850989739780654.Spec : Prop :=
  ∀ n, P6917850989739780654.a n = A288913 n

end A288913

/-! ## A288913.P7162697632289570752

`7*a(n-1)-a(n-2)` with `a(0)=4, a(1)=29`
-/

namespace A288913.P7162697632289570752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 29] fun n a =>
  7 * a (n - 1) - a (n - 2)

end

end A288913.P7162697632289570752

namespace A288913

/-- `7*a(n-1)-a(n-2)` -/
def P7162697632289570752.Spec : Prop :=
  ∀ n, P7162697632289570752.a n = A288913 n

end A288913

/-! ## A288913.P17109931989310720537

`A002878(2*n+1)`
-/

namespace A288913.P17109931989310720537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002878 (2 * n + 1)

end

end A288913.P17109931989310720537

namespace A288913

/-- `A002878(2*n+1)` -/
def P17109931989310720537.Spec : Prop :=
  ∀ n, P17109931989310720537.a n = A288913 n

end A288913

/-! ## A288913.P18411249778513983981

`A093960(2*n+3)`
-/

namespace A288913.P18411249778513983981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093960 (2 * n + 3)

end

end A288913.P18411249778513983981

namespace A288913

/-- `A093960(2*n+3)` -/
def P18411249778513983981.Spec : Prop :=
  ∀ n, P18411249778513983981.a n = A288913 n

end A288913

/-! ## A288913.P14968980618822799758

`A000032(4*n+3)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288913

/-- `A000032(4*n+3)` -/
def P14968980618822799758.Spec : Prop :=
  ∀ n, P14968980618822799758.a n = A288913 n

theorem P14968980618822799758.correct : P14968980618822799758.Spec := by
  intro n
  simp only [A288913]

end A288913

/-! ## A288913.P8299225664085871515

`A001350(4*n+3)`
-/

namespace A288913.P8299225664085871515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001350 (4 * n + 3)

end

end A288913.P8299225664085871515

namespace A288913

/-- `A001350(4*n+3)` -/
def P8299225664085871515.Spec : Prop :=
  ∀ n, P8299225664085871515.a n = A288913 n

end A288913

/-! ## A288913.P14223656556085874289

`A068397(4*n+3)`
-/

namespace A288913.P14223656556085874289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068397 (4 * n + 3)

end

end A288913.P14223656556085874289

namespace A288913

/-- `A068397(4*n+3)` -/
def P14223656556085874289.Spec : Prop :=
  ∀ n, P14223656556085874289.a n = A288913 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14223656556085874289.correct : P14223656556085874289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288913] [A288913.P14223656556085874289.a, A288913.P14968980618822799758.a] [A000032, A000032.P8352177345629330861.a, A068397, A068397.P9956232515537904965.a]

end A288913

/-! ## A288913.P7484969575446495924

`5*A081016(n)-1`
-/

namespace A288913.P7484969575446495924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A081016 n - 1

end

end A288913.P7484969575446495924

namespace A288913

/-- `5*A081016(n)-1` -/
def P7484969575446495924.Spec : Prop :=
  ∀ n, P7484969575446495924.a n = A288913 n

end A288913

/-! ## A288913.P5012470216247172085

`5*A003482(n)+4`
-/

namespace A288913.P5012470216247172085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A003482 n + 4

end

end A288913.P5012470216247172085

namespace A288913

/-- `5*A003482(n)+4` -/
def P5012470216247172085.Spec : Prop :=
  ∀ n, P5012470216247172085.a n = A288913 n

end A288913

/-! ## A288913.P6995342748498473104

`4*A004187(n+1)+A004187(n)`
-/

namespace A288913.P6995342748498473104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A004187 (n + 1) + A004187 n

end

end A288913.P6995342748498473104

namespace A288913

/-- `4*A004187(n+1)+A004187(n)` -/
def P6995342748498473104.Spec : Prop :=
  ∀ n, P6995342748498473104.a n = A288913 n

end A288913

/-! ## A288913.P14585776178270459691

`A000045(4*n+4)+A000045(4*n+2)`
-/

namespace A288913.P14585776178270459691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (4 * n + 4) + A000045 (4 * n + 2)

end

end A288913.P14585776178270459691

namespace A288913

/-- `A000045(4*n+4)+A000045(4*n+2)` -/
def P14585776178270459691.Spec : Prop :=
  ∀ n, P14585776178270459691.a n = A288913 n

end A288913

/-! ## A288913.P9145136825825856425

`Δ[A033889(n)]`
-/

namespace A288913.P9145136825825856425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033889 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288913.P9145136825825856425

namespace A288913

/-- `Δ[A033889(n)]` -/
def P9145136825825856425.Spec : Prop :=
  ∀ n, P9145136825825856425.a n = A288913 n

end A288913

/-! ## A288913.P11790448019038517716

`Δ[A081003(n)]`
-/

namespace A288913.P11790448019038517716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081003 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288913.P11790448019038517716

namespace A288913

/-- `Δ[A081003(n)]` -/
def P11790448019038517716.Spec : Prop :=
  ∀ n, P11790448019038517716.a n = A288913 n

end A288913

/-! ## A288913.P7294064013062744820

`Δ[A081007(n)]`
-/

namespace A288913.P7294064013062744820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288913.P7294064013062744820

namespace A288913

/-- `Δ[A081007(n)]` -/
def P7294064013062744820.Spec : Prop :=
  ∀ n, P7294064013062744820.a n = A288913 n

end A288913

/-! ## A288913.P18098053316576963759

`Δ[A081010(n)]`
-/

namespace A288913.P18098053316576963759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081010 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288913.P18098053316576963759

namespace A288913

/-- `Δ[A081010(n)]` -/
def P18098053316576963759.Spec : Prop :=
  ∀ n, P18098053316576963759.a n = A288913 n

end A288913

/-! ## A288913.P10646268394348716376

`A081019(n)+1`
-/

namespace A288913.P10646268394348716376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081019 n + 1

end

end A288913.P10646268394348716376

namespace A288913

/-- `A081019(n)+1` -/
def P10646268394348716376.Spec : Prop :=
  ∀ n, P10646268394348716376.a n = A288913 n

/-- Found by the tactic `unfold_references`. -/
theorem P10646268394348716376.correct : P10646268394348716376.Spec := by
  intro n
  simp only [A288913, Nat.add_sub_cancel, A288913.P10646268394348716376.a, A288913.P14968980618822799758.a, A000032, A000032.P8352177345629330861.a, A081019, A081019.P4900191757618021635.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288913

/-! ## A288913.P7378339904708476481

`A081015(n)-1`
-/

namespace A288913.P7378339904708476481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081015 n - 1

end

end A288913.P7378339904708476481

namespace A288913

/-- `A081015(n)-1` -/
def P7378339904708476481.Spec : Prop :=
  ∀ n, P7378339904708476481.a n = A288913 n

/-- Found by the tactic `unfold_references`. -/
theorem P7378339904708476481.correct : P7378339904708476481.Spec := by
  intro n
  simp only [A288913, Nat.add_sub_cancel, A288913.P7378339904708476481.a, A288913.P14968980618822799758.a, A000032, A000032.P8352177345629330861.a, A081015, A081015.P16900018605931861386.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288913

/-! ## A288913.P7681477472984533901

`Δ[record[A099496(n)]]`
-/

namespace A288913.P7681477472984533901
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099496 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288913.P7681477472984533901

namespace A288913

/-- `Δ[record[A099496(n)]]` -/
def P7681477472984533901.Spec : Prop :=
  ∀ n, P7681477472984533901.a n = A288913 n

end A288913

/-! ## A288913.P4901109809662639943

`Δ[record[A178115(n)]]`
-/

namespace A288913.P4901109809662639943
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178115 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288913.P4901109809662639943

namespace A288913

/-- `Δ[record[A178115(n)]]` -/
def P4901109809662639943.Spec : Prop :=
  ∀ n, P4901109809662639943.a n = A288913 n

end A288913

/-!
# A288914: a(1) = 2; a(n) = a(floor(n/a(n-1))) + 1 for n > 1.

The programs for A288914, the canonical program `A288914.P16824935834943916743` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288914 has offset 1).

The definition of A288914 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(floor((n+1)/a(n-1))-1)+1` (program `A288914.P16824935834943916743`, by `A288914.P16824935834943916743.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288914.P16824935834943916743

`a(floor((n+1)/a(n-1))-1)+1` with `a(0)=2`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288914

/-- `a(floor((n+1)/a(n-1))-1)+1` -/
def P16824935834943916743.Spec : Prop :=
  ∀ n, (P16824935834943916743.a n : ℤ) = A288914 (n + 1)

theorem P16824935834943916743.correct : P16824935834943916743.Spec := by
  intro n
  simp only [A288914, Nat.add_sub_cancel]

end A288914

/-! ## A288914.P7073708604106480209

`a(ceil((n+2)/a(n-1))-2)+1` with `a(0)=2`
-/

namespace A288914.P7073708604106480209
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (⌈(n + 2 : ℚ) / (a (n - 1) : ℚ)⌉ - 2).toNat + 1

end

end A288914.P7073708604106480209

namespace A288914

/-- `a(ceil((n+2)/a(n-1))-2)+1` -/
def P7073708604106480209.Spec : Prop :=
  ∀ n, (P7073708604106480209.a n : ℤ) = A288914 (n + 1)

end A288914

/-! ## A288914.P5403918327884910950

`a(A023443(floor((n+1)/a(n-1))))+1` with `a(0)=2`
-/

namespace A288914.P5403918327884910950
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (A023443 ⌊(n + 1 : ℚ) / (a (n - 1) : ℚ)⌋.toNat).toNat + 1

end

end A288914.P5403918327884910950

namespace A288914

/-- `a(A023443(floor((n+1)/a(n-1))))+1` -/
def P5403918327884910950.Spec : Prop :=
  ∀ n, (P5403918327884910950.a n : ℤ) = A288914 (n + 1)

end A288914

/-! ## A288914.P9488276963657315954

`A275010(a(floor((n+1)/a(n-1))-1))` with `a(0)=2`
-/

namespace A288914.P9488276963657315954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A275010 (a (⌊(n + 1 : ℚ) / (a (n - 1) : ℚ)⌋ - 1).toNat).toNat

end

end A288914.P9488276963657315954

namespace A288914

/-- `A275010(a(floor((n+1)/a(n-1))-1))` -/
def P9488276963657315954.Spec : Prop :=
  ∀ n, P9488276963657315954.a n = A288914 (n + 1)

end A288914

/-!
# A288915: Run lengths in A039704.

The programs for A288915, the canonical program `A288915.P17477177874724802117` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288915 has offset 1).

The definition of A288915 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288915.P17477177874724802117

`Δ[comp[A270190(n+1)]]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A288915

/-- `Δ[comp[A270190(n+1)]]` -/
def P17477177874724802117.Spec : Prop :=
  ∀ n, P17477177874724802117.a n = A288915 (n + 1)

theorem P17477177874724802117.correct : P17477177874724802117.Spec := by
  intro n
  simp only [A288915, Nat.add_sub_cancel]

end A288915

/-! ## A288915.P9795355211500035928

`runs[dr(A001748(n+1))]`
-/

namespace A288915.P9795355211500035928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A001748 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P9795355211500035928

namespace A288915

/-- `runs[dr(A001748(n+1))]` -/
def P9795355211500035928.Spec : Prop :=
  ∀ n, (P9795355211500035928.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P11060442057106960144

`runs[A001749(n+1)%3]`
-/

namespace A288915.P11060442057106960144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001749 (n + 1)) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P11060442057106960144

namespace A288915

/-- `runs[A001749(n+1)%3]` -/
def P11060442057106960144.Spec : Prop :=
  ∀ n, (P11060442057106960144.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P15345947021843062144

`runs[A039701(n+1)]`
-/

namespace A288915.P15345947021843062144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039701 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P15345947021843062144

namespace A288915

/-- `runs[A039701(n+1)]` -/
def P15345947021843062144.Spec : Prop :=
  ∀ n, (P15345947021843062144.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P15495015192691363213

`runs[A039704(n+1)]`
-/

namespace A288915.P15495015192691363213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039704 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P15495015192691363213

namespace A288915

/-- `runs[A039704(n+1)]` -/
def P15495015192691363213.Spec : Prop :=
  ∀ n, (P15495015192691363213.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P4850381823656209265

`runs[A073637(n+1)]`
-/

namespace A288915.P4850381823656209265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073637 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P4850381823656209265

namespace A288915

/-- `runs[A073637(n+1)]` -/
def P4850381823656209265.Spec : Prop :=
  ∀ n, (P4850381823656209265.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P16998873319895327033

`runs[A134323(1+n)]`
-/

namespace A288915.P16998873319895327033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134323 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P16998873319895327033

namespace A288915

/-- `runs[A134323(1+n)]` -/
def P16998873319895327033.Spec : Prop :=
  ∀ n, (P16998873319895327033.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P18194394178258049983

`runs[A179802(n+1)]`
-/

namespace A288915.P18194394178258049983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179802 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P18194394178258049983

namespace A288915

/-- `runs[A179802(n+1)]` -/
def P18194394178258049983.Spec : Prop :=
  ∀ n, (P18194394178258049983.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P15639700337358951836

`runs[dr(A030078(n+1))]`
-/

namespace A288915.P15639700337358951836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A030078 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P15639700337358951836

namespace A288915

/-- `runs[dr(A030078(n+1))]` -/
def P15639700337358951836.Spec : Prop :=
  ∀ n, (P15639700337358951836.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P15517855979184655503

`runs[dr(A063534(n+1))]`
-/

namespace A288915.P15517855979184655503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A063534 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P15517855979184655503

namespace A288915

/-- `runs[dr(A063534(n+1))]` -/
def P15517855979184655503.Spec : Prop :=
  ∀ n, (P15517855979184655503.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P16169074031078694855

`runs[dr(A110496(n+1))]`
-/

namespace A288915.P16169074031078694855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A110496 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P16169074031078694855

namespace A288915

/-- `runs[dr(A110496(n+1))]` -/
def P16169074031078694855.Spec : Prop :=
  ∀ n, (P16169074031078694855.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P4269706946464916211

`runs[dr(A129071(n+1))]`
-/

namespace A288915.P4269706946464916211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A129071 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P4269706946464916211

namespace A288915

/-- `runs[dr(A129071(n+1))]` -/
def P4269706946464916211.Spec : Prop :=
  ∀ n, (P4269706946464916211.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P14084086709798644842

`runs[dr(A129072(n+1))]`
-/

namespace A288915.P14084086709798644842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A129072 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P14084086709798644842

namespace A288915

/-- `runs[dr(A129072(n+1))]` -/
def P14084086709798644842.Spec : Prop :=
  ∀ n, (P14084086709798644842.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P4009563627824181924

`runs[dr(A129075(n+1))]`
-/

namespace A288915.P4009563627824181924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A129075 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P4009563627824181924

namespace A288915

/-- `runs[dr(A129075(n+1))]` -/
def P4009563627824181924.Spec : Prop :=
  ∀ n, (P4009563627824181924.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P1487013681345584888

`runs[dr(A131993(n+1))]`
-/

namespace A288915.P1487013681345584888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A131993 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P1487013681345584888

namespace A288915

/-- `runs[dr(A131993(n+1))]` -/
def P1487013681345584888.Spec : Prop :=
  ∀ n, (P1487013681345584888.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P3412240211206779073

`runs[dr(A132227(n+1))]`
-/

namespace A288915.P3412240211206779073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A132227 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P3412240211206779073

namespace A288915

/-- `runs[dr(A132227(n+1))]` -/
def P3412240211206779073.Spec : Prop :=
  ∀ n, (P3412240211206779073.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P9887958414336969240

`runs[dr(A135984(n+1))]`
-/

namespace A288915.P9887958414336969240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A135984 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P9887958414336969240

namespace A288915

/-- `runs[dr(A135984(n+1))]` -/
def P9887958414336969240.Spec : Prop :=
  ∀ n, (P9887958414336969240.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P6911827103163275490

`runs[dr(A138410(n+1))]`
-/

namespace A288915.P6911827103163275490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A138410 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P6911827103163275490

namespace A288915

/-- `runs[dr(A138410(n+1))]` -/
def P6911827103163275490.Spec : Prop :=
  ∀ n, (P6911827103163275490.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P13180252463903518381

`runs[dr(A138452(n+1))]`
-/

namespace A288915.P13180252463903518381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A138452 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P13180252463903518381

namespace A288915

/-- `runs[dr(A138452(n+1))]` -/
def P13180252463903518381.Spec : Prop :=
  ∀ n, (P13180252463903518381.a n : ℤ) = A288915 (n + 1)

end A288915

/-! ## A288915.P9282152457515071839

`runs[dr(A138636(n+1))]`
-/

namespace A288915.P9282152457515071839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A138636 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288915.P9282152457515071839

namespace A288915

/-- `runs[dr(A138636(n+1))]` -/
def P9282152457515071839.Spec : Prop :=
  ∀ n, (P9282152457515071839.a n : ℤ) = A288915 (n + 1)

end A288915

/-!
# A288918: Number of 4-cycles in the n X n king graph.

The programs for A288918, the canonical program `A288918.P766006454065653610` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288918 has offset 1).

The definition of A288918 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288918.P4845135002478524681

`ogf((3x+20x^2+x^3)/(1-3x+3x^2-x^3))`
-/

namespace A288918.P4845135002478524681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 20, 1] [1, -3, 3, -1] n

end

end A288918.P4845135002478524681

namespace A288918

/-- `ogf((3x+20x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P4845135002478524681.Spec : Prop :=
  ∀ n, P4845135002478524681.a n = A288918 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4845135002478524681.correct : P4845135002478524681.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288918, Nat.add_sub_cancel, A288918.P4845135002478524681.a, A288918.P766006454065653610.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A288918

/-! ## A288918.P766006454065653610

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=3, a(2)=29, a(3)=79`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288918

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P766006454065653610.Spec : Prop :=
  ∀ n, P766006454065653610.a n = A288918 (n + 1)

theorem P766006454065653610.correct : P766006454065653610.Spec := by
  intro n
  simp only [A288918, Nat.add_sub_cancel]

end A288918

/-! ## A288918.P10612836212113318996

`∑[a(n-1)+24]` with `a(0)=0, a(1)=3, a(2)=26`
-/

namespace A288918.P10612836212113318996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 3, 26] fun n f1 =>
  f1 (n - 1) + 24

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288918.P10612836212113318996

namespace A288918

/-- `∑[a(n-1)+24]` -/
def P10612836212113318996.Spec : Prop :=
  ∀ n, (P10612836212113318996.a n : ℤ) = A288918 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10612836212113318996.correct : P10612836212113318996.Spec := by
  sequence_tactic Tactics.keepers_merged [A288918] [A288918.P10612836212113318996.f1, A288918.P10612836212113318996.a, A288918.P766006454065653610.a] []

end A288918

/-! ## A288918.P15135175438962536713

`n*(12*n-8)-comp[2*(n+1)]`
-/

namespace A288918.P15135175438962536713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((12 * n : ℤ) - 8) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ)

end

end A288918.P15135175438962536713

namespace A288918

/-- `n*(12*n-8)-comp[2*(n+1)]` -/
def P15135175438962536713.Spec : Prop :=
  ∀ n, P15135175438962536713.a n = A288918 (n + 1)

end A288918

/-! ## A288918.P4050660260463934552

`(2*A051866(n)+1)%((4*n)²+1)`
-/

namespace A288918.P4050660260463934552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * A051866 n + 1) ((4 * n) ^ 2 + 1 : ℤ)

end

end A288918.P4050660260463934552

namespace A288918

/-- `(2*A051866(n)+1)%((4*n)²+1)` -/
def P4050660260463934552.Spec : Prop :=
  ∀ n, P4050660260463934552.a n = A288918 (n + 1)

end A288918

/-! ## A288918.P18125735044368228012

`A016755(n)%A008412(n)`
-/

namespace A288918.P18125735044368228012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016755 n) (A008412 n)

end

end A288918.P18125735044368228012

namespace A288918

/-- `A016755(n)%A008412(n)` -/
def P18125735044368228012.Spec : Prop :=
  ∀ n, P18125735044368228012.a n = A288918 (n + 1)

end A288918

/-! ## A288918.P6852057463510672856

`A010018(n)%A028993(n)`
-/

namespace A288918.P6852057463510672856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A010018 n) (A028993 n)

end

end A288918.P6852057463510672856

namespace A288918

/-- `A010018(n)%A028993(n)` -/
def P6852057463510672856.Spec : Prop :=
  ∀ n, P6852057463510672856.a n = A288918 (n + 1)

end A288918

/-! ## A288918.P303467260947253678

`A010015(n)%A161587(n)`
-/

namespace A288918.P303467260947253678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A010015 n) (A161587 n)

end

end A288918.P303467260947253678

namespace A288918

/-- `A010015(n)%A161587(n)` -/
def P303467260947253678.Spec : Prop :=
  ∀ n, P303467260947253678.a n = A288918 (n + 1)

end A288918

/-! ## A288918.P1297790878814581444

`A143698(n)%A185918(n)`
-/

namespace A288918.P1297790878814581444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A143698 n) (A185918 n)

end

end A288918.P1297790878814581444

namespace A288918

/-- `A143698(n)%A185918(n)` -/
def P1297790878814581444.Spec : Prop :=
  ∀ n, P1297790878814581444.a n = A288918 (n + 1)

end A288918

/-! ## A288918.P6110815257469952966

`A270704(n)%A158463(n)`
-/

namespace A288918.P6110815257469952966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A270704 n) (A158463 n)

end

end A288918.P6110815257469952966

namespace A288918

/-- `A270704(n)%A158463(n)` -/
def P6110815257469952966.Spec : Prop :=
  ∀ n, P6110815257469952966.a n = A288918 (n + 1)

end A288918

/-! ## A288918.P1026731410159918470

`abs(record[A006257(n)+1]-(4*A000567(n)+1))`
-/

namespace A288918.P1026731410159918470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (4 * A000567 n + 1)|

end

end A288918.P1026731410159918470

namespace A288918

/-- `abs(record[A006257(n)+1]-(4*A000567(n)+1))` -/
def P1026731410159918470.Spec : Prop :=
  ∀ n, P1026731410159918470.a n = A288918 (n + 1)

end A288918

/-! ## A288918.P15986761953702550727

`record[(1+n)*A001281(n)-n]`
-/

namespace A288918.P15986761953702550727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A001281 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288918.P15986761953702550727

namespace A288918

/-- `record[(1+n)*A001281(n)-n]` -/
def P15986761953702550727.Spec : Prop :=
  ∀ n, P15986761953702550727.a n = A288918 (n + 1)

end A288918

/-! ## A288918.P2817110574350331142

`record[A001281(n)*A014681(n)-n]`
-/

namespace A288918.P2817110574350331142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 n * A014681 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288918.P2817110574350331142

namespace A288918

/-- `record[A001281(n)*A014681(n)-n]` -/
def P2817110574350331142.Spec : Prop :=
  ∀ n, P2817110574350331142.a n = A288918 (n + 1)

end A288918

/-!
# A288919: Number of 5-cycles in the n X n king graph.

The programs for A288919, the canonical program `A288919.P6198087378553742661` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288919 has offset 1).

The definition of A288919 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288919.P1647902389374583812

`ogf((52x^2+20x^3)/(1-3x+3x^2-x^3))`
-/

namespace A288919.P1647902389374583812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 52, 20] [1, -3, 3, -1] n

end

end A288919.P1647902389374583812

namespace A288919

/-- `ogf((52x^2+20x^3)/(1-3x+3x^2-x^3))` -/
def P1647902389374583812.Spec : Prop :=
  ∀ n, P1647902389374583812.a n = A288919 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1647902389374583812.correct : P1647902389374583812.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288919, Nat.add_sub_cancel, A288919.P1647902389374583812.a, A288919.P6198087378553742661.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A288919

/-! ## A288919.P6198087378553742661

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=0, a(2)=52, a(3)=176`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288919

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P6198087378553742661.Spec : Prop :=
  ∀ n, P6198087378553742661.a n = A288919 (n + 1)

theorem P6198087378553742661.correct : P6198087378553742661.Spec := by
  intro n
  simp only [A288919, Nat.add_sub_cancel]

end A288919

/-! ## A288919.P10009289836204072598

`A153794(A004273(n))-A153794(n)`
-/

namespace A288919.P10009289836204072598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153794 (A004273 n).toNat - A153794 n

end

end A288919.P10009289836204072598

namespace A288919

/-- `A153794(A004273(n))-A153794(n)` -/
def P10009289836204072598.Spec : Prop :=
  ∀ n, P10009289836204072598.a n = A288919 (n + 1)

end A288919

/-! ## A288919.P3204380040797684546

`A185212(A004273(n))-A185212(n)`
-/

namespace A288919.P3204380040797684546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185212 (A004273 n).toNat - A185212 n

end

end A288919.P3204380040797684546

namespace A288919

/-- `A185212(A004273(n))-A185212(n)` -/
def P3204380040797684546.Spec : Prop :=
  ∀ n, P3204380040797684546.a n = A288919 (n + 1)

end A288919

/-! ## A288919.P7771330340255910253

`A153794(record[A026741(n)])-A153794(n)`
-/

namespace A288919.P7771330340255910253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153794 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - A153794 n

end

end A288919.P7771330340255910253

namespace A288919

/-- `A153794(record[A026741(n)])-A153794(n)` -/
def P7771330340255910253.Spec : Prop :=
  ∀ n, P7771330340255910253.a n = A288919 (n + 1)

end A288919

/-! ## A288919.P15802029759844153318

`A153794(record[A106609(n)])-A153794(n)`
-/

namespace A288919.P15802029759844153318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106609 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153794 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - A153794 n

end

end A288919.P15802029759844153318

namespace A288919

/-- `A153794(record[A106609(n)])-A153794(n)` -/
def P15802029759844153318.Spec : Prop :=
  ∀ n, P15802029759844153318.a n = A288919 (n + 1)

end A288919

/-! ## A288919.P4301111821038943261

`A185212(A004277(n)-1)-A185212(n)`
-/

namespace A288919.P4301111821038943261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185212 (A004277 n - 1).toNat - A185212 n

end

end A288919.P4301111821038943261

namespace A288919

/-- `A185212(A004277(n)-1)-A185212(n)` -/
def P4301111821038943261.Spec : Prop :=
  ∀ n, P4301111821038943261.a n = A288919 (n + 1)

end A288919

/-! ## A288919.P12700141976046615781

`A286430(2*n)+A286429(2*n)`
-/

namespace A288919.P12700141976046615781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286430 (2 * n) + A286429 (2 * n)

end

end A288919.P12700141976046615781

namespace A288919

/-- `A286430(2*n)+A286429(2*n)` -/
def P12700141976046615781.Spec : Prop :=
  ∀ n, P12700141976046615781.a n = A288919 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12700141976046615781.correct : P12700141976046615781.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288919] [A288919.P12700141976046615781.a, A288919.P6198087378553742661.a] [A286429, A286429.P8047348977227639998.a, A286430, A286430.P9967786918482809508.a]

end A288919

/-! ## A288919.P3227257269973244884

`A218864(or(1, record[A022998(n)]))`
-/

namespace A288919.P3227257269973244884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218864 (Int.lor 1 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))).toNat

end

end A288919.P3227257269973244884

namespace A288919

/-- `A218864(or(1, record[A022998(n)]))` -/
def P3227257269973244884.Spec : Prop :=
  ∀ n, P3227257269973244884.a n = A288919 (n + 1)

end A288919

/-! ## A288919.P13573558077207752951

`A016933(n)²-A139245(A008574(n))`
-/

namespace A288919.P13573558077207752951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016933 n ^ 2 - A139245 (A008574 n).toNat

end

end A288919.P13573558077207752951

namespace A288919

/-- `A016933(n)²-A139245(A008574(n))` -/
def P13573558077207752951.Spec : Prop :=
  ∀ n, P13573558077207752951.a n = A288919 (n + 1)

end A288919

/-! ## A288919.P4404674782313982000

`record[n*A100050(A014681(n))]-A005843(n)`
-/

namespace A288919.P4404674782313982000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A100050 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A005843 n

end

end A288919.P4404674782313982000

namespace A288919

/-- `record[n*A100050(A014681(n))]-A005843(n)` -/
def P4404674782313982000.Spec : Prop :=
  ∀ n, P4404674782313982000.a n = A288919 (n + 1)

end A288919

/-! ## A288919.P17850898379889640114

`A218864(A081578(∑[n]+1))`
-/

namespace A288919.P17850898379889640114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218864 (A081578 (∑ j ∈ Finset.range (n + 1), f1 j + 1)).toNat

end

end A288919.P17850898379889640114

namespace A288919

/-- `A218864(A081578(∑[n]+1))` -/
def P17850898379889640114.Spec : Prop :=
  ∀ n, P17850898379889640114.a n = A288919 (n + 1)

end A288919

/-!
# A288920: Number of 6-cycles in the n X n king graph.

The programs for A288920, the canonical program `A288920.P4183347760844779641` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288920 has offset 1).

The definition of A288920 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288920.P4183347760844779641

`ogf((82x^2+184x^3-14x^4)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288920

/-- `ogf((82x^2+184x^3-14x^4)/(1-3x+3x^2-x^3))` -/
def P4183347760844779641.Spec : Prop :=
  ∀ n, P4183347760844779641.a n = A288920 (n + 1)

theorem P4183347760844779641.correct : P4183347760844779641.Spec := by
  intro n
  simp only [A288920, Nat.add_sub_cancel]

end A288920

/-!
# A288922: Inverse permutation to A288921.

The programs for A288922, there is no canonical definition to state claims against.
-/

/-! ## A288922.P12663103900925302715

`fo[A288921(n+1)-1]+1`
-/

namespace A288922.P12663103900925302715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288921 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A288922.P12663103900925302715

/-!
# A288923: Lexicographically earliest sequence of distinct positive terms such that the product of two consecutive terms has at least 6 prime factors (counted with multiplicity).

The programs for A288923, there is no canonical definition to state claims against.
-/

/-! ## A288923.P15699716988039720004

`fo[A288924(n+1)-1]+1`
-/

namespace A288923.P15699716988039720004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288924 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A288923.P15699716988039720004

/-!
# A288924: Inverse permutation to A288923.

The programs for A288924, there is no canonical definition to state claims against.
-/

/-! ## A288924.P8758420829953653480

`fo[A288923(n+1)-1]+1`
-/

namespace A288924.P8758420829953653480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288923 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A288924.P8758420829953653480

/-!
# A288925: a(n) = a(n-1) + a(n-2) + 3*a(n-4) - 2*a(n-5) for n >= 5, where a(0) = 2, a(1) = 4, a(2) = 8, a(3) = 13, a(4) = 26.

The programs for A288925, the canonical program `A288925.P11294159279544963059` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288925 has offset 0).

The definition of A288925 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+3*a(n-4)-2*a(n-5)` (program `A288925.P11294159279544963059`, by `A288925.P11294159279544963059.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288925.P15559651847199642520

`ogf((2+2x+2x^2+x^3-x^4)/(1-x-x^2-3x^4+2x^5))`
-/

namespace A288925.P15559651847199642520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2, 2, 1, -1] [1, -1, -1, 0, -3, 2] n

end

end A288925.P15559651847199642520

namespace A288925

/-- `ogf((2+2x+2x^2+x^3-x^4)/(1-x-x^2-3x^4+2x^5))` -/
def P15559651847199642520.Spec : Prop :=
  ∀ n, P15559651847199642520.a n = A288925 n

/-- Found by the tactic `generating_function`. -/
theorem P15559651847199642520.correct : P15559651847199642520.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288925, Nat.add_sub_cancel, A288925.P15559651847199642520.a, A288925.P11294159279544963059.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288925

/-! ## A288925.P11294159279544963059

`a(n-1)+a(n-2)+3*a(n-4)-2*a(n-5)` with `a(0)=2, a(1)=4, a(2)=8, a(3)=13, a(4)=26`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288925

/-- `a(n-1)+a(n-2)+3*a(n-4)-2*a(n-5)` -/
def P11294159279544963059.Spec : Prop :=
  ∀ n, P11294159279544963059.a n = A288925 n

theorem P11294159279544963059.correct : P11294159279544963059.Spec := by
  intro n
  simp only [A288925]

end A288925

/-! ## A288925.P16599221873138271937

`A263274(n)+A005041(A087206(n))`
-/

namespace A288925.P16599221873138271937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263274 n + A005041 (A087206 n).toNat

end

end A288925.P16599221873138271937

namespace A288925

/-- `A263274(n)+A005041(A087206(n))` -/
def P16599221873138271937.Spec : Prop :=
  ∀ n, P16599221873138271937.a n = A288925 n

end A288925

/-!
# A288926: 1-limiting word of the mapping 00->1000, 10->0001, starting with 00.

The programs for A288926, there is no canonical definition to state claims against.
-/

/-! ## A288926.P6560973690656220189

`Δ[fp[A288928(n+1)]]`
-/

namespace A288926.P6560973690656220189
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288928 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288926.P6560973690656220189

/-! ## A288926.P2532811458301706360

`char[A288928(1+n)-1]`
-/

namespace A288926.P2532811458301706360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288928 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288926.P2532811458301706360

/-! ## A288926.P7072297753828655889

`char[comp[A288927(n+1)-1]]`
-/

namespace A288926.P7072297753828655889
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288927 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288926.P7072297753828655889

/-! ## A288926.P4468273773646282312

`char[A023443(A288928(1+n))]`
-/

namespace A288926.P4468273773646282312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A288928 (1 + n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288926.P4468273773646282312

/-! ## A288926.P13954071217631932472

`char[A023443(comp[A288927(n+1)])]`
-/

namespace A288926.P13954071217631932472
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288927 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288926.P13954071217631932472

/-! ## A288926.P16864813608413717275

`char[Δ[A288928(A152271(n))]]`
-/

namespace A288926.P16864813608413717275
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288928 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288926.P16864813608413717275

/-!
# A288927: Positions of 0 in A288926; complement of A288928.

The programs for A288927, there is no canonical definition to state claims against.
-/

/-! ## A288927.P4668382472995327981

`comp[A288928(1+n)-1]+1`
-/

namespace A288927.P4668382472995327981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288928 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288927.P4668382472995327981

/-! ## A288927.P6141150372926068705

`eq[0, A288926(1+n)]+1`
-/

namespace A288927.P6141150372926068705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288926 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288927.P6141150372926068705

/-! ## A288927.P8791229310474165292

`eq[0, A288926(A028310(n))]`
-/

namespace A288927.P8791229310474165292
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288926 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288927.P8791229310474165292

/-! ## A288927.P9720651055237779153

`A020725(eq[0, A288926(n+1)])`
-/

namespace A288927.P9720651055237779153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288926 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288927.P9720651055237779153

/-! ## A288927.P1858819849416684419

`eq[char[A288928(n+1)], A000007(n)]`
-/

namespace A288927.P1858819849416684419
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288928 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288927.P1858819849416684419

/-! ## A288927.P15927631126349892028

`record[n+2-A008611(A005408(n)*A288926(n+1))]`
-/

namespace A288927.P15927631126349892028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A008611 (A005408 n * A288926 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288927.P15927631126349892028

/-! ## A288927.P3868296898701711656

`eq[0, A288926(A065033(2*n))]`
-/

namespace A288927.P3868296898701711656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288926 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288927.P3868296898701711656

/-! ## A288927.P4750579807944964416

`record[A025480(A288926(n+1)+A051755(n+2))]`
-/

namespace A288927.P4750579807944964416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A288926 (n + 1) + A051755 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288927.P4750579807944964416

/-!
# A288928: Positions of 1 in A288926; complement of A288927.

The programs for A288928, there is no canonical definition to state claims against.
-/

/-! ## A288928.P17791299843670351172

`comp[A288927(n+1)-1]+1`
-/

namespace A288928.P17791299843670351172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288927 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288928.P17791299843670351172

/-! ## A288928.P14974751799642453607

`lt[0, A288926(1+n)]+1`
-/

namespace A288928.P14974751799642453607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288926 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A288928.P14974751799642453607

/-! ## A288928.P6044424715127874461

`eq[1, A288926(n+1)]+1`
-/

namespace A288928.P6044424715127874461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288926 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288928.P6044424715127874461

/-! ## A288928.P14587335484589102986

`filter[A133398(n+1), A288926(#)]`
-/

namespace A288928.P14587335484589102986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133398 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288926 (f1 j).toNat = 1) n)

end

end A288928.P14587335484589102986

/-! ## A288928.P13776199972639502592

`filter[A138836(1+n), A288926(#)]`
-/

namespace A288928.P13776199972639502592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138836 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288926 (f1 j).toNat = 1) n)

end

end A288928.P13776199972639502592

/-! ## A288928.P13294108807055460424

`eq[n, A028310(n)*A288926(A028310(n))]`
-/

namespace A288928.P13294108807055460424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n * A288926 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288928.P13294108807055460424

/-! ## A288928.P8707661526728172622

`A064455(record[A005408(n)*A288926(n+1)])`
-/

namespace A288928.P8707661526728172622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n * A288926 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064455 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A288928.P8707661526728172622

/-! ## A288928.P6170949008370930189

`A110654(record[A005408(n)*A288926(n+1)])`
-/

namespace A288928.P6170949008370930189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n * A288926 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A288928.P6170949008370930189

/-!
# A288929: Fixed point of the mapping 00->1000, 10->10011, starting with 00.

The programs for A288929, the canonical program `A288929.P9658926497667176175` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288929 has offset 1).

The definition of A288929 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288929.P8977681146569988684

`Δ[fp[A288931(n+1)]]`
-/

namespace A288929.P8977681146569988684
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288929.P8977681146569988684

namespace A288929

/-- `Δ[fp[A288931(n+1)]]` -/
def P8977681146569988684.Spec : Prop :=
  ∀ n, P8977681146569988684.a n = A288929 (n + 1)

end A288929

/-! ## A288929.P9536994591275130195

`char[A288931(1+n)-1]`
-/

namespace A288929.P9536994591275130195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288929.P9536994591275130195

namespace A288929

/-- `char[A288931(1+n)-1]` -/
def P9536994591275130195.Spec : Prop :=
  ∀ n, (P9536994591275130195.a n : ℤ) = A288929 (n + 1)

end A288929

/-! ## A288929.P9658926497667176175

`char[comp[2*A219641(n)+n+2]-1]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A288929

/-- `char[comp[2*A219641(n)+n+2]-1]` -/
def P9658926497667176175.Spec : Prop :=
  ∀ n, (P9658926497667176175.a n : ℤ) = A288929 (n + 1)

theorem P9658926497667176175.correct : P9658926497667176175.Spec := by
  intro n
  simp only [A288929, Nat.add_sub_cancel]

end A288929

/-! ## A288929.P6055149745549805471

`3%Δ[-comp[A288931(Δ[n²]-n)+n]]`
-/

namespace A288929.P6055149745549805471
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 ((f3 (n + 1) : ℤ) - (f3 n : ℤ) - (n : ℤ)).toNat + (n : ℤ)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 3 (f1 (n + 1) - f1 n)

end

end A288929.P6055149745549805471

namespace A288929

/-- `3%Δ[-comp[A288931(Δ[n²]-n)+n]]` -/
def P6055149745549805471.Spec : Prop :=
  ∀ n, P6055149745549805471.a n = A288929 (n + 1)

end A288929

/-! ## A288929.P17759204785697043856

`char[comp[2*A288625(n+1)-(n+2)]-1]`
-/

namespace A288929.P17759204785697043856
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A288625 (n + 1) - (n + 2 : ℤ)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288929.P17759204785697043856

namespace A288929

/-- `char[comp[2*A288625(n+1)-(n+2)]-1]` -/
def P17759204785697043856.Spec : Prop :=
  ∀ n, (P17759204785697043856.a n : ℤ) = A288929 (n + 1)

end A288929

/-! ## A288929.P15590941616177263388

`char[comp[2*eq[0, A288375(n+1)]-n-1]]`
-/

namespace A288929.P15590941616177263388
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n : ℤ) - (n : ℤ) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288929.P15590941616177263388

namespace A288929

/-- `char[comp[2*eq[0, A288375(n+1)]-n-1]]` -/
def P15590941616177263388.Spec : Prop :=
  ∀ n, (P15590941616177263388.a n : ℤ) = A288929 (n + 1)

end A288929

/-! ## A288929.P17830503325263867562

`char[comp[2*comp[A283794(n+1)-1]-n-1]]`
-/

namespace A288929.P17830503325263867562
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283794 (n + 1) - 1

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288929.P17830503325263867562

namespace A288929

/-- `char[comp[2*comp[A283794(n+1)-1]-n-1]]` -/
def P17830503325263867562.Spec : Prop :=
  ∀ n, (P17830503325263867562.a n : ℤ) = A288929 (n + 1)

end A288929

/-! ## A288929.P2328519017230434594

`char[abs(A288931(A028310(n))-1)]`
-/

namespace A288929.P2328519017230434594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A288931 (A028310 n).toNat - 1|

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288929.P2328519017230434594

namespace A288929

/-- `char[abs(A288931(A028310(n))-1)]` -/
def P2328519017230434594.Spec : Prop :=
  ∀ n, (P2328519017230434594.a n : ℤ) = A288929 (n + 1)

end A288929

/-! ## A288929.P3936099840846910317

`A001221(Δ[comp[A288931(n+1)+n]])`
-/

namespace A288929.P3936099840846910317
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A288929.P3936099840846910317

namespace A288929

/-- `A001221(Δ[comp[A288931(n+1)+n]])` -/
def P3936099840846910317.Spec : Prop :=
  ∀ n, P3936099840846910317.a n = A288929 (n + 1)

end A288929

/-! ## A288929.P4144707873277518854

`A001222(Δ[comp[A288931(n+1)+n]])`
-/

namespace A288929.P4144707873277518854
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A288929.P4144707873277518854

namespace A288929

/-- `A001222(Δ[comp[A288931(n+1)+n]])` -/
def P4144707873277518854.Spec : Prop :=
  ∀ n, P4144707873277518854.a n = A288929 (n + 1)

end A288929

/-! ## A288929.P18127064484112836730

`A039983(Δ[comp[A288931(n+1)+n]]+1)`
-/

namespace A288929.P18127064484112836730
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039983 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1).toNat

end

end A288929.P18127064484112836730

namespace A288929

/-- `A039983(Δ[comp[A288931(n+1)+n]]+1)` -/
def P18127064484112836730.Spec : Prop :=
  ∀ n, P18127064484112836730.a n = A288929 (n + 1)

end A288929

/-! ## A288929.P15731440666614386797

`A156258(Δ[comp[A288931(n+1)+n]]+1)`
-/

namespace A288929.P15731440666614386797
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156258 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1).toNat

end

end A288929.P15731440666614386797

namespace A288929

/-- `A156258(Δ[comp[A288931(n+1)+n]]+1)` -/
def P15731440666614386797.Spec : Prop :=
  ∀ n, P15731440666614386797.a n = A288929 (n + 1)

end A288929

/-! ## A288929.P232074829674704614

`A156728(Δ[comp[A288931(n+1)+n]]+1)`
-/

namespace A288929.P232074829674704614
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156728 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1).toNat

end

end A288929.P232074829674704614

namespace A288929

/-- `A156728(Δ[comp[A288931(n+1)+n]]+1)` -/
def P232074829674704614.Spec : Prop :=
  ∀ n, P232074829674704614.a n = A288929 (n + 1)

end A288929

/-! ## A288929.P648050735902526517

`A294448(Δ[comp[A288931(n+1)+n]]+1)`
-/

namespace A288929.P648050735902526517
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294448 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1).toNat

end

end A288929.P648050735902526517

namespace A288929

/-- `A294448(Δ[comp[A288931(n+1)+n]]+1)` -/
def P648050735902526517.Spec : Prop :=
  ∀ n, P648050735902526517.a n = A288929 (n + 1)

end A288929

/-! ## A288929.P12750213971942948069

`A020639(Δ[comp[A288931(n+1)+n]])-1`
-/

namespace A288929.P12750213971942948069
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A288929.P12750213971942948069

namespace A288929

/-- `A020639(Δ[comp[A288931(n+1)+n]])-1` -/
def P12750213971942948069.Spec : Prop :=
  ∀ n, P12750213971942948069.a n = A288929 (n + 1)

end A288929

/-! ## A288929.P10660014175078782199

`A000005(Δ[comp[A288931(n+1)+n]]+2)-2`
-/

namespace A288929.P10660014175078782199
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 2).toNat - 2

end

end A288929.P10660014175078782199

namespace A288929

/-- `A000005(Δ[comp[A288931(n+1)+n]]+2)-2` -/
def P10660014175078782199.Spec : Prop :=
  ∀ n, P10660014175078782199.a n = A288929 (n + 1)

end A288929

/-! ## A288929.P4107453149543656214

`A094659(-Δ[-comp[A288931(n+1)+n]])/2`
-/

namespace A288929.P4107453149543656214
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094659 (-(f1 (n + 1) - f1 n)).toNat : ℚ) / 2

end

end A288929.P4107453149543656214

namespace A288929

/-- `A094659(-Δ[-comp[A288931(n+1)+n]])/2` -/
def P4107453149543656214.Spec : Prop :=
  ∀ n, P4107453149543656214.a n = (A288929 (n + 1) : ℚ)

end A288929

/-! ## A288929.P4491187277046471471

`A000045(2-Δ[-comp[A288931(n+1)+n]])-2`
-/

namespace A288929.P4491187277046471471
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 - (f1 (n + 1) - f1 n)).toNat - 2

end

end A288929.P4491187277046471471

namespace A288929

/-- `A000045(2-Δ[-comp[A288931(n+1)+n]])-2` -/
def P4491187277046471471.Spec : Prop :=
  ∀ n, P4491187277046471471.a n = A288929 (n + 1)

end A288929

/-!
# A288930: Positions of 0 in A288929; complement of A288931.

The programs for A288930, the canonical program `A288930.P17252869167221688686` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288930 has offset 1).

The definition of A288930 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288930.P17252869167221688686

`2*(A219641(n)+1)+n`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A288930

/-- `2*(A219641(n)+1)+n` -/
def P17252869167221688686.Spec : Prop :=
  ∀ n, P17252869167221688686.a n = A288930 (n + 1)

theorem P17252869167221688686.correct : P17252869167221688686.Spec := by
  intro n
  simp only [A288930, Nat.add_sub_cancel]

end A288930

/-! ## A288930.P16121737959485882776

`2*(A288625(n+1)-1)-n`
-/

namespace A288930.P16121737959485882776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A288625 (n + 1) - 1) - (n : ℤ)

end

end A288930.P16121737959485882776

namespace A288930

/-- `2*(A288625(n+1)-1)-n` -/
def P16121737959485882776.Spec : Prop :=
  ∀ n, P16121737959485882776.a n = A288930 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16121737959485882776.correct : P16121737959485882776.Spec := by
  intro n
  simp only [A288930, Nat.add_sub_cancel, A288930.P16121737959485882776.a, A288930.P17252869167221688686.a, A219641, A219641.P1602393212941527080.a, A288625, A288625.P5745602300368746224.a, A007895, A007895.P12215982180762358004.a, A143299, A143299.P12178535065792994724.a, A000120, A000120.P2816527436160941581.a, A003714, A003714.P565032106299634425.a, A003849, A003849.P15070805603138295355.a, A005187, A005187.P3874015513960485494.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288930

/-! ## A288930.P6694929753574284434

`2*(1-A007895(n)+n)+n`
-/

namespace A288930.P6694929753574284434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (1 - A007895 n + (n : ℤ)) + (n : ℤ)

end

end A288930.P6694929753574284434

namespace A288930

/-- `2*(1-A007895(n)+n)+n` -/
def P6694929753574284434.Spec : Prop :=
  ∀ n, P6694929753574284434.a n = A288930 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6694929753574284434.correct : P6694929753574284434.Spec := by
  intro n
  simp only [A288930, Nat.add_sub_cancel, A288930.P6694929753574284434.a, A288930.P17252869167221688686.a, A007895, A007895.P12215982180762358004.a, A219641, A219641.P1602393212941527080.a, A000120, A000120.P2816527436160941581.a, A003714, A003714.P565032106299634425.a, A003849, A003849.P15070805603138295355.a, A005187, A005187.P3874015513960485494.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288930

/-! ## A288930.P17727141042638428847

`A005843(A219641(n)+1)+n`
-/

namespace A288930.P17727141042638428847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A219641 n + 1).toNat + (n : ℤ)

end

end A288930.P17727141042638428847

namespace A288930

/-- `A005843(A219641(n)+1)+n` -/
def P17727141042638428847.Spec : Prop :=
  ∀ n, P17727141042638428847.a n = A288930 (n + 1)

end A288930

/-! ## A288930.P10909799430979094278

`A288625(n+1)+A219641(n)`
-/

namespace A288930.P10909799430979094278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288625 (n + 1) + A219641 n

end

end A288930.P10909799430979094278

namespace A288930

/-- `A288625(n+1)+A219641(n)` -/
def P10909799430979094278.Spec : Prop :=
  ∀ n, P10909799430979094278.a n = A288930 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10909799430979094278.correct : P10909799430979094278.Spec := by
  intro n
  simp only [A288930, Nat.add_sub_cancel, A288930.P10909799430979094278.a, A288930.P17252869167221688686.a, A219641, A219641.P1602393212941527080.a, A288625, A288625.P5745602300368746224.a, A007895, A007895.P12215982180762358004.a, A143299, A143299.P12178535065792994724.a, A000120, A000120.P2816527436160941581.a, A003714, A003714.P565032106299634425.a, A003849, A003849.P15070805603138295355.a, A005187, A005187.P3874015513960485494.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288930

/-! ## A288930.P10688444042027706645

`A219641(A028310(n))+A219641(n)+2+n`
-/

namespace A288930.P10688444042027706645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219641 (A028310 n).toNat + (A219641 n + 2 + (n : ℤ))

end

end A288930.P10688444042027706645

namespace A288930

/-- `A219641(A028310(n))+A219641(n)+2+n` -/
def P10688444042027706645.Spec : Prop :=
  ∀ n, P10688444042027706645.a n = A288930 (n + 1)

end A288930

/-! ## A288930.P10976234267133422255

`comp[A288931(n+1)-1]+1`
-/

namespace A288930.P10976234267133422255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288931 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288930.P10976234267133422255

namespace A288930

/-- `comp[A288931(n+1)-1]+1` -/
def P10976234267133422255.Spec : Prop :=
  ∀ n, (P10976234267133422255.a n : ℤ) = A288930 (n + 1)

end A288930

/-! ## A288930.P2101209476432813450

`2*eq[0, A288375(n+1)]-n`
-/

namespace A288930.P2101209476432813450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288375 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - (n : ℤ)

end

end A288930.P2101209476432813450

namespace A288930

/-- `2*eq[0, A288375(n+1)]-n` -/
def P2101209476432813450.Spec : Prop :=
  ∀ n, P2101209476432813450.a n = A288930 (n + 1)

end A288930

/-! ## A288930.P16829315456923219025

`A004277(A288625(n+1)-1)-n`
-/

namespace A288930.P16829315456923219025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A288625 (n + 1) - 1).toNat - (n : ℤ)

end

end A288930.P16829315456923219025

namespace A288930

/-- `A004277(A288625(n+1)-1)-n` -/
def P16829315456923219025.Spec : Prop :=
  ∀ n, P16829315456923219025.a n = A288930 (n + 1)

end A288930

/-! ## A288930.P2494100955362335736

`A005843(A288625(n+1)-1)-n`
-/

namespace A288930.P2494100955362335736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A288625 (n + 1) - 1).toNat - (n : ℤ)

end

end A288930.P2494100955362335736

namespace A288930

/-- `A005843(A288625(n+1)-1)-n` -/
def P2494100955362335736.Spec : Prop :=
  ∀ n, P2494100955362335736.a n = A288930 (n + 1)

end A288930

/-! ## A288930.P1564340768969245745

`A219641(n)+lt[A288375(n+1), 1]+1`
-/

namespace A288930.P1564340768969245745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288375 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219641 n + (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1 : ℤ)

end

end A288930.P1564340768969245745

namespace A288930

/-- `A219641(n)+lt[A288375(n+1), 1]+1` -/
def P1564340768969245745.Spec : Prop :=
  ∀ n, P1564340768969245745.a n = A288930 (n + 1)

end A288930

/-! ## A288930.P18419419062473381491

`eq[0, A288929(1+n)]+1`
-/

namespace A288930.P18419419062473381491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288929 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288930.P18419419062473381491

namespace A288930

/-- `eq[0, A288929(1+n)]+1` -/
def P18419419062473381491.Spec : Prop :=
  ∀ n, (P18419419062473381491.a n : ℤ) = A288930 (n + 1)

end A288930

/-! ## A288930.P7418792906738443419

`lt[A288929(n+1), 1]+1`
-/

namespace A288930.P7418792906738443419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288929 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288930.P7418792906738443419

namespace A288930

/-- `lt[A288929(n+1), 1]+1` -/
def P7418792906738443419.Spec : Prop :=
  ∀ n, (P7418792906738443419.a n : ℤ) = A288930 (n + 1)

end A288930

/-! ## A288930.P5816609126046606042

`lt[A288929(A028310(n)), 1]`
-/

namespace A288930.P5816609126046606042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288929 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A288930.P5816609126046606042

namespace A288930

/-- `lt[A288929(A028310(n)), 1]` -/
def P5816609126046606042.Spec : Prop :=
  ∀ n, (P5816609126046606042.a n : ℤ) = A288930 (n + 1)

end A288930

/-!
# A288931: Positions of 1 in A288929; complement of A288930.

The programs for A288931, the canonical program `A288931.P7227368664820079288` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288931 has offset 1).

The definition of A288931 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6662 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288931.P10653272197189345788

`lt[0, A288929(n+1)]+1`
-/

namespace A288931.P10653272197189345788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288929 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A288931.P10653272197189345788

namespace A288931

/-- `lt[0, A288929(n+1)]+1` -/
def P10653272197189345788.Spec : Prop :=
  ∀ n, (P10653272197189345788.a n : ℤ) = A288931 (n + 1)

end A288931

/-! ## A288931.P7227368664820079288

`eq[1, A288929(1+n)]+1`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A288931

/-- `eq[1, A288929(1+n)]+1` -/
def P7227368664820079288.Spec : Prop :=
  ∀ n, (P7227368664820079288.a n : ℤ) = A288931 (n + 1)

theorem P7227368664820079288.correct : P7227368664820079288.Spec := by
  intro n
  simp only [A288931, Nat.add_sub_cancel]

end A288931

/-! ## A288931.P6654477872304396232

`record[(n+1)*A288929(A000027(n+1))]`
-/

namespace A288931.P6654477872304396232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A288929 (A000027 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288931.P6654477872304396232

namespace A288931

/-- `record[(n+1)*A288929(A000027(n+1))]` -/
def P6654477872304396232.Spec : Prop :=
  ∀ n, P6654477872304396232.a n = A288931 (n + 1)

end A288931

/-! ## A288931.P6145521009582676530

`eq[A040000(n)-1, A288929(A028310(n))]`
-/

namespace A288931.P6145521009582676530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288929 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288931.P6145521009582676530

namespace A288931

/-- `eq[A040000(n)-1, A288929(A028310(n))]` -/
def P6145521009582676530.Spec : Prop :=
  ∀ n, (P6145521009582676530.a n : ℤ) = A288931 (n + 1)

end A288931

/-! ## A288931.P3624185839390387093

`eq[A057427(n), A288929(A028310(n))]`
-/

namespace A288931.P3624185839390387093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288929 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288931.P3624185839390387093

namespace A288931

/-- `eq[A057427(n), A288929(A028310(n))]` -/
def P3624185839390387093.Spec : Prop :=
  ∀ n, (P3624185839390387093.a n : ℤ) = A288931 (n + 1)

end A288931

/-! ## A288931.P18131297657390451570

`lt[A097331(2*n), A288929(A028310(n))]`
-/

namespace A288931.P18131297657390451570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097331 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288929 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288931.P18131297657390451570

namespace A288931

/-- `lt[A097331(2*n), A288929(A028310(n))]` -/
def P18131297657390451570.Spec : Prop :=
  ∀ n, (P18131297657390451570.a n : ℤ) = A288931 (n + 1)

end A288931

/-!
# A288932: Fixed point of the mapping 00->1000, 10->10101, starting with 00.

The programs for A288932, the canonical program `A288932.P12337615007191442856` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288932 has offset 1).

The definition of A288932 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288932.P3068872467824634496

`1-char[∑[a(∑[n]%n)+1]]` with `a(0)=1`
-/

namespace A288932.P3068872467824634496
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 ((∑ j ∈ Finset.range (n + 1), f3 j) % n) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A288932.P3068872467824634496

namespace A288932

/-- `1-char[∑[a(∑[n]%n)+1]]` -/
def P3068872467824634496.Spec : Prop :=
  ∀ n, P3068872467824634496.a n = A288932 (n + 1)

end A288932

/-! ## A288932.P9676819550434135857

`1-char[∑[∑{e}[xor(n, -n), #]+1]]`
-/

namespace A288932.P9676819550434135857
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A288932.P9676819550434135857

namespace A288932

/-- `1-char[∑[∑{e}[xor(n, -n), #]+1]]` -/
def P9676819550434135857.Spec : Prop :=
  ∀ n, P9676819550434135857.a n = A288932 (n + 1)

end A288932

/-! ## A288932.P14548614512629982115

`char[comp[a(n-1)+val(n, 2)+2]]` with `a(0)=1`
-/

namespace A288932.P14548614512629982115
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + (SequenceMachineLib.valuation n 2 + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288932.P14548614512629982115

namespace A288932

/-- `char[comp[a(n-1)+val(n, 2)+2]]` -/
def P14548614512629982115.Spec : Prop :=
  ∀ n, (P14548614512629982115.a n : ℤ) = A288932 (n + 1)

end A288932

/-! ## A288932.P7240885158232677628

`1-char[a(n-1)+val(n, 2)+2]` with `a(0)=1`
-/

namespace A288932.P7240885158232677628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + (SequenceMachineLib.valuation n 2 + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A288932.P7240885158232677628

namespace A288932

/-- `1-char[a(n-1)+val(n, 2)+2]` -/
def P7240885158232677628.Spec : Prop :=
  ∀ n, P7240885158232677628.a n = A288932 (n + 1)

end A288932

/-! ## A288932.P2391001418809062531

`1-char[∑[val(abs(1-4*n)+1, 2)]]`
-/

namespace A288932.P2391001418809062531
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (|1 - (4 * n : ℤ)| + 1).toNat 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A288932.P2391001418809062531

namespace A288932

/-- `1-char[∑[val(abs(1-4*n)+1, 2)]]` -/
def P2391001418809062531.Spec : Prop :=
  ∀ n, P2391001418809062531.a n = A288932 (n + 1)

end A288932

/-! ## A288932.P4148292875489766019

`1-char[∑[∑{e}[and(n, -n), #]]+2*n+1]`
-/

namespace A288932.P4148292875489766019
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (2 * n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A288932.P4148292875489766019

namespace A288932

/-- `1-char[∑[∑{e}[and(n, -n), #]]+2*n+1]` -/
def P4148292875489766019.Spec : Prop :=
  ∀ n, P4148292875489766019.a n = A288932 (n + 1)

end A288932

/-! ## A288932.P13844480323611159716

`char[comp[A004134(n)+1]]`
-/

namespace A288932.P13844480323611159716
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004134 n + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288932.P13844480323611159716

namespace A288932

/-- `char[comp[A004134(n)+1]]` -/
def P13844480323611159716.Spec : Prop :=
  ∀ n, (P13844480323611159716.a n : ℤ) = A288932 (n + 1)

end A288932

/-! ## A288932.P12239004182651289781

`Δ[fp[A288934(n+1)]]`
-/

namespace A288932.P12239004182651289781
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288934 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288932.P12239004182651289781

namespace A288932

/-- `Δ[fp[A288934(n+1)]]` -/
def P12239004182651289781.Spec : Prop :=
  ∀ n, P12239004182651289781.a n = A288932 (n + 1)

end A288932

/-! ## A288932.P12585482435686534760

`a(1-A308185(n))` with `a(0)=1, a(1)=0`
-/

namespace A288932.P12585482435686534760
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (1 - A308185 n).toNat

end

end A288932.P12585482435686534760

namespace A288932

/-- `a(1-A308185(n))` -/
def P12585482435686534760.Spec : Prop :=
  ∀ n, (P12585482435686534760.a n : ℤ) = A288932 (n + 1)

end A288932

/-! ## A288932.P14229782084982573577

`A308185(abs(1-n)+1)`
-/

namespace A288932.P14229782084982573577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308185 (|1 - (n : ℤ)| + 1).toNat

end

end A288932.P14229782084982573577

namespace A288932

/-- `A308185(abs(1-n)+1)` -/
def P14229782084982573577.Spec : Prop :=
  ∀ n, P14229782084982573577.a n = A288932 (n + 1)

end A288932

/-! ## A288932.P6195889581646268804

`char[A308185(n+1)+n]`
-/

namespace A288932.P6195889581646268804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308185 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288932.P6195889581646268804

namespace A288932

/-- `char[A308185(n+1)+n]` -/
def P6195889581646268804.Spec : Prop :=
  ∀ n, (P6195889581646268804.a n : ℤ) = A288932 (n + 1)

end A288932

/-! ## A288932.P6486974862158321771

`1-char[A101925(n)+n]`
-/

namespace A288932.P6486974862158321771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101925 n + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288932.P6486974862158321771

namespace A288932

/-- `1-char[A101925(n)+n]` -/
def P6486974862158321771.Spec : Prop :=
  ∀ n, P6486974862158321771.a n = A288932 (n + 1)

end A288932

/-! ## A288932.P12595758810651393120

`1-char[∑[abs(A123725(n))]]`
-/

namespace A288932.P12595758810651393120
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A123725 n|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288932.P12595758810651393120

namespace A288932

/-- `1-char[∑[abs(A123725(n))]]` -/
def P12595758810651393120.Spec : Prop :=
  ∀ n, P12595758810651393120.a n = A288932 (n + 1)

end A288932

/-! ## A288932.P609843353013616551

`char[comp[∑[A089080(n+1)]]]`
-/

namespace A288932.P609843353013616551
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089080 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288932.P609843353013616551

namespace A288932

/-- `char[comp[∑[A089080(n+1)]]]` -/
def P609843353013616551.Spec : Prop :=
  ∀ n, (P609843353013616551.a n : ℤ) = A288932 (n + 1)

end A288932

/-! ## A288932.P17168066514134417591

`char[comp[A005187(n)+1+n]]`
-/

namespace A288932.P17168066514134417591
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 n + 1 + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288932.P17168066514134417591

namespace A288932

/-- `char[comp[A005187(n)+1+n]]` -/
def P17168066514134417591.Spec : Prop :=
  ∀ n, (P17168066514134417591.a n : ℤ) = A288932 (n + 1)

end A288932

/-! ## A288932.P12337615007191442856

`(1-C(2, A082691(n+1)))²`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A288932

/-- `(1-C(2, A082691(n+1)))²` -/
def P12337615007191442856.Spec : Prop :=
  ∀ n, P12337615007191442856.a n = A288932 (n + 1)

theorem P12337615007191442856.correct : P12337615007191442856.Spec := by
  intro n
  simp only [A288932, Nat.add_sub_cancel]

end A288932

/-! ## A288932.P1255595189187971555

`1-char[A288933(n+1)-1]`
-/

namespace A288932.P1255595189187971555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288933 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288932.P1255595189187971555

namespace A288932

/-- `1-char[A288933(n+1)-1]` -/
def P1255595189187971555.Spec : Prop :=
  ∀ n, P1255595189187971555.a n = A288932 (n + 1)

end A288932

/-! ## A288932.P9739480524994580630

`char[A308186(n+1)-1+n]`
-/

namespace A288932.P9739480524994580630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308186 (n + 1) - 1 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288932.P9739480524994580630

namespace A288932

/-- `char[A308186(n+1)-1+n]` -/
def P9739480524994580630.Spec : Prop :=
  ∀ n, (P9739480524994580630.a n : ℤ) = A288932 (n + 1)

end A288932

/-! ## A288932.P9514211255694354129

`char[A046699(n+1)%(n+1)+n]`
-/

namespace A288932.P9514211255694354129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046699 (n + 1)) (n + 1 : ℤ) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288932.P9514211255694354129

namespace A288932

/-- `char[A046699(n+1)%(n+1)+n]` -/
def P9514211255694354129.Spec : Prop :=
  ∀ n, (P9514211255694354129.a n : ℤ) = A288932 (n + 1)

end A288932

/-! ## A288932.P12119728471331370457

`char[A004526(A007843(n))+n]`
-/

namespace A288932.P12119728471331370457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A007843 n).toNat + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288932.P12119728471331370457

namespace A288932

/-- `char[A004526(A007843(n))+n]` -/
def P12119728471331370457.Spec : Prop :=
  ∀ n, (P12119728471331370457.a n : ℤ) = A288932 (n + 1)

end A288932

/-!
# A288933: Positions of 0 in A288932; complement of A288934.

The programs for A288933, the canonical program `A288933.P13009192398568579657` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288933 has offset 1).

The definition of A288933 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288933.P10502856919774701992

`3*(n+1)-1-A000120(n)`
-/

namespace A288933.P10502856919774701992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * (n + 1) : ℤ) - 1 - A000120 n

end

end A288933.P10502856919774701992

namespace A288933

/-- `3*(n+1)-1-A000120(n)` -/
def P10502856919774701992.Spec : Prop :=
  ∀ n, P10502856919774701992.a n = A288933 (n + 1)

end A288933

/-! ## A288933.P13009192398568579657

`∑[2+∑{e}[and(n, -n), #]]`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288933

/-- `∑[2+∑{e}[and(n, -n), #]]` -/
def P13009192398568579657.Spec : Prop :=
  ∀ n, (P13009192398568579657.a n : ℤ) = A288933 (n + 1)

theorem P13009192398568579657.correct : P13009192398568579657.Spec := by
  intro n
  simp only [A288933, Nat.add_sub_cancel]

end A288933

/-! ## A288933.P4381346833486582418

`∑[2+∑{e}[or(n, -n), #]]`
-/

namespace A288933.P4381346833486582418
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288933.P4381346833486582418

namespace A288933

/-- `∑[2+∑{e}[or(n, -n), #]]` -/
def P4381346833486582418.Spec : Prop :=
  ∀ n, (P4381346833486582418.a n : ℤ) = A288933 (n + 1)

end A288933

/-! ## A288933.P3371097795799493520

`∑[1+∏{e}[xor(n, -n), #]]`
-/

namespace A288933.P3371097795799493520
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∏ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288933.P3371097795799493520

namespace A288933

/-- `∑[1+∏{e}[xor(n, -n), #]]` -/
def P3371097795799493520.Spec : Prop :=
  ∀ n, (P3371097795799493520.a n : ℤ) = A288933 (n + 1)

end A288933

/-! ## A288933.P15278365077832022606

`∑[val(ceil(abs(γ-n)), 2)+2]`
-/

namespace A288933.P15278365077832022606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ⌈|Real.eulerMascheroniConstant - (n : ℝ)|⌉.toNat 2 + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288933.P15278365077832022606

namespace A288933

/-- `∑[val(ceil(abs(γ-n)), 2)+2]` -/
def P15278365077832022606.Spec : Prop :=
  ∀ n, (P15278365077832022606.a n : ℤ) = A288933 (n + 1)

end A288933

/-! ## A288933.P10409889054889164487

`2+val(n, 2)+a(n-1)` with `a(0)=2`
-/

namespace A288933.P10409889054889164487
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  2 + (SequenceMachineLib.valuation n 2 + a (n - 1))

end

end A288933.P10409889054889164487

namespace A288933

/-- `2+val(n, 2)+a(n-1)` -/
def P10409889054889164487.Spec : Prop :=
  ∀ n, (P10409889054889164487.a n : ℤ) = A288933 (n + 1)

end A288933

/-! ## A288933.P3493587256269228201

`∑[a(n%2)+val(n, 2)]` with `a(0)=2, a(1)=2`
-/

namespace A288933.P3493587256269228201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 2] fun n f1 =>
  f1 (n % 2) + SequenceMachineLib.valuation n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288933.P3493587256269228201

namespace A288933

/-- `∑[a(n%2)+val(n, 2)]` -/
def P3493587256269228201.Spec : Prop :=
  ∀ n, (P3493587256269228201.a n : ℤ) = A288933 (n + 1)

end A288933

/-! ## A288933.P3453725243390931186

`∑[val(record[lcm(2, n)+2], 2)]+1`
-/

namespace A288933.P3453725243390931186
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A288933.P3453725243390931186

namespace A288933

/-- `∑[val(record[lcm(2, n)+2], 2)]+1` -/
def P3453725243390931186.Spec : Prop :=
  ∀ n, (P3453725243390931186.a n : ℤ) = A288933 (n + 1)

end A288933

/-! ## A288933.P4339308049006520274

`∑[1+a(∑[n]%n)]+1` with `a(0)=1`
-/

namespace A288933.P4339308049006520274
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  1 + f1 ((∑ j ∈ Finset.range (n + 1), f2 j) % n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A288933.P4339308049006520274

namespace A288933

/-- `∑[1+a(∑[n]%n)]+1` -/
def P4339308049006520274.Spec : Prop :=
  ∀ n, (P4339308049006520274.a n : ℤ) = A288933 (n + 1)

end A288933

/-! ## A288933.P2416306346342608567

`ceil(n/2)+a(floor(n/2))+n` with `a(0)=2`
-/

namespace A288933.P2416306346342608567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ⌈(n : ℚ) / 2⌉ + (a ⌊(n : ℚ) / 2⌋.toNat + (n : ℤ))

end

end A288933.P2416306346342608567

namespace A288933

/-- `ceil(n/2)+a(floor(n/2))+n` -/
def P2416306346342608567.Spec : Prop :=
  ∀ n, P2416306346342608567.a n = A288933 (n + 1)

end A288933

/-! ## A288933.P10455808184737776520

`A004134(n)+2`
-/

namespace A288933.P10455808184737776520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004134 n + 2

end

end A288933.P10455808184737776520

namespace A288933

/-- `A004134(n)+2` -/
def P10455808184737776520.Spec : Prop :=
  ∀ n, P10455808184737776520.a n = A288933 (n + 1)

end A288933

/-! ## A288933.P4087578845619770418

`A101925(n)+1+n`
-/

namespace A288933.P4087578845619770418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101925 n + 1 + (n : ℤ)

end

end A288933.P4087578845619770418

namespace A288933

/-- `A101925(n)+1+n` -/
def P4087578845619770418.Spec : Prop :=
  ∀ n, P4087578845619770418.a n = A288933 (n + 1)

end A288933

/-! ## A288933.P17774775380668292493

`A005187(n)+2+n`
-/

namespace A288933.P17774775380668292493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 n + 2 + (n : ℤ)

end

end A288933.P17774775380668292493

namespace A288933

/-- `A005187(n)+2+n` -/
def P17774775380668292493.Spec : Prop :=
  ∀ n, P17774775380668292493.a n = A288933 (n + 1)

end A288933

/-! ## A288933.P10725613489130155828

`A086343(n+1)-n`
-/

namespace A288933.P10725613489130155828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086343 (n + 1) - (n : ℤ)

end

end A288933.P10725613489130155828

namespace A288933

/-- `A086343(n+1)-n` -/
def P10725613489130155828.Spec : Prop :=
  ∀ n, P10725613489130155828.a n = A288933 (n + 1)

end A288933

/-! ## A288933.P9056755831336267856

`A120738(n)+2-n`
-/

namespace A288933.P9056755831336267856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120738 n + (2 - (n : ℤ))

end

end A288933.P9056755831336267856

namespace A288933

/-- `A120738(n)+2-n` -/
def P9056755831336267856.Spec : Prop :=
  ∀ n, P9056755831336267856.a n = A288933 (n + 1)

end A288933

/-! ## A288933.P16623228824410191359

`∑[abs(A123725(n))]+1`
-/

namespace A288933.P16623228824410191359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A123725 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A288933.P16623228824410191359

namespace A288933

/-- `∑[abs(A123725(n))]+1` -/
def P16623228824410191359.Spec : Prop :=
  ∀ n, P16623228824410191359.a n = A288933 (n + 1)

end A288933

/-! ## A288933.P10965442079520511420

`∑[sqrt(A123726(n))+1]`
-/

namespace A288933.P10965442079520511420
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A123726 n : ℝ) + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288933.P10965442079520511420

namespace A288933

/-- `∑[sqrt(A123726(n))+1]` -/
def P10965442079520511420.Spec : Prop :=
  ∀ n, P10965442079520511420.a n = (A288933 (n + 1) : ℝ)

end A288933

/-! ## A288933.P2734414093926296147

`∑[A089080(n+1)]+1`
-/

namespace A288933.P2734414093926296147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089080 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A288933.P2734414093926296147

namespace A288933

/-- `∑[A089080(n+1)]+1` -/
def P2734414093926296147.Spec : Prop :=
  ∀ n, P2734414093926296147.a n = A288933 (n + 1)

end A288933

/-!
# A288934: Positions of 1 in A288932; complement of A288933.

The programs for A288934, the canonical program `A288934.P1390299028950243465` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288934 has offset 1).

The definition of A288934 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288934.P4923482230444382582

`∑[char[a(floor(n/2))+n]+1]` with `a(0)=1`
-/

namespace A288934.P4923482230444382582
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 ⌊(n : ℚ) / 2⌋.toNat + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288934.P4923482230444382582

namespace A288934

/-- `∑[char[a(floor(n/2))+n]+1]` -/
def P4923482230444382582.Spec : Prop :=
  ∀ n, (P4923482230444382582.a n : ℤ) = A288934 (n + 1)

end A288934

/-! ## A288934.P18001812188690526619

`comp[∑[∑{e}[xor(n, -n), #]+1]]+1`
-/

namespace A288934.P18001812188690526619
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A288934.P18001812188690526619

namespace A288934

/-- `comp[∑[∑{e}[xor(n, -n), #]+1]]+1` -/
def P18001812188690526619.Spec : Prop :=
  ∀ n, (P18001812188690526619.a n : ℤ) = A288934 (n + 1)

end A288934

/-! ## A288934.P11130644985288574660

`comp[2+a(n-1)+val(n, 2)]+1` with `a(0)=1`
-/

namespace A288934.P11130644985288574660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 + f1 (n - 1) + SequenceMachineLib.valuation n 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A288934.P11130644985288574660

namespace A288934

/-- `comp[2+a(n-1)+val(n, 2)]+1` -/
def P11130644985288574660.Spec : Prop :=
  ∀ n, (P11130644985288574660.a n : ℤ) = A288934 (n + 1)

end A288934

/-! ## A288934.P17150616549259527425

`comp[∑[val(abs(1-4*n)+1, 2)]]+1`
-/

namespace A288934.P17150616549259527425
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (|1 - (4 * n : ℤ)| + 1).toNat 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A288934.P17150616549259527425

namespace A288934

/-- `comp[∑[val(abs(1-4*n)+1, 2)]]+1` -/
def P17150616549259527425.Spec : Prop :=
  ∀ n, (P17150616549259527425.a n : ℤ) = A288934 (n + 1)

end A288934

/-! ## A288934.P11537532415802355613

`∑[1+char[A101925(n)]]`
-/

namespace A288934.P11537532415802355613
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101925 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288934.P11537532415802355613

namespace A288934

/-- `∑[1+char[A101925(n)]]` -/
def P11537532415802355613.Spec : Prop :=
  ∀ n, (P11537532415802355613.a n : ℤ) = A288934 (n + 1)

end A288934

/-! ## A288934.P17322607748084934059

`comp[A004134(n)+1]+1`
-/

namespace A288934.P17322607748084934059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004134 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288934.P17322607748084934059

namespace A288934

/-- `comp[A004134(n)+1]+1` -/
def P17322607748084934059.Spec : Prop :=
  ∀ n, (P17322607748084934059.a n : ℤ) = A288934 (n + 1)

end A288934

/-! ## A288934.P10889676051793706208

`∑[A153006(n)%2+1]`
-/

namespace A288934.P10889676051793706208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A153006 n) 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288934.P10889676051793706208

namespace A288934

/-- `∑[A153006(n)%2+1]` -/
def P10889676051793706208.Spec : Prop :=
  ∀ n, P10889676051793706208.a n = A288934 (n + 1)

end A288934

/-! ## A288934.P3905330415648075825

`∑[char[A005187(n)+1]+1]`
-/

namespace A288934.P3905330415648075825
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 n + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288934.P3905330415648075825

namespace A288934

/-- `∑[char[A005187(n)+1]+1]` -/
def P3905330415648075825.Spec : Prop :=
  ∀ n, (P3905330415648075825.a n : ℤ) = A288934 (n + 1)

end A288934

/-! ## A288934.P13115296177761405225

`comp[∑[A089080(n+1)]]+1`
-/

namespace A288934.P13115296177761405225
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089080 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288934.P13115296177761405225

namespace A288934

/-- `comp[∑[A089080(n+1)]]+1` -/
def P13115296177761405225.Spec : Prop :=
  ∀ n, (P13115296177761405225.a n : ℤ) = A288934 (n + 1)

end A288934

/-! ## A288934.P7978389154515328174

`∑[floor(a(A053645(n+1)))]` with `a(0)=1, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A288934.P7978389154515328174
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (A053645 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288934.P7978389154515328174

namespace A288934

/-- `∑[floor(a(A053645(n+1)))]` -/
def P7978389154515328174.Spec : Prop :=
  ∀ n, (P7978389154515328174.a n : ℤ) = A288934 (n + 1)

end A288934

/-! ## A288934.P1390299028950243465

`ceil((A080578(n+1)+n)/2)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288934

/-- `ceil((A080578(n+1)+n)/2)` -/
def P1390299028950243465.Spec : Prop :=
  ∀ n, P1390299028950243465.a n = A288934 (n + 1)

theorem P1390299028950243465.correct : P1390299028950243465.Spec := by
  intro n
  simp only [A288934, Nat.add_sub_cancel]

end A288934

/-! ## A288934.P782037630013421079

`comp[3*n+1-A000120(n)]+1`
-/

namespace A288934.P782037630013421079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n + 1 : ℤ) - A000120 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288934.P782037630013421079

namespace A288934

/-- `comp[3*n+1-A000120(n)]+1` -/
def P782037630013421079.Spec : Prop :=
  ∀ n, (P782037630013421079.a n : ℤ) = A288934 (n + 1)

end A288934

/-! ## A288934.P2162644320672315680

`A046699(n+1)%(n+1)+1+n`
-/

namespace A288934.P2162644320672315680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046699 (n + 1)) (n + 1 : ℤ) + 1 + (n : ℤ)

end

end A288934.P2162644320672315680

namespace A288934

/-- `A046699(n+1)%(n+1)+1+n` -/
def P2162644320672315680.Spec : Prop :=
  ∀ n, P2162644320672315680.a n = A288934 (n + 1)

end A288934

/-! ## A288934.P1140873459604475079

`∑[A079559(n)+1]-A079559(n)`
-/

namespace A288934.P1140873459604475079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079559 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A079559 n

end

end A288934.P1140873459604475079

namespace A288934

/-- `∑[A079559(n)+1]-A079559(n)` -/
def P1140873459604475079.Spec : Prop :=
  ∀ n, P1140873459604475079.a n = A288934 (n + 1)

end A288934

/-! ## A288934.P12196105885629091041

`A087156(n+1)+A046699(n+1)`
-/

namespace A288934.P12196105885629091041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087156 (n + 1) + A046699 (n + 1)

end

end A288934.P12196105885629091041

namespace A288934

/-- `A087156(n+1)+A046699(n+1)` -/
def P12196105885629091041.Spec : Prop :=
  ∀ n, P12196105885629091041.a n = A288934 (n + 1)

end A288934

/-! ## A288934.P6530405864090550648

`A318518(A080578(n+1)+1+n)`
-/

namespace A288934.P6530405864090550648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318518 (A080578 (n + 1) + 1 + (n : ℤ)).toNat

end

end A288934.P6530405864090550648

namespace A288934

/-- `A318518(A080578(n+1)+1+n)` -/
def P6530405864090550648.Spec : Prop :=
  ∀ n, P6530405864090550648.a n = A288934 (n + 1)

end A288934

/-! ## A288934.P4734203653833876138

`A046699(n+1)+A057427(n)+n`
-/

namespace A288934.P4734203653833876138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046699 (n + 1) + (A057427 n + (n : ℤ))

end

end A288934.P4734203653833876138

namespace A288934

/-- `A046699(n+1)+A057427(n)+n` -/
def P4734203653833876138.Spec : Prop :=
  ∀ n, P4734203653833876138.a n = A288934 (n + 1)

end A288934

/-! ## A288934.P14219649100242918729

`A308187(n+1)+comp[A005187(n)+n]`
-/

namespace A288934.P14219649100242918729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 n + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308187 (n + 1) + (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)

end

end A288934.P14219649100242918729

namespace A288934

/-- `A308187(n+1)+comp[A005187(n)+n]` -/
def P14219649100242918729.Spec : Prop :=
  ∀ n, P14219649100242918729.a n = A288934 (n + 1)

end A288934

/-! ## A288934.P14018425287879297497

`A108918(A182105(n+1))+A339451(n)+n`
-/

namespace A288934.P14018425287879297497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108918 (A182105 (n + 1)).toNat + (A339451 n + (n : ℤ))

end

end A288934.P14018425287879297497

namespace A288934

/-- `A108918(A182105(n+1))+A339451(n)+n` -/
def P14018425287879297497.Spec : Prop :=
  ∀ n, P14018425287879297497.a n = A288934 (n + 1)

end A288934

/-! ## A288934.P4412369154565054848

`A046699(n+1)+A080578(n+1)-A007843(n)`
-/

namespace A288934.P4412369154565054848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046699 (n + 1) + (A080578 (n + 1) - A007843 n)

end

end A288934.P4412369154565054848

namespace A288934

/-- `A046699(n+1)+A080578(n+1)-A007843(n)` -/
def P4412369154565054848.Spec : Prop :=
  ∀ n, P4412369154565054848.a n = A288934 (n + 1)

end A288934

/-!
# A288936: Fixed point of the mapping 00->0010, 01->011, 10->011, starting with 00.

The programs for A288936, the canonical program `A288936.P17816657402752772345` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288936 has offset 1).

The definition of A288936 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5006 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288936.P7709058166725290143

`Δ[fp[A288938(n+1)]]`
-/

namespace A288936.P7709058166725290143
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288938 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288936.P7709058166725290143

namespace A288936

/-- `Δ[fp[A288938(n+1)]]` -/
def P7709058166725290143.Spec : Prop :=
  ∀ n, P7709058166725290143.a n = A288936 (n + 1)

end A288936

/-! ## A288936.P3924804249691550520

`char[A288938(1+n)-1]`
-/

namespace A288936.P3924804249691550520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288938 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288936.P3924804249691550520

namespace A288936

/-- `char[A288938(1+n)-1]` -/
def P3924804249691550520.Spec : Prop :=
  ∀ n, (P3924804249691550520.a n : ℤ) = A288936 (n + 1)

end A288936

/-! ## A288936.P11651157395196360358

`char[A074764(1+n)+A010054(n)]`
-/

namespace A288936.P11651157395196360358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074764 (1 + n) + A010054 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288936.P11651157395196360358

namespace A288936

/-- `char[A074764(1+n)+A010054(n)]` -/
def P11651157395196360358.Spec : Prop :=
  ∀ n, (P11651157395196360358.a n : ℤ) = A288936 (n + 1)

end A288936

/-! ## A288936.P17816657402752772345

`char[5-A010816(n+1)+n]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A288936

/-- `char[5-A010816(n+1)+n]` -/
def P17816657402752772345.Spec : Prop :=
  ∀ n, (P17816657402752772345.a n : ℤ) = A288936 (n + 1)

theorem P17816657402752772345.correct : P17816657402752772345.Spec := by
  intro n
  simp only [A288936, Nat.add_sub_cancel]

end A288936

/-! ## A288936.P17831168636327793255

`char[A009005(n+1)-A010816(n)]`
-/

namespace A288936.P17831168636327793255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009005 (n + 1) - A010816 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288936.P17831168636327793255

namespace A288936

/-- `char[A009005(n+1)-A010816(n)]` -/
def P17831168636327793255.Spec : Prop :=
  ∀ n, (P17831168636327793255.a n : ℤ) = A288936 (n + 1)

end A288936

/-! ## A288936.P11300329634601096244

`char[gcd(n, A010816(n))+A040000(n)²]`
-/

namespace A288936.P11300329634601096244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (n : ℤ) (A010816 n) : ℤ) + A040000 n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288936.P11300329634601096244

namespace A288936

/-- `char[gcd(n, A010816(n))+A040000(n)²]` -/
def P11300329634601096244.Spec : Prop :=
  ∀ n, (P11300329634601096244.a n : ℤ) = A288936 (n + 1)

end A288936

/-! ## A288936.P15002375565003521982

`A037126(n+1-4%A061555(n+1))%2`
-/

namespace A288936.P15002375565003521982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037126 ((n + 1 : ℤ) - Int.tmod 4 (A061555 (n + 1))).toNat) 2

end

end A288936.P15002375565003521982

namespace A288936

/-- `A037126(n+1-4%A061555(n+1))%2` -/
def P15002375565003521982.Spec : Prop :=
  ∀ n, P15002375565003521982.a n = A288936 (n + 1)

end A288936

/-!
# A288937: Positions of 0 in A288936; complement of A288938.

The programs for A288937, the canonical program `A288937.P6300232724342491539` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288937 has offset 1).

The definition of A288937 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1749 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288937.P6300232724342491539

`∑[1+a(n-1)]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=1, a(4)=3, a(5)=3`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288937

/-- `∑[1+a(n-1)]` -/
def P6300232724342491539.Spec : Prop :=
  ∀ n, (P6300232724342491539.a n : ℤ) = A288937 (n + 1)

theorem P6300232724342491539.correct : P6300232724342491539.Spec := by
  intro n
  simp only [A288937, Nat.add_sub_cancel]

end A288937

/-! ## A288937.P12441364484373852975

`a(n-1)-2+n` with `a(0)=1, a(1)=2, a(2)=4, a(3)=5, a(4)=8`
-/

namespace A288937.P12441364484373852975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4, 5, 8] fun n a =>
  a (n - 1) - 2 + (n : ℤ)

end

end A288937.P12441364484373852975

namespace A288937

/-- `a(n-1)-2+n` -/
def P12441364484373852975.Spec : Prop :=
  ∀ n, P12441364484373852975.a n = A288937 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12441364484373852975.correct : P12441364484373852975.Spec := by
  sequence_tactic Tactics.keepers_merged [A288937] [A288937.P12441364484373852975.a, A288937.P6300232724342491539.f1, A288937.P6300232724342491539.a] []

end A288937

/-! ## A288937.P2647015827396185919

`a(n-1)-(2-n)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=5, a(4)=8`
-/

namespace A288937.P2647015827396185919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4, 5, 8] fun n a =>
  a (n - 1) - (2 - (n : ℤ))

end

end A288937.P2647015827396185919

namespace A288937

/-- `a(n-1)-(2-n)` -/
def P2647015827396185919.Spec : Prop :=
  ∀ n, P2647015827396185919.a n = A288937 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2647015827396185919.correct : P2647015827396185919.Spec := by
  sequence_tactic Tactics.keepers_merged [A288937] [A288937.P2647015827396185919.a, A288937.P6300232724342491539.f1, A288937.P6300232724342491539.a] []

end A288937

/-! ## A288937.P2243813247468294881

`A022856(n+1)+1-A142150(A051698(n))+n`
-/

namespace A288937.P2243813247468294881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022856 (n + 1) + (1 - A142150 (A051698 n).toNat + (n : ℤ))

end

end A288937.P2243813247468294881

namespace A288937

/-- `A022856(n+1)+1-A142150(A051698(n))+n` -/
def P2243813247468294881.Spec : Prop :=
  ∀ n, P2243813247468294881.a n = A288937 (n + 1)

end A288937

/-! ## A288937.P12790417609910191072

`∑[A048865(A161346(n+1))]`
-/

namespace A288937.P12790417609910191072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048865 (A161346 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288937.P12790417609910191072

namespace A288937

/-- `∑[A048865(A161346(n+1))]` -/
def P12790417609910191072.Spec : Prop :=
  ∀ n, P12790417609910191072.a n = A288937 (n + 1)

end A288937

/-! ## A288937.P1929208976467584677

`∑[A077028(record[A106247(n)])]`
-/

namespace A288937.P1929208976467584677
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106247 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077028 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288937.P1929208976467584677

namespace A288937

/-- `∑[A077028(record[A106247(n)])]` -/
def P1929208976467584677.Spec : Prop :=
  ∀ n, P1929208976467584677.a n = A288937 (n + 1)

end A288937

/-! ## A288937.P8896105499230740801

`lt[A288936(n+1), 1]+1`
-/

namespace A288937.P8896105499230740801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288936 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288937.P8896105499230740801

namespace A288937

/-- `lt[A288936(n+1), 1]+1` -/
def P8896105499230740801.Spec : Prop :=
  ∀ n, (P8896105499230740801.a n : ℤ) = A288937 (n + 1)

end A288937

/-! ## A288937.P17187309253442317650

`lt[n*A288936(A028310(n)), n]`
-/

namespace A288937.P17187309253442317650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A288936 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A288937.P17187309253442317650

namespace A288937

/-- `lt[n*A288936(A028310(n)), n]` -/
def P17187309253442317650.Spec : Prop :=
  ∀ n, (P17187309253442317650.a n : ℤ) = A288937 (n + 1)

end A288937

/-! ## A288937.P7952716966287821690

`A083920(A022856(n+2))+n+1`
-/

namespace A288937.P7952716966287821690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083920 (A022856 (n + 2)).toNat + (n + 1 : ℤ)

end

end A288937.P7952716966287821690

namespace A288937

/-- `A083920(A022856(n+2))+n+1` -/
def P7952716966287821690.Spec : Prop :=
  ∀ n, P7952716966287821690.a n = A288937 (n + 1)

end A288937

/-! ## A288937.P18167138682697200700

`lt[A288936(A028310(n)), A057427(n)]`
-/

namespace A288937.P18167138682697200700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288936 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288937.P18167138682697200700

namespace A288937

/-- `lt[A288936(A028310(n)), A057427(n)]` -/
def P18167138682697200700.Spec : Prop :=
  ∀ n, (P18167138682697200700.a n : ℤ) = A288937 (n + 1)

end A288937

/-! ## A288937.P14842979404263426180

`∑[A137735(n²²%(n+1)²)]`
-/

namespace A288937.P14842979404263426180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137735 ((n ^ 2) ^ 2 % (n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288937.P14842979404263426180

namespace A288937

/-- `∑[A137735(n²²%(n+1)²)]` -/
def P14842979404263426180.Spec : Prop :=
  ∀ n, P14842979404263426180.a n = A288937 (n + 1)

end A288937

/-!
# A288938: Positions of 1 in A288936; complement of A288937.

The programs for A288938, the canonical program `A288938.P12567615716509248264` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288938 has offset 1).

The definition of A288938 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288938.P12567615716509248264

`comp[∑[char[2]+n]+1]+3`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288938

/-- `comp[∑[char[2]+n]+1]+3` -/
def P12567615716509248264.Spec : Prop :=
  ∀ n, (P12567615716509248264.a n : ℤ) = A288938 (n + 1)

theorem P12567615716509248264.correct : P12567615716509248264.Spec := by
  intro n
  simp only [A288938, Nat.add_sub_cancel]

end A288938

/-! ## A288938.P17022570834898485386

`eq[1, A288936(abs(1-n)+1)]`
-/

namespace A288938.P17022570834898485386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288936 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288938.P17022570834898485386

namespace A288938

/-- `eq[1, A288936(abs(1-n)+1)]` -/
def P17022570834898485386.Spec : Prop :=
  ∀ n, (P17022570834898485386.a n : ℤ) = A288938 (n + 1)

end A288938

/-! ## A288938.P11146426270247080463

`filter[A344180(n), A288936(#)]`
-/

namespace A288938.P11146426270247080463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288936 (f1 j).toNat = 1) n)

end

end A288938.P11146426270247080463

namespace A288938

/-- `filter[A344180(n), A288936(#)]` -/
def P11146426270247080463.Spec : Prop :=
  ∀ n, P11146426270247080463.a n = A288938 (n + 1)

end A288938

/-! ## A288938.P2630437063712099199

`lt[1-A288936(A028310(n)), A057427(n)]`
-/

namespace A288938.P2630437063712099199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A288936 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288938.P2630437063712099199

namespace A288938

/-- `lt[1-A288936(A028310(n)), A057427(n)]` -/
def P2630437063712099199.Spec : Prop :=
  ∀ n, (P2630437063712099199.a n : ℤ) = A288938 (n + 1)

end A288938

/-! ## A288938.P16599358969588923392

`lt[1, A025581(lt[n, A028276(n)])]`
-/

namespace A288938.P16599358969588923392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028276 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (SequenceMachineLib.nth (fun j => (f3 j : ℤ) < f4 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A288938.P16599358969588923392

namespace A288938

/-- `lt[1, A025581(lt[n, A028276(n)])]` -/
def P16599358969588923392.Spec : Prop :=
  ∀ n, (P16599358969588923392.a n : ℤ) = A288938 (n + 1)

end A288938

/-! ## A288938.P6207517341264539743

`filter[A092942(n+1), A288936(#)]`
-/

namespace A288938.P6207517341264539743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288936 (f1 j).toNat = 1) n)

end

end A288938.P6207517341264539743

namespace A288938

/-- `filter[A092942(n+1), A288936(#)]` -/
def P6207517341264539743.Spec : Prop :=
  ∀ n, P6207517341264539743.a n = A288938 (n + 1)

end A288938

/-! ## A288938.P7563993924802472948

`filter[A133622(n+1), A288936(#)]`
-/

namespace A288938.P7563993924802472948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288936 (f1 j).toNat = 1) n)

end

end A288938.P7563993924802472948

namespace A288938

/-- `filter[A133622(n+1), A288936(#)]` -/
def P7563993924802472948.Spec : Prop :=
  ∀ n, P7563993924802472948.a n = A288938 (n + 1)

end A288938

/-! ## A288938.P12024975264782635421

`filter[A152271(n), A288936(#)]`
-/

namespace A288938.P12024975264782635421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288936 (f1 j).toNat = 1) n)

end

end A288938.P12024975264782635421

namespace A288938

/-- `filter[A152271(n), A288936(#)]` -/
def P12024975264782635421.Spec : Prop :=
  ∀ n, P12024975264782635421.a n = A288938 (n + 1)

end A288938

/-! ## A288938.P3313626695117870466

`filter[A158416(n), A288936(#)]`
-/

namespace A288938.P3313626695117870466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288936 (f1 j).toNat = 1) n)

end

end A288938.P3313626695117870466

namespace A288938

/-- `filter[A158416(n), A288936(#)]` -/
def P3313626695117870466.Spec : Prop :=
  ∀ n, P3313626695117870466.a n = A288938 (n + 1)

end A288938

/-! ## A288938.P2191111170431488483

`filter[A100727(n), A288936(#)]`
-/

namespace A288938.P2191111170431488483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100727 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288936 (f1 j).toNat = 1) n)

end

end A288938.P2191111170431488483

namespace A288938

/-- `filter[A100727(n), A288936(#)]` -/
def P2191111170431488483.Spec : Prop :=
  ∀ n, P2191111170431488483.a n = A288938 (n + 1)

end A288938

/-! ## A288938.P18351588217482880057

`record[(n+1)%A231210(n)²+3]`
-/

namespace A288938.P18351588217482880057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A231210 n ^ 2) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288938.P18351588217482880057

namespace A288938

/-- `record[(n+1)%A231210(n)²+3]` -/
def P18351588217482880057.Spec : Prop :=
  ∀ n, P18351588217482880057.a n = A288938 (n + 1)

end A288938

/-! ## A288938.P7893877231234282626

`filter[A056926(n+1), A288936(#)]`
-/

namespace A288938.P7893877231234282626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288936 (f1 j).toNat = 1) n)

end

end A288938.P7893877231234282626

namespace A288938

/-- `filter[A056926(n+1), A288936(#)]` -/
def P7893877231234282626.Spec : Prop :=
  ∀ n, P7893877231234282626.a n = A288938 (n + 1)

end A288938

/-! ## A288938.P1294190665601594511

`filter[A144112(2*n+1), A288936(#)]`
-/

namespace A288938.P1294190665601594511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144112 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288936 (f1 j).toNat = 1) n)

end

end A288938.P1294190665601594511

namespace A288938

/-- `filter[A144112(2*n+1), A288936(#)]` -/
def P1294190665601594511.Spec : Prop :=
  ∀ n, P1294190665601594511.a n = A288938 (n + 1)

end A288938

/-! ## A288938.P9150755525319614391

`filter[A131033(n+1), A288936(#)]`
-/

namespace A288938.P9150755525319614391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131033 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288936 (f1 j).toNat = 1) n)

end

end A288938.P9150755525319614391

namespace A288938

/-- `filter[A131033(n+1), A288936(#)]` -/
def P9150755525319614391.Spec : Prop :=
  ∀ n, P9150755525319614391.a n = A288938 (n + 1)

end A288938

/-! ## A288938.P2132946676480617049

`filter[A051340(n), A288936(#)]`
-/

namespace A288938.P2132946676480617049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051340 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288936 (f1 j).toNat = 1) n)

end

end A288938.P2132946676480617049

namespace A288938

/-- `filter[A051340(n), A288936(#)]` -/
def P2132946676480617049.Spec : Prop :=
  ∀ n, P2132946676480617049.a n = A288938 (n + 1)

end A288938

/-! ## A288938.P3396668114864979175

`filter[A130296(n+1), A288936(#)]`
-/

namespace A288938.P3396668114864979175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130296 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288936 (f1 j).toNat = 1) n)

end

end A288938.P3396668114864979175

namespace A288938

/-- `filter[A130296(n+1), A288936(#)]` -/
def P3396668114864979175.Spec : Prop :=
  ∀ n, P3396668114864979175.a n = A288938 (n + 1)

end A288938

/-!
# A288939: Nonprime numbers k such that k^6 + k^5 + k^4 + k^3 + k^2 + k + 1 is prime.

The programs for A288939, there is no canonical definition to state claims against.
-/

/-! ## A288939.P10818612427155160859

`filter[A100330(1+n), A005171(#)]`
-/

namespace A288939.P10818612427155160859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100330 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A288939.P10818612427155160859

/-! ## A288939.P8381273903097273296

`∩[A018252(n+1), A100330(n+1)]`
-/

namespace A288939.P8381273903097273296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100330 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288939.P8381273903097273296

/-! ## A288939.P17748119696735762262

`∩[A100330(n+1), A141468(n+1)]`
-/

namespace A288939.P17748119696735762262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288939.P17748119696735762262

/-! ## A288939.P916320987953303097

`floor(root(A194194(n+1), 6))`
-/

namespace A288939.P916320987953303097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A194194 (n + 1) : ℝ) ^ (1 / (6 : ℝ))⌋

end

end A288939.P916320987953303097

/-! ## A288939.P2582768582087914390

`∩[A100330(n+1), A139118(n+1)]`
-/

namespace A288939.P2582768582087914390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139118 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288939.P2582768582087914390

/-! ## A288939.P14514329210117243935

`∩[A056653(n+1), A100330(n+1)]`
-/

namespace A288939.P14514329210117243935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100330 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288939.P14514329210117243935

/-! ## A288939.P9773152215358926365

`record[A005451(A100330(n+1))]`
-/

namespace A288939.P9773152215358926365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005451 (A100330 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288939.P9773152215358926365

/-! ## A288939.P11143503934878397501

`record[A288469(A100330(n+2))]`
-/

namespace A288939.P11143503934878397501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288469 (A100330 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288939.P11143503934878397501

/-!
# A288940: Number of Dyck paths having n (positive) levels and exactly n peaks per level.

The programs for A288940, there is no canonical definition to state claims against.
-/

/-! ## A288940.P18306045304339282904

`A288972(∑[4*n])`
-/

namespace A288940.P18306045304339282904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288972 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A288940.P18306045304339282904

/-!
# A288942: Number A(n,k) of ordered rooted trees with n non-root nodes and all outdegrees <= k; square array A(n,k), n >= 0, k >= 0, read by antidiagonals.

The programs for A288942, there is no canonical definition to state claims against.
-/

/-! ## A288942.P4348096008987332733

`∑{e}[A290547(A294220(n)), #]`
-/

namespace A288942.P4348096008987332733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290547 (A294220 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A288942.P4348096008987332733

/-! ## A288942.P7822963090099518115

`A001222(A036561(A294250(n)))`
-/

namespace A288942.P7822963090099518115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A036561 (A294250 n).toNat).toNat

end

end A288942.P7822963090099518115

/-! ## A288942.P9309565880107243670

`A003056(A000196(A294250(n)²))`
-/

namespace A288942.P9309565880107243670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A000196 (A294250 n ^ 2).toNat).toNat

end

end A288942.P9309565880107243670

/-! ## A288942.P8904140166448468750

`A080934(n)+A011731(A249618(n))`
-/

namespace A288942.P8904140166448468750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080934 n + A011731 (A249618 n).toNat

end

end A288942.P8904140166448468750

/-! ## A288942.P3348023486972403989

`A127321(A214015(n)*A294250(n))`
-/

namespace A288942.P3348023486972403989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127321 (A214015 n * A294250 n).toNat

end

end A288942.P3348023486972403989

/-!
# A288943: Number of independent vertex sets (and vertex covers) in the n-halved cube graph.

The programs for A288943, there is no canonical definition to state claims against.
-/

/-! ## A288943.P1145351023264846981

`A066853(p?[∑[A135318(n)]])`
-/

namespace A288943.P1145351023264846981
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135318 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066853 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A288943.P1145351023264846981

/-! ## A288943.P12929000981941476643

`A060233(A000079(n))+A000272(n)`
-/

namespace A288943.P12929000981941476643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060233 (A000079 n).toNat + A000272 n

end

end A288943.P12929000981941476643

/-!
# A288944: Number of automorphisms in the n-halved cube graph.

The programs for A288944, there is no canonical definition to state claims against.
-/

/-! ## A288944.P7752024611393129315

`A365638(A212293(n+2))`
-/

namespace A288944.P7752024611393129315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365638 (A212293 (n + 2)).toNat

end

end A288944.P7752024611393129315

/-! ## A288944.P4767508249220189132

`(n+1)²/∏{p}[n+1, #]*A088440(2^n*n!)`
-/

namespace A288944.P4767508249220189132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * (A088440 (2 ^ n * Nat.factorial n) : ℚ)

end

end A288944.P4767508249220189132

/-! ## A288944.P9705106578799024037

`A014963(a(n-2))*A002866(n+1)` with `a(0)=1, a(1)=2`
-/

namespace A288944.P9705106578799024037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A014963 (a (n - 2)).toNat * A002866 (n + 1)

end

end A288944.P9705106578799024037

/-!
# A288949: Numbers that are both the sum of two consecutive primes and the sum of two consecutive semiprimes.

The programs for A288949, the canonical program `A288949.P11941882522726558022` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288949 has offset 1).

The definition of A288949 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 806 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288949.P11941882522726558022

`∩[A001043(n+1), A118717(n+1)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A288949

/-- `∩[A001043(n+1), A118717(n+1)]` -/
def P11941882522726558022.Spec : Prop :=
  ∀ n, (P11941882522726558022.a n : ℤ) = A288949 (n + 1)

theorem P11941882522726558022.correct : P11941882522726558022.Spec := by
  intro n
  simp only [A288949, Nat.add_sub_cancel]

end A288949

/-! ## A288949.P12945349360886775447

`∩[A011974(n+1), A118717(n+1)]`
-/

namespace A288949.P12945349360886775447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288949.P12945349360886775447

namespace A288949

/-- `∩[A011974(n+1), A118717(n+1)]` -/
def P12945349360886775447.Spec : Prop :=
  ∀ n, (P12945349360886775447.a n : ℤ) = A288949 (n + 1)

end A288949

/-! ## A288949.P4880308836054178503

`∩[A118717(n+1), A164653(n+1)]`
-/

namespace A288949.P4880308836054178503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118717 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164653 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288949.P4880308836054178503

namespace A288949

/-- `∩[A118717(n+1), A164653(n+1)]` -/
def P4880308836054178503.Spec : Prop :=
  ∀ n, (P4880308836054178503.a n : ℤ) = A288949 (n + 1)

end A288949

/-! ## A288949.P14750720686847141836

`∩[A048974(n+1)+A040976(n+1), A118717(n+1)]`
-/

namespace A288949.P14750720686847141836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048974 (n + 1) + A040976 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288949.P14750720686847141836

namespace A288949

/-- `∩[A048974(n+1)+A040976(n+1), A118717(n+1)]` -/
def P14750720686847141836.Spec : Prop :=
  ∀ n, (P14750720686847141836.a n : ℤ) = A288949 (n + 1)

end A288949

/-! ## A288949.P16495451846467829169

`∩[A000040(n+1)+A000040(n+2), A118717(n+1)]`
-/

namespace A288949.P16495451846467829169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + A000040 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288949.P16495451846467829169

namespace A288949

/-- `∩[A000040(n+1)+A000040(n+2), A118717(n+1)]` -/
def P16495451846467829169.Spec : Prop :=
  ∀ n, (P16495451846467829169.a n : ℤ) = A288949 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16495451846467829169.correct : P16495451846467829169.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288949] [A288949.P16495451846467829169.f1, A288949.P16495451846467829169.f2, A288949.P16495451846467829169.a, A288949.P11941882522726558022.f1, A288949.P11941882522726558022.f2, A288949.P11941882522726558022.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001043, A001043.P18269783162673735460.a, A118717, A118717.P5086267492730795154.a, A001358, A001358.P632087320844056370.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a]

end A288949

/-! ## A288949.P12182400355204499378

`∩[A013634(A008578(n+1)), A118717(n+1)]`
-/

namespace A288949.P12182400355204499378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013634 (A008578 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288949.P12182400355204499378

namespace A288949

/-- `∩[A013634(A008578(n+1)), A118717(n+1)]` -/
def P12182400355204499378.Spec : Prop :=
  ∀ n, (P12182400355204499378.a n : ℤ) = A288949 (n + 1)

end A288949

/-!
# A288950: Number of relaxed compacted binary trees of right height at most one with empty initial and final sequence on level 0.

The programs for A288950, the canonical program `A288950.P13705101439009419497` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288950 has offset 0).

The definition of A288950 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288950.P13705101439009419497

`(n-1)*(2*n-3)/(n-2)*a(n-1)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288950

/-- `(n-1)*(2*n-3)/(n-2)*a(n-1)` -/
def P13705101439009419497.Spec : Prop :=
  ∀ n, P13705101439009419497.a n = (A288950 n : ℚ)

end A288950

/-! ## A288950.P7897528938268088823

`ceil(abs((n-1)*A330797(n))/3)`
-/

namespace A288950.P7897528938268088823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(|((n : ℤ) - 1) * A330797 n| : ℚ) / 3⌉

end

end A288950.P7897528938268088823

namespace A288950

/-- `ceil(abs((n-1)*A330797(n))/3)` -/
def P7897528938268088823.Spec : Prop :=
  ∀ n, P7897528938268088823.a n = A288950 n

end A288950

/-! ## A288950.P4568432457490284653

`A008615(Δ[-∏[a(n-1)+2]])` with `a(0)=1, a(1)=-1`
-/

namespace A288950.P4568432457490284653
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (f1 (n + 1) - f1 n).toNat

end

end A288950.P4568432457490284653

namespace A288950

/-- `A008615(Δ[-∏[a(n-1)+2]])` -/
def P4568432457490284653.Spec : Prop :=
  ∀ n, P4568432457490284653.a n = A288950 n

end A288950

/-!
# A288952: Number of relaxed compacted binary trees of right height at most one with empty sequences between branch nodes on level 0.

The programs for A288952, the canonical program `A288952.P344523750984312940` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288952 has offset 0).

The definition of A288952 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288952.P344523750984312940

`(n-1)*a(n-1)+(n-1)²*a(n-2)` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288952

/-- `(n-1)*a(n-1)+(n-1)²*a(n-2)` -/
def P344523750984312940.Spec : Prop :=
  ∀ n, P344523750984312940.a n = A288952 n

theorem P344523750984312940.correct : P344523750984312940.Spec := by
  intro n
  simp only [A288952]

end A288952

/-! ## A288952.P17619345088716790852

`(n-1)*(a(n-1)+(n-1)*a(n-2))` with `a(0)=1, a(1)=0`
-/

namespace A288952.P17619345088716790852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  ((n : ℤ) - 1) * (a (n - 1) + ((n : ℤ) - 1) * a (n - 2))

end

end A288952.P17619345088716790852

namespace A288952

/-- `(n-1)*(a(n-1)+(n-1)*a(n-2))` -/
def P17619345088716790852.Spec : Prop :=
  ∀ n, P17619345088716790852.a n = A288952 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17619345088716790852.correct : P17619345088716790852.Spec := by
  intro n
  simp only [A288952, Nat.add_sub_cancel, A288952.P17619345088716790852.a, A288952.P344523750984312940.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A288952

/-!
# A288953: Number of relaxed compacted binary trees of right height at most one with minimal sequences between branch nodes except after the last branch node on level 0.

The programs for A288953, there is no canonical definition to state claims against.
-/

/-! ## A288953.P6777984354436577027

`n!+(1-n)²*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A288953.P6777984354436577027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (Nat.factorial n : ℤ) + (1 - (n : ℤ)) ^ 2 * a (n - 2)

end

end A288953.P6777984354436577027

/-! ## A288953.P16010840859826711752

`∏[a(n-1)+1]+a(n-2)/(1-n)^(-2)` with `a(0)=1, a(1)=1`
-/

namespace A288953.P16010840859826711752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) + a (n - 2) / (1 - (n : ℤ) : ℚ) ^ (-2 : ℤ)

end

end A288953.P16010840859826711752

/-! ## A288953.P6893814730458101806

`∏[a(n-1)+1]+(1-n)*(1-n)*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A288953.P6893814730458101806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (1 - (n : ℤ)) * ((1 - (n : ℤ)) * a (n - 2))

end

end A288953.P6893814730458101806

/-!
# A288954: Number of relaxed compacted binary trees of right height at most one with minimal sequences between branch nodes except before the first and after the last branch node on level 0.

The programs for A288954, there is no canonical definition to state claims against.
-/

/-! ## A288954.P17180864868733485921

`A008612(A122869(n!))`
-/

namespace A288954.P17180864868733485921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (A122869 (Nat.factorial n)).toNat

end

end A288954.P17180864868733485921

/-! ## A288954.P9556104868263385367

`A071542(A320813(2*n))`
-/

namespace A288954.P9556104868263385367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071542 (A320813 (2 * n)).toNat

end

end A288954.P9556104868263385367

/-!
# A288955: Integers that are the sum of two consecutive semiprimes, as well as the product of two consecutive semiprimes.

The programs for A288955, there is no canonical definition to state claims against.
-/

/-! ## A288955.P11137729905071546363

`∩[A108190(n+1), A108215(n+1)]`
-/

namespace A288955.P11137729905071546363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108190 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108215 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288955.P11137729905071546363

/-! ## A288955.P18003664362723002380

`∩[A001358(n+1)*A001358(n+2), A108190(n+1)]`
-/

namespace A288955.P18003664362723002380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1) * A001358 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108190 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288955.P18003664362723002380

/-! ## A288955.P6218631114414850166

`∩[A108190(n+1), (A088707(n+2)-1)*A207790(4*n+3)]`
-/

namespace A288955.P6218631114414850166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108190 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A088707 (n + 2) - 1) * A207790 (4 * n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288955.P6218631114414850166

/-!
# A288956: Number of maximal independent vertex sets (and minimal vertex covers) in the n X n king graph.

The programs for A288956, there is no canonical definition to state claims against.
-/

/-! ## A288956.P2093420500859532573

`A332347(∑[4*n]+1)`
-/

namespace A288956.P2093420500859532573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332347 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A288956.P2093420500859532573

/-! ## A288956.P16354837640198312943

`record[A003982(n)*A332347(n+1)]`
-/

namespace A288956.P16354837640198312943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A332347 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288956.P16354837640198312943

/-!
# A288958: Number of cliques in the n X n rook graph.

The programs for A288958, the canonical program `A288958.P12449583964879956290` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288958 has offset 0).

The definition of A288958 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288958.P12449583964879956290

`1+2*n*(2^n-1)-n²`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288958

/-- `1+2*n*(2^n-1)-n²` -/
def P12449583964879956290.Spec : Prop :=
  ∀ n, P12449583964879956290.a n = A288958 n

theorem P12449583964879956290.correct : P12449583964879956290.Spec := by
  intro n
  simp only [A288958]

end A288958

/-! ## A288958.P11986572840684687541

`ogf((1-5x+14x^2-16x^3+4x^4)/(1-7x+19x^2-25x^3+16x^4-4x^5))`
-/

namespace A288958.P11986572840684687541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 14, -16, 4] [1, -7, 19, -25, 16, -4] n

end

end A288958.P11986572840684687541

namespace A288958

/-- `ogf((1-5x+14x^2-16x^3+4x^4)/(1-7x+19x^2-25x^3+16x^4-4x^5))` -/
def P11986572840684687541.Spec : Prop :=
  ∀ n, P11986572840684687541.a n = A288958 n

/-- Found by the tactic `generating_function`. -/
theorem P11986572840684687541.correct : P11986572840684687541.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288958, Nat.add_sub_cancel, A288958.P11986572840684687541.a, A288958.P12449583964879956290.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288958

/-! ## A288958.P16876814828237353189

`xor(n+1, ∑[2^n])*n+1`
-/

namespace A288958.P16876814828237353189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) (∑ j ∈ Finset.range (n + 1), f1 j) * n + 1

end

end A288958.P16876814828237353189

namespace A288958

/-- `xor(n+1, ∑[2^n])*n+1` -/
def P16876814828237353189.Spec : Prop :=
  ∀ n, (P16876814828237353189.a n : ℤ) = A288958 n

end A288958

/-! ## A288958.P7802632938305648527

`∑{#}[n, (n-#)*2^#]*n+1`
-/

namespace A288958.P7802632938305648527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), ((n : ℤ) - (k : ℤ)) * (2 ^ k : ℤ)) * (n : ℤ) + 1

end

end A288958.P7802632938305648527

namespace A288958

/-- `∑{#}[n, (n-#)*2^#]*n+1` -/
def P7802632938305648527.Spec : Prop :=
  ∀ n, P7802632938305648527.a n = A288958 n

end A288958

/-! ## A288958.P12274765796119082788

`∑[1+2*a(n-1)]*n+1` with `a(0)=0`
-/

namespace A288958.P12274765796119082788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  1 + 2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * n + 1

end

end A288958.P12274765796119082788

namespace A288958

/-- `∑[1+2*a(n-1)]*n+1` -/
def P12274765796119082788.Spec : Prop :=
  ∀ n, (P12274765796119082788.a n : ℤ) = A288958 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12274765796119082788.correct : P12274765796119082788.Spec := by
  sequence_tactic Tactics.keepers_merged [A288958] [A288958.P12274765796119082788.f1, A288958.P12274765796119082788.a, A288958.P12449583964879956290.a] []

end A288958

/-! ## A288958.P3121633317625884139

`∑[1+A052749(n+1)]`
-/

namespace A288958.P3121633317625884139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A052749 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288958.P3121633317625884139

namespace A288958

/-- `∑[1+A052749(n+1)]` -/
def P3121633317625884139.Spec : Prop :=
  ∀ n, P3121633317625884139.a n = A288958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3121633317625884139.correct : P3121633317625884139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288958] [A288958.P3121633317625884139.f1, A288958.P3121633317625884139.a, A288958.P12449583964879956290.a] [A052749, A052749.P16099799847530305114.a]

end A288958

/-! ## A288958.P13676231585926402655

`A213569(n)+a(n-1)` with `a(0)=1`
-/

namespace A288958.P13676231585926402655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A213569 n + a (n - 1)

end

end A288958.P13676231585926402655

namespace A288958

/-- `A213569(n)+a(n-1)` -/
def P13676231585926402655.Spec : Prop :=
  ∀ n, P13676231585926402655.a n = A288958 n

/-- Found by the tactic `recursion_induction_references`. -/
theorem P13676231585926402655.correct : P13676231585926402655.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A288958, Nat.add_sub_cancel, A288958.P13676231585926402655.a, A288958.P12449583964879956290.a, A213569, A213569.P17228227837292811730.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A288958, Nat.add_sub_cancel, A288958.P13676231585926402655.a, A288958.P12449583964879956290.a, A213569, A213569.P17228227837292811730.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288958

/-! ## A288958.P11608416592223081849

`∑[A058966(n+3)-comp[2*(n+1)]]`
-/

namespace A288958.P11608416592223081849
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058966 (n + 3) - (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288958.P11608416592223081849

namespace A288958

/-- `∑[A058966(n+3)-comp[2*(n+1)]]` -/
def P11608416592223081849.Spec : Prop :=
  ∀ n, P11608416592223081849.a n = A288958 n

end A288958

/-! ## A288958.P8588837995475063508

`∑[A213569(A028310(n))]`
-/

namespace A288958.P8588837995475063508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213569 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288958.P8588837995475063508

namespace A288958

/-- `∑[A213569(A028310(n))]` -/
def P8588837995475063508.Spec : Prop :=
  ∀ n, P8588837995475063508.a n = A288958 n

end A288958

/-! ## A288958.P815680515071230270

`xor(A123968(n+1), A163383(n+1))`
-/

namespace A288958.P815680515071230270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A123968 (n + 1)) (A163383 (n + 1))

end

end A288958.P815680515071230270

namespace A288958

/-- `xor(A123968(n+1), A163383(n+1))` -/
def P815680515071230270.Spec : Prop :=
  ∀ n, P815680515071230270.a n = A288958 n

end A288958

/-! ## A288958.P15733361429864415059

`∑{#}[n, 2*n*C(n, #+1)-(n-1)]`
-/

namespace A288958.P15733361429864415059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((2 * n * Nat.choose n (k + 1) : ℤ) - ((n : ℤ) - 1))

end

end A288958.P15733361429864415059

namespace A288958

/-- `∑{#}[n, 2*n*C(n, #+1)-(n-1)]` -/
def P15733361429864415059.Spec : Prop :=
  ∀ n, P15733361429864415059.a n = A288958 n

end A288958

/-!
# A288959: a(n) = n^2*(n^2 - 1)^2/2.

The programs for A288959, the canonical program `A288959.P9427042772061411573` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288959 has offset 1).

The definition of A288959 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A288959.anchor (n : ℕ) : (A288959 (n + 1) : ℚ) = (((n + 1) ^ 2 : ℤ) * (((n + 1) ^ 2 : ℤ) - 1) ^ 2 : ℚ) / 2` in `Proof.A288.A288959`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288959.P9427042772061411573

`(n+1)²*((n+1)²-1)²/2`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288959

/-- `(n+1)²*((n+1)²-1)²/2` -/
def P9427042772061411573.Spec : Prop :=
  ∀ n, P9427042772061411573.a n = (A288959 (n + 1) : ℚ)

end A288959

/-! ## A288959.P18242266231089328744

`ogf((18x+162x^2+162x^3+18x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A288959.P18242266231089328744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 18, 162, 162, 18] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A288959.P18242266231089328744

namespace A288959

/-- `ogf((18x+162x^2+162x^3+18x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P18242266231089328744.Spec : Prop :=
  ∀ n, P18242266231089328744.a n = A288959 (n + 1)

end A288959

/-! ## A288959.P3335643611854852030

`18*C(n+2, 3)²`
-/

namespace A288959.P3335643611854852030
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18 * Nat.choose (n + 2) 3 ^ 2

end

end A288959.P3335643611854852030

namespace A288959

/-- `18*C(n+2, 3)²` -/
def P3335643611854852030.Spec : Prop :=
  ∀ n, (P3335643611854852030.a n : ℤ) = A288959 (n + 1)

end A288959

/-! ## A288959.P3332282530590321433

`2*Δ[C(∑[n], 2)]²`
-/

namespace A288959.P3332282530590321433
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A288959.P3332282530590321433

namespace A288959

/-- `2*Δ[C(∑[n], 2)]²` -/
def P3332282530590321433.Spec : Prop :=
  ∀ n, P3332282530590321433.a n = A288959 (n + 1)

end A288959

/-! ## A288959.P17544951494708280265

`2*Δ[C(∑[n], 2)]^2`
-/

namespace A288959.P17544951494708280265
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A288959.P17544951494708280265

namespace A288959

/-- `2*Δ[C(∑[n], 2)]^2` -/
def P17544951494708280265.Spec : Prop :=
  ∀ n, P17544951494708280265.a n = A288959 (n + 1)

end A288959

/-! ## A288959.P15995918017315698689

`2*(∑[xor(n, -1)]*n)²`
-/

namespace A288959.P15995918017315698689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((∑ j ∈ Finset.range (n + 1), f1 j) * (n : ℤ)) ^ 2

end

end A288959.P15995918017315698689

namespace A288959

/-- `2*(∑[xor(n, -1)]*n)²` -/
def P15995918017315698689.Spec : Prop :=
  ∀ n, P15995918017315698689.a n = A288959 (n + 1)

end A288959

/-! ## A288959.P1085268876487170220

`∑[∑[a(n-1)+6]]²/2` with `a(0)=0`
-/

namespace A288959.P1085268876487170220
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 (n - 1) + 6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℚ) / 2

end

end A288959.P1085268876487170220

namespace A288959

/-- `∑[∑[a(n-1)+6]]²/2` -/
def P1085268876487170220.Spec : Prop :=
  ∀ n, P1085268876487170220.a n = (A288959 (n + 1) : ℚ)

end A288959

/-! ## A288959.P3091754311842989335

`lcm(n+1, n*(n+2))²/2`
-/

namespace A288959.P3091754311842989335
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 1) (n * (n + 2)) ^ 2 : ℚ) / 2

end

end A288959.P3091754311842989335

namespace A288959

/-- `lcm(n+1, n*(n+2))²/2` -/
def P3091754311842989335.Spec : Prop :=
  ∀ n, P3091754311842989335.a n = (A288959 (n + 1) : ℚ)

end A288959

/-! ## A288959.P7190313267229681574

`A004282(n)*A008458(n)`
-/

namespace A288959.P7190313267229681574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004282 n * A008458 n

end

end A288959.P7190313267229681574

namespace A288959

/-- `A004282(n)*A008458(n)` -/
def P7190313267229681574.Spec : Prop :=
  ∀ n, P7190313267229681574.a n = A288959 (n + 1)

end A288959

/-! ## A288959.P4865320978451345711

`A004282(n)*A008588(n)`
-/

namespace A288959.P4865320978451345711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004282 n * A008588 n

end

end A288959.P4865320978451345711

namespace A288959

/-- `A004282(n)*A008588(n)` -/
def P4865320978451345711.Spec : Prop :=
  ∀ n, P4865320978451345711.a n = A288959 (n + 1)

end A288959

/-! ## A288959.P15798470384840241209

`A004320(n)*A028896(n)`
-/

namespace A288959.P15798470384840241209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004320 n * A028896 n

end

end A288959.P15798470384840241209

namespace A288959

/-- `A004320(n)*A028896(n)` -/
def P15798470384840241209.Spec : Prop :=
  ∀ n, P15798470384840241209.a n = A288959 (n + 1)

end A288959

/-! ## A288959.P1882979643339796162

`A006002(n)*A152619(n)`
-/

namespace A288959.P1882979643339796162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006002 n * A152619 n

end

end A288959.P1882979643339796162

namespace A288959

/-- `A006002(n)*A152619(n)` -/
def P1882979643339796162.Spec : Prop :=
  ∀ n, P1882979643339796162.a n = A288959 (n + 1)

end A288959

/-! ## A288959.P1659809304647606644

`A005563(n)*A083374(n+1)`
-/

namespace A288959.P1659809304647606644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n * A083374 (n + 1)

end

end A288959.P1659809304647606644

namespace A288959

/-- `A005563(n)*A083374(n+1)` -/
def P1659809304647606644.Spec : Prop :=
  ∀ n, P1659809304647606644.a n = A288959 (n + 1)

end A288959

/-! ## A288959.P5489132044350969198

`A002411(n)*A114364(n+1)`
-/

namespace A288959.P5489132044350969198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002411 n * A114364 (n + 1)

end

end A288959.P5489132044350969198

namespace A288959

/-- `A002411(n)*A114364(n+1)` -/
def P5489132044350969198.Spec : Prop :=
  ∀ n, P5489132044350969198.a n = A288959 (n + 1)

end A288959

/-! ## A288959.P2336289276853187286

`A000217(n)*A047929(n+2)`
-/

namespace A288959.P2336289276853187286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n * A047929 (n + 2)

end

end A288959.P2336289276853187286

namespace A288959

/-- `A000217(n)*A047929(n+2)` -/
def P2336289276853187286.Spec : Prop :=
  ∀ n, P2336289276853187286.a n = A288959 (n + 1)

end A288959

/-! ## A288959.P3659112827752292726

`A047927(n+2)*A253145(n)`
-/

namespace A288959.P3659112827752292726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047927 (n + 2) * A253145 n

end

end A288959.P3659112827752292726

namespace A288959

/-- `A047927(n+2)*A253145(n)` -/
def P3659112827752292726.Spec : Prop :=
  ∀ n, P3659112827752292726.a n = A288959 (n + 1)

end A288959

/-! ## A288959.P13790860163831866534

`2*A004320(n)*A045943(n)`
-/

namespace A288959.P13790860163831866534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004320 n * A045943 n

end

end A288959.P13790860163831866534

namespace A288959

/-- `2*A004320(n)*A045943(n)` -/
def P13790860163831866534.Spec : Prop :=
  ∀ n, P13790860163831866534.a n = A288959 (n + 1)

end A288959

/-! ## A288959.P2054975837434346201

`A178208(n+1)+A109764(n+1)`
-/

namespace A288959.P2054975837434346201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178208 (n + 1) + A109764 (n + 1)

end

end A288959.P2054975837434346201

namespace A288959

/-- `A178208(n+1)+A109764(n+1)` -/
def P2054975837434346201.Spec : Prop :=
  ∀ n, P2054975837434346201.a n = A288959 (n + 1)

end A288959

/-! ## A288959.P864929300849956900

`A047929(n+2)*A179865(n+1)`
-/

namespace A288959.P864929300849956900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047929 (n + 2) * A179865 (n + 1)

end

end A288959.P864929300849956900

namespace A288959

/-- `A047929(n+2)*A179865(n+1)` -/
def P864929300849956900.Spec : Prop :=
  ∀ n, P864929300849956900.a n = A288959 (n + 1)

end A288959

/-! ## A288959.P13275926439140411307

`3*A179058(n+2)`
-/

namespace A288959.P13275926439140411307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A179058 (n + 2)

end

end A288959.P13275926439140411307

namespace A288959

/-- `3*A179058(n+2)` -/
def P13275926439140411307.Spec : Prop :=
  ∀ n, P13275926439140411307.a n = A288959 (n + 1)

end A288959

/-!
# A288960: Number of 6-cycles in the n X n rook graph.

The programs for A288960, the canonical program `A288960.P2204014479351274338` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288960 has offset 1).

The definition of A288960 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288960.P12146022817633239335

`ogf((60x^2+768x^3+96x^4-96x^5+12x^6)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`
-/

namespace A288960.P12146022817633239335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 60, 768, 96, -96, 12] [1, -8, 28, -56, 70, -56, 28, -8, 1] n

end

end A288960.P12146022817633239335

namespace A288960

/-- `ogf((60x^2+768x^3+96x^4-96x^5+12x^6)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P12146022817633239335.Spec : Prop :=
  ∀ n, P12146022817633239335.a n = A288960 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12146022817633239335.correct : P12146022817633239335.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288960, Nat.add_sub_cancel, A288960.P12146022817633239335.a, A288960.P2204014479351274338.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A288960

/-! ## A288960.P2204014479351274338

`C(n+1, 3)*(n+1)*(n+3)*((n+1)²+2*(n+1)-11)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288960

/-- `C(n+1, 3)*(n+1)*(n+3)*((n+1)²+2*(n+1)-11)` -/
def P2204014479351274338.Spec : Prop :=
  ∀ n, P2204014479351274338.a n = A288960 (n + 1)

theorem P2204014479351274338.correct : P2204014479351274338.Spec := by
  intro n
  simp only [A288960, Nat.add_sub_cancel]

end A288960

/-! ## A288960.P4870999757526351004

`n*(n-1)*(n+1)²*(n+3)*((n+1)²+2*(n+1)-11)/6`
-/

namespace A288960.P4870999757526351004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((n : ℤ) - 1) * ((n + 1) ^ 2 : ℤ) * (n + 3 : ℤ) * (((n + 1) ^ 2 + 2 * (n + 1) : ℤ) - 11) : ℚ) / 6

end

end A288960.P4870999757526351004

namespace A288960

/-- `n*(n-1)*(n+1)²*(n+3)*((n+1)²+2*(n+1)-11)/6` -/
def P4870999757526351004.Spec : Prop :=
  ∀ n, P4870999757526351004.a n = (A288960 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4870999757526351004.correct : P4870999757526351004.Spec := by
  intro n
  simp only [A288960, Nat.add_sub_cancel, A288960.P4870999757526351004.a, A288960.P2204014479351274338.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288960

/-!
# A288961: Number of 3-cycles in the n X n rook graph.

The programs for A288961, the canonical program `A288961.P15671612016636585479` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288961 has offset 1).

The definition of A288961 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288961.P15671612016636585479

`2*(n+1)*C(n+1, 3)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288961

/-- `2*(n+1)*C(n+1, 3)` -/
def P15671612016636585479.Spec : Prop :=
  ∀ n, (P15671612016636585479.a n : ℤ) = A288961 (n + 1)

theorem P15671612016636585479.correct : P15671612016636585479.Spec := by
  intro n
  simp only [A288961, Nat.add_sub_cancel]

end A288961

/-! ## A288961.P5878437666742264581

`(n+1)²*n*(n-1)/3`
-/

namespace A288961.P5878437666742264581
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 * n : ℤ) * ((n : ℤ) - 1) : ℚ) / 3

end

end A288961.P5878437666742264581

namespace A288961

/-- `(n+1)²*n*(n-1)/3` -/
def P5878437666742264581.Spec : Prop :=
  ∀ n, P5878437666742264581.a n = (A288961 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5878437666742264581.correct : P5878437666742264581.Spec := by
  intro n
  simp only [A288961, Nat.add_sub_cancel, A288961.P5878437666742264581.a, A288961.P15671612016636585479.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288961

/-! ## A288961.P8509513639157694810

`ogf((6x^2+2x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A288961.P8509513639157694810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 6, 2] [1, -5, 10, -10, 5, -1] n

end

end A288961.P8509513639157694810

namespace A288961

/-- `ogf((6x^2+2x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P8509513639157694810.Spec : Prop :=
  ∀ n, P8509513639157694810.a n = A288961 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8509513639157694810.correct : P8509513639157694810.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288961, Nat.add_sub_cancel, A288961.P8509513639157694810.a, A288961.P15671612016636585479.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A288961

/-! ## A288961.P11302054131704788835

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=6, a(3)=32, a(4)=100`
-/

namespace A288961.P11302054131704788835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 6, 32, 100] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A288961.P11302054131704788835

namespace A288961

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P11302054131704788835.Spec : Prop :=
  ∀ n, P11302054131704788835.a n = A288961 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11302054131704788835.correct : P11302054131704788835.Spec := by
  sequence_tactic Tactics.keepers_merged [A288961] [A288961.P11302054131704788835.a, A288961.P15671612016636585479.a] []

end A288961

/-! ## A288961.P10503192228237404858

`∑[2*Δ[C(n, 3)*n]]`
-/

namespace A288961.P10503192228237404858
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288961.P10503192228237404858

namespace A288961

/-- `∑[2*Δ[C(n, 3)*n]]` -/
def P10503192228237404858.Spec : Prop :=
  ∀ n, P10503192228237404858.a n = A288961 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P10503192228237404858.correct : P10503192228237404858.Spec := by
  sequence_tactic Tactics.offset_window_closers [A288961] [A288961.P10503192228237404858.f2, A288961.P10503192228237404858.f1, A288961.P10503192228237404858.a, A288961.P15671612016636585479.a] []

end A288961

/-! ## A288961.P9098643200705907259

`∑[C(Δ[n²], 3)-n²]`
-/

namespace A288961.P9098643200705907259
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat 3 : ℤ) - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288961.P9098643200705907259

namespace A288961

/-- `∑[C(Δ[n²], 3)-n²]` -/
def P9098643200705907259.Spec : Prop :=
  ∀ n, P9098643200705907259.a n = A288961 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9098643200705907259.correct : P9098643200705907259.Spec := by
  sequence_tactic Tactics.offset_window_closers [A288961] [A288961.P9098643200705907259.f2, A288961.P9098643200705907259.f1, A288961.P9098643200705907259.a, A288961.P15671612016636585479.a] []

end A288961

/-! ## A288961.P16690624634371395683

`(1+n)*∑[2*C(n, 2)]`
-/

namespace A288961.P16690624634371395683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A288961.P16690624634371395683

namespace A288961

/-- `(1+n)*∑[2*C(n, 2)]` -/
def P16690624634371395683.Spec : Prop :=
  ∀ n, (P16690624634371395683.a n : ℤ) = A288961 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16690624634371395683.correct : P16690624634371395683.Spec := by
  sequence_tactic Tactics.keepers_merged [A288961] [A288961.P16690624634371395683.f1, A288961.P16690624634371395683.a, A288961.P15671612016636585479.a] []

end A288961

/-! ## A288961.P12202303093017472910

`2*C(n+1, 3)*(n+1)`
-/

namespace A288961.P12202303093017472910
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (n + 1) 3 * (n + 1)

end

end A288961.P12202303093017472910

namespace A288961

/-- `2*C(n+1, 3)*(n+1)` -/
def P12202303093017472910.Spec : Prop :=
  ∀ n, (P12202303093017472910.a n : ℤ) = A288961 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P12202303093017472910.correct : P12202303093017472910.Spec := by
  intro n
  simp only [A288961, Nat.add_sub_cancel, A288961.P12202303093017472910.a, A288961.P15671612016636585479.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A288961

/-! ## A288961.P11897165107394979241

`lcm(2, (n+1)*∑[n²-n])`
-/

namespace A288961.P11897165107394979241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 ((n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A288961.P11897165107394979241

namespace A288961

/-- `lcm(2, (n+1)*∑[n²-n])` -/
def P11897165107394979241.Spec : Prop :=
  ∀ n, (P11897165107394979241.a n : ℤ) = A288961 (n + 1)

end A288961

/-! ## A288961.P15972892843474247113

`∑[∑[∑[a(n-1)+8]]]` with `a(0)=0, a(1)=0, a(2)=6`
-/

namespace A288961.P15972892843474247113
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 6] fun n f3 =>
  f3 (n - 1) + 8

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288961.P15972892843474247113

namespace A288961

/-- `∑[∑[∑[a(n-1)+8]]]` -/
def P15972892843474247113.Spec : Prop :=
  ∀ n, (P15972892843474247113.a n : ℤ) = A288961 (n + 1)

end A288961

/-! ## A288961.P17199843580215645189

`A071238(n)-∑[n]`
-/

namespace A288961.P17199843580215645189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071238 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A288961.P17199843580215645189

namespace A288961

/-- `A071238(n)-∑[n]` -/
def P17199843580215645189.Spec : Prop :=
  ∀ n, P17199843580215645189.a n = A288961 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17199843580215645189.correct : P17199843580215645189.Spec := by
  sequence_tactic Tactics.window7_closers_references [A288961] [A288961.P17199843580215645189.f1, A288961.P17199843580215645189.a, A288961.P15671612016636585479.a] [A071238, A071238.P11801495092130521963.a]

end A288961

/-! ## A288961.P1402930310129188179

`∑[A000447(n)-n²]`
-/

namespace A288961.P1402930310129188179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000447 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288961.P1402930310129188179

namespace A288961

/-- `∑[A000447(n)-n²]` -/
def P1402930310129188179.Spec : Prop :=
  ∀ n, P1402930310129188179.a n = A288961 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1402930310129188179.correct : P1402930310129188179.Spec := by
  sequence_tactic Tactics.window7_closers_references [A288961] [A288961.P1402930310129188179.f1, A288961.P1402930310129188179.a, A288961.P15671612016636585479.a] [A000447, A000447.P17250821094733215500.a]

end A288961

/-! ## A288961.P16492522516861808409

`(n+1)*sqrt(A169801(n))`
-/

namespace A288961.P16492522516861808409
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * Real.sqrt (A169801 n : ℝ)

end

end A288961.P16492522516861808409

namespace A288961

/-- `(n+1)*sqrt(A169801(n))` -/
def P16492522516861808409.Spec : Prop :=
  ∀ n, P16492522516861808409.a n = (A288961 (n + 1) : ℝ)

end A288961

/-! ## A288961.P9048561576926561948

`∑[n]+A330700(n)-n`
-/

namespace A288961.P9048561576926561948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A330700 n - (n : ℤ))

end

end A288961.P9048561576926561948

namespace A288961

/-- `∑[n]+A330700(n)-n` -/
def P9048561576926561948.Spec : Prop :=
  ∀ n, P9048561576926561948.a n = A288961 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9048561576926561948.correct : P9048561576926561948.Spec := by
  sequence_tactic Tactics.window7_closers_references [A288961] [A288961.P9048561576926561948.f1, A288961.P9048561576926561948.a, A288961.P15671612016636585479.a] [A330700, A330700.P12653418778755895606.a]

end A288961

/-! ## A288961.P1273307925799306334

`A014820(n)-(n+1)^3`
-/

namespace A288961.P1273307925799306334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014820 n - ((n + 1) ^ 3 : ℤ)

end

end A288961.P1273307925799306334

namespace A288961

/-- `A014820(n)-(n+1)^3` -/
def P1273307925799306334.Spec : Prop :=
  ∀ n, P1273307925799306334.a n = A288961 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1273307925799306334.correct : P1273307925799306334.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288961] [A288961.P1273307925799306334.a, A288961.P15671612016636585479.a] [A014820, A014820.P5934791679457644204.a]

end A288961

/-! ## A288961.P507036961451113148

`A135036(n)+a(n-1)` with `a(0)=0`
-/

namespace A288961.P507036961451113148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A135036 n + a (n - 1)

end

end A288961.P507036961451113148

namespace A288961

/-- `A135036(n)+a(n-1)` -/
def P507036961451113148.Spec : Prop :=
  ∀ n, P507036961451113148.a n = A288961 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P507036961451113148.correct : P507036961451113148.Spec := by
  sequence_tactic Tactics.window7_closers_references [A288961] [A288961.P507036961451113148.a, A288961.P15671612016636585479.a] [A135036, A135036.P12580897130464135907.a]

end A288961

/-! ## A288961.P963959887846074303

`(n+1)*(A006527(n)-n)`
-/

namespace A288961.P963959887846074303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A006527 n - (n : ℤ))

end

end A288961.P963959887846074303

namespace A288961

/-- `(n+1)*(A006527(n)-n)` -/
def P963959887846074303.Spec : Prop :=
  ∀ n, P963959887846074303.a n = A288961 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P963959887846074303.correct : P963959887846074303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288961] [A288961.P963959887846074303.a, A288961.P15671612016636585479.a] [A006527, A006527.P9716304181650537426.a]

end A288961

/-! ## A288961.P1123011028473392494

`∑[A100503(n)-(n+1)²]`
-/

namespace A288961.P1123011028473392494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100503 n - ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288961.P1123011028473392494

namespace A288961

/-- `∑[A100503(n)-(n+1)²]` -/
def P1123011028473392494.Spec : Prop :=
  ∀ n, P1123011028473392494.a n = A288961 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1123011028473392494.correct : P1123011028473392494.Spec := by
  sequence_tactic Tactics.window7_closers_references [A288961] [A288961.P1123011028473392494.f1, A288961.P1123011028473392494.a, A288961.P15671612016636585479.a] [A100503, A100503.P12629305892964830372.a]

end A288961

/-! ## A288961.P4929571526255696934

`∑[A030440(n)-(1-n)²]`
-/

namespace A288961.P4929571526255696934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030440 n - (1 - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288961.P4929571526255696934

namespace A288961

/-- `∑[A030440(n)-(1-n)²]` -/
def P4929571526255696934.Spec : Prop :=
  ∀ n, P4929571526255696934.a n = A288961 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4929571526255696934.correct : P4929571526255696934.Spec := by
  sequence_tactic Tactics.window7_closers_references [A288961] [A288961.P4929571526255696934.f1, A288961.P4929571526255696934.a, A288961.P15671612016636585479.a] [A030440, A030440.P5099482038178690565.a]

end A288961

/-! ## A288961.P4584695689789987525

`A185355(n+1)-∑[∑[n²]]`
-/

namespace A288961.P4584695689789987525
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185355 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A288961.P4584695689789987525

namespace A288961

/-- `A185355(n+1)-∑[∑[n²]]` -/
def P4584695689789987525.Spec : Prop :=
  ∀ n, P4584695689789987525.a n = A288961 (n + 1)

end A288961

/-!
# A288962: Number of 4-cycles in the n X n rook graph.

The programs for A288962, the canonical program `A288962.P3772563731924344151` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288962 has offset 1).

The definition of A288962 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288962.P3772563731924344151

`ogf((x+3x^2+21x^3+5x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288962

/-- `ogf((x+3x^2+21x^3+5x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P3772563731924344151.Spec : Prop :=
  ∀ n, P3772563731924344151.a n = A288962 (n + 1)

theorem P3772563731924344151.correct : P3772563731924344151.Spec := by
  intro n
  simp only [A288962, Nat.add_sub_cancel]

end A288962

/-! ## A288962.P89656177900927371

`(n+1)²*n*((n+1)²-4*(n+1)+5)/4`
-/

namespace A288962.P89656177900927371
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 * n : ℤ) * (((n + 1) ^ 2 : ℤ) - (4 * (n + 1) : ℤ) + 5) : ℚ) / 4

end

end A288962.P89656177900927371

namespace A288962

/-- `(n+1)²*n*((n+1)²-4*(n+1)+5)/4` -/
def P89656177900927371.Spec : Prop :=
  ∀ n, P89656177900927371.a n = (A288962 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P89656177900927371.correct : P89656177900927371.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288962, Nat.add_sub_cancel, A288962.P89656177900927371.a, A288962.P3772563731924344151.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288962

/-! ## A288962.P4898709652429442754

`(C(n, 2)*n+1)*∑[n]`
-/

namespace A288962.P4898709652429442754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A288962.P4898709652429442754

namespace A288962

/-- `(C(n, 2)*n+1)*∑[n]` -/
def P4898709652429442754.Spec : Prop :=
  ∀ n, (P4898709652429442754.a n : ℤ) = A288962 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4898709652429442754.correct : P4898709652429442754.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288962, Nat.add_sub_cancel, A288962.P4898709652429442754.f1, A288962.P4898709652429442754.a, A288962.P3772563731924344151.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A288962

/-! ## A288962.P10007381401922618284

`(n+1+C(n², 2))/2*n`
-/

namespace A288962.P10007381401922618284
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 + Nat.choose (n ^ 2) 2 : ℚ) / 2 * (n : ℚ)

end

end A288962.P10007381401922618284

namespace A288962

/-- `(n+1+C(n², 2))/2*n` -/
def P10007381401922618284.Spec : Prop :=
  ∀ n, P10007381401922618284.a n = (A288962 (n + 1) : ℚ)

end A288962

/-! ## A288962.P12448980843419717174

`lcm(C(n², 2)+n+1, n)/2`
-/

namespace A288962.P12448980843419717174
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (Nat.choose (n ^ 2) 2 + (n + 1)) n : ℚ) / 2

end

end A288962.P12448980843419717174

namespace A288962

/-- `lcm(C(n², 2)+n+1, n)/2` -/
def P12448980843419717174.Spec : Prop :=
  ∀ n, P12448980843419717174.a n = (A288962 (n + 1) : ℚ)

end A288962

/-! ## A288962.P12220430560111738486

`(1+n*C(n, 2))/2*(n+1)*n`
-/

namespace A288962.P12220430560111738486
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n * Nat.choose n 2 : ℚ) / 2 * (n + 1 : ℚ) * (n : ℚ)

end

end A288962.P12220430560111738486

namespace A288962

/-- `(1+n*C(n, 2))/2*(n+1)*n` -/
def P12220430560111738486.Spec : Prop :=
  ∀ n, P12220430560111738486.a n = (A288962 (n + 1) : ℚ)

end A288962

/-! ## A288962.P13470118192691392596

`(C(n+1, 2)*n+1)*C(n, 2)+n`
-/

namespace A288962.P13470118192691392596
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) 2 * n + 1) * Nat.choose n 2 + n

end

end A288962.P13470118192691392596

namespace A288962

/-- `(C(n+1, 2)*n+1)*C(n, 2)+n` -/
def P13470118192691392596.Spec : Prop :=
  ∀ n, (P13470118192691392596.a n : ℤ) = A288962 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13470118192691392596.correct : P13470118192691392596.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288962, Nat.add_sub_cancel, A288962.P13470118192691392596.a, A288962.P3772563731924344151.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A288962

/-! ## A288962.P6349227209410398575

`∑[n]+A321672(n)/2`
-/

namespace A288962.P6349227209410398575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) + (A321672 n : ℚ) / 2

end

end A288962.P6349227209410398575

namespace A288962

/-- `∑[n]+A321672(n)/2` -/
def P6349227209410398575.Spec : Prop :=
  ∀ n, P6349227209410398575.a n = (A288962 (n + 1) : ℚ)

end A288962

/-! ## A288962.P7178070929296569843

`∑[n]+n*A006011(n)`
-/

namespace A288962.P7178070929296569843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (n : ℤ) * A006011 n

end

end A288962.P7178070929296569843

namespace A288962

/-- `∑[n]+n*A006011(n)` -/
def P7178070929296569843.Spec : Prop :=
  ∀ n, P7178070929296569843.a n = A288962 (n + 1)

end A288962

/-! ## A288962.P4573848123058026238

`(n+1)/2*A101375(n)`
-/

namespace A288962.P4573848123058026238
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A101375 n : ℚ)

end

end A288962.P4573848123058026238

namespace A288962

/-- `(n+1)/2*A101375(n)` -/
def P4573848123058026238.Spec : Prop :=
  ∀ n, P4573848123058026238.a n = (A288962 (n + 1) : ℚ)

end A288962

/-! ## A288962.P7815259261933647159

`A100855(n)+n*A161680(n)²`
-/

namespace A288962.P7815259261933647159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100855 n + (n : ℤ) * A161680 n ^ 2

end

end A288962.P7815259261933647159

namespace A288962

/-- `A100855(n)+n*A161680(n)²` -/
def P7815259261933647159.Spec : Prop :=
  ∀ n, P7815259261933647159.a n = A288962 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7815259261933647159.correct : P7815259261933647159.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288962] [A288962.P7815259261933647159.a, A288962.P3772563731924344151.a] [A100855, A100855.P13074682991775852589.a, A161680, A161680.P17206074215489759881.a]

end A288962

/-! ## A288962.P9844953882716931313

`A161680(n+1)+A002411(n)*A161680(n)`
-/

namespace A288962.P9844953882716931313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (n + 1) + A002411 n * A161680 n

end

end A288962.P9844953882716931313

namespace A288962

/-- `A161680(n+1)+A002411(n)*A161680(n)` -/
def P9844953882716931313.Spec : Prop :=
  ∀ n, P9844953882716931313.a n = A288962 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9844953882716931313.correct : P9844953882716931313.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288962] [A288962.P9844953882716931313.a, A288962.P3772563731924344151.a] [A002411, A002411.P3000284336972342338.a, A161680, A161680.P17206074215489759881.a]

end A288962

/-! ## A288962.P4391949547768089282

`∑[n]*A162607(n+1)`
-/

namespace A288962.P4391949547768089282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A162607 (n + 1)

end

end A288962.P4391949547768089282

namespace A288962

/-- `∑[n]*A162607(n+1)` -/
def P4391949547768089282.Spec : Prop :=
  ∀ n, P4391949547768089282.a n = A288962 (n + 1)

end A288962

/-! ## A288962.P3896538958955826886

`(A060354(n+1)-A000217(n))*A000217(n)`
-/

namespace A288962.P3896538958955826886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A060354 (n + 1) - A000217 n) * A000217 n

end

end A288962.P3896538958955826886

namespace A288962

/-- `(A060354(n+1)-A000217(n))*A000217(n)` -/
def P3896538958955826886.Spec : Prop :=
  ∀ n, P3896538958955826886.a n = A288962 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3896538958955826886.correct : P3896538958955826886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288962] [A288962.P3896538958955826886.a, A288962.P3772563731924344151.a] [A000217, A000217.P10269402890581615239.a, A060354, A060354.P5541652509067826457.a]

end A288962

/-! ## A288962.P17572436106586959313

`A292061(n+2)+A000217(n)-A292061(n+1)`
-/

namespace A288962.P17572436106586959313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292061 (n + 2) + A000217 n - A292061 (n + 1)

end

end A288962.P17572436106586959313

namespace A288962

/-- `A292061(n+2)+A000217(n)-A292061(n+1)` -/
def P17572436106586959313.Spec : Prop :=
  ∀ n, P17572436106586959313.a n = A288962 (n + 1)

end A288962

/-! ## A288962.P6803791702514531143

`A000124(n)*A162607(n+1)-A162607(n+1)`
-/

namespace A288962.P6803791702514531143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n * A162607 (n + 1) - A162607 (n + 1)

end

end A288962.P6803791702514531143

namespace A288962

/-- `A000124(n)*A162607(n+1)-A162607(n+1)` -/
def P6803791702514531143.Spec : Prop :=
  ∀ n, P6803791702514531143.a n = A288962 (n + 1)

end A288962

/-! ## A288962.P8473143938205291861

`A026741(n+1)*A162607(n+1)*A026741(n)`
-/

namespace A288962.P8473143938205291861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (n + 1) * A162607 (n + 1) * A026741 n

end

end A288962.P8473143938205291861

namespace A288962

/-- `A026741(n+1)*A162607(n+1)*A026741(n)` -/
def P8473143938205291861.Spec : Prop :=
  ∀ n, P8473143938205291861.a n = A288962 (n + 1)

end A288962

/-!
# A288963: Number of 5-cycles in the n X n rook graph.

The programs for A288963, the canonical program `A288963.P14825821025229268518` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288963 has offset 1).

The definition of A288963 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288963.P14825821025229268518

`ogf((36x^2+36x^3+60x^4+12x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288963

/-- `ogf((36x^2+36x^3+60x^4+12x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P14825821025229268518.Spec : Prop :=
  ∀ n, P14825821025229268518.a n = A288963 (n + 1)

theorem P14825821025229268518.correct : P14825821025229268518.Spec := by
  intro n
  simp only [A288963, Nat.add_sub_cancel]

end A288963

/-! ## A288963.P15739568856844567463

`(n-1)*n*(n+1)²*((n+1)²-2*(n+1)+7)/5`
-/

namespace A288963.P15739568856844567463
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 1) * (n : ℤ) * ((n + 1) ^ 2 : ℤ) * (((n + 1) ^ 2 : ℤ) - (2 * (n + 1) : ℤ) + 7) : ℚ) / 5

end

end A288963.P15739568856844567463

namespace A288963

/-- `(n-1)*n*(n+1)²*((n+1)²-2*(n+1)+7)/5` -/
def P15739568856844567463.Spec : Prop :=
  ∀ n, P15739568856844567463.a n = (A288963 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15739568856844567463.correct : P15739568856844567463.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288963, Nat.add_sub_cancel, A288963.P15739568856844567463.a, A288963.P14825821025229268518.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A288963

/-! ## A288963.P13428779045217795270

`6*(n+1)*∑[A103290(n)]`
-/

namespace A288963.P13428779045217795270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103290 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * (n + 1) : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A288963.P13428779045217795270

namespace A288963

/-- `6*(n+1)*∑[A103290(n)]` -/
def P13428779045217795270.Spec : Prop :=
  ∀ n, P13428779045217795270.a n = A288963 (n + 1)

end A288963

/-! ## A288963.P7485595653921973652

`2*(n+1)*(A060446(n)-n)`
-/

namespace A288963.P7485595653921973652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℤ) * (A060446 n - (n : ℤ)))

end

end A288963.P7485595653921973652

namespace A288963

/-- `2*(n+1)*(A060446(n)-n)` -/
def P7485595653921973652.Spec : Prop :=
  ∀ n, P7485595653921973652.a n = A288963 (n + 1)

end A288963

/-! ## A288963.P6772284259235965342

`(A060446(n)-n)*A103517(n)`
-/

namespace A288963.P6772284259235965342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A060446 n - (n : ℤ)) * A103517 n

end

end A288963.P6772284259235965342

namespace A288963

/-- `(A060446(n)-n)*A103517(n)` -/
def P6772284259235965342.Spec : Prop :=
  ∀ n, P6772284259235965342.a n = A288963 (n + 1)

end A288963

/-! ## A288963.P740393559811788208

`(A060446(n)-n)*A004277(n+1)`
-/

namespace A288963.P740393559811788208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A060446 n - (n : ℤ)) * A004277 (n + 1)

end

end A288963.P740393559811788208

namespace A288963

/-- `(A060446(n)-n)*A004277(n+1)` -/
def P740393559811788208.Spec : Prop :=
  ∀ n, P740393559811788208.a n = A288963 (n + 1)

end A288963

/-! ## A288963.P17461421730029951805

`(A060446(n)-n)*A005843(n+1)`
-/

namespace A288963.P17461421730029951805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A060446 n - (n : ℤ)) * A005843 (n + 1)

end

end A288963.P17461421730029951805

namespace A288963

/-- `(A060446(n)-n)*A005843(n+1)` -/
def P17461421730029951805.Spec : Prop :=
  ∀ n, P17461421730029951805.a n = A288963 (n + 1)

end A288963

/-! ## A288963.P5720403131605676298

`∑[A103290(n)]*Δ[A003215(n)]`
-/

namespace A288963.P5720403131605676298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003215 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (f2 (n + 1) - f2 n)

end

end A288963.P5720403131605676298

namespace A288963

/-- `∑[A103290(n)]*Δ[A003215(n)]` -/
def P5720403131605676298.Spec : Prop :=
  ∀ n, P5720403131605676298.a n = A288963 (n + 1)

end A288963

/-! ## A288963.P8209372960156216433

`∑[A103290(n)]*A008588(n+1)`
-/

namespace A288963.P8209372960156216433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103290 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A008588 (n + 1)

end

end A288963.P8209372960156216433

namespace A288963

/-- `∑[A103290(n)]*A008588(n+1)` -/
def P8209372960156216433.Spec : Prop :=
  ∀ n, P8209372960156216433.a n = A288963 (n + 1)

end A288963

/-! ## A288963.P7699100465406263854

`(A060446(n)-n)*Δ[A002378(n)]`
-/

namespace A288963.P7699100465406263854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A060446 n - (n : ℤ)) * (f1 (n + 1) - f1 n)

end

end A288963.P7699100465406263854

namespace A288963

/-- `(A060446(n)-n)*Δ[A002378(n)]` -/
def P7699100465406263854.Spec : Prop :=
  ∀ n, P7699100465406263854.a n = A288963 (n + 1)

end A288963

/-! ## A288963.P5916423411149546896

`∑[A103290(n)]*A103517(A016789(n))`
-/

namespace A288963.P5916423411149546896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103290 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A103517 (A016789 n).toNat

end

end A288963.P5916423411149546896

namespace A288963

/-- `∑[A103290(n)]*A103517(A016789(n))` -/
def P5916423411149546896.Spec : Prop :=
  ∀ n, P5916423411149546896.a n = A288963 (n + 1)

end A288963

/-! ## A288963.P8261148480762118987

`∑[A103290(n)]*A008619(A017653(n))`
-/

namespace A288963.P8261148480762118987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103290 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A008619 (A017653 n).toNat

end

end A288963.P8261148480762118987

namespace A288963

/-- `∑[A103290(n)]*A008619(A017653(n))` -/
def P8261148480762118987.Spec : Prop :=
  ∀ n, P8261148480762118987.a n = A288963 (n + 1)

end A288963

/-!
# A288964: Number of key comparisons to sort all n! permutations of n elements by quicksort.

The programs for A288964, the canonical program `A288964.P6090905873358402499` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288964 has offset 0).

The definition of A288964 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288964.P6090905873358402499

`((2*n²-3*n-1)*a(n-1)-(n-1)²*n*a(n-2))/(n-2)` with `a(0)=0, a(1)=0, a(2)=2`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288964

/-- `((2*n²-3*n-1)*a(n-1)-(n-1)²*n*a(n-2))/(n-2)` -/
def P6090905873358402499.Spec : Prop :=
  ∀ n, P6090905873358402499.a n = (A288964 n : ℚ)

end A288964

/-! ## A288964.P16223382378866573611

`n!*A115107(n)/A096620(n)`
-/

namespace A288964.P16223382378866573611
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial n : ℤ) * A115107 n : ℚ) / (A096620 n : ℚ)

end

end A288964.P16223382378866573611

namespace A288964

/-- `n!*A115107(n)/A096620(n)` -/
def P16223382378866573611.Spec : Prop :=
  ∀ n, P16223382378866573611.a n = (A288964 n : ℚ)

end A288964

/-! ## A288964.P12523834978053712301

`A196532(n)-A082034(n)`
-/

namespace A288964.P12523834978053712301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196532 n - A082034 n

end

end A288964.P12523834978053712301

namespace A288964

/-- `A196532(n)-A082034(n)` -/
def P12523834978053712301.Spec : Prop :=
  ∀ n, P12523834978053712301.a n = A288964 n

end A288964

/-! ## A288964.P12557478721287368157

`2*(A001705(n)-A001563(n))`
-/

namespace A288964.P12557478721287368157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A001705 n - A001563 n)

end

end A288964.P12557478721287368157

namespace A288964

/-- `2*(A001705(n)-A001563(n))` -/
def P12557478721287368157.Spec : Prop :=
  ∀ n, P12557478721287368157.a n = A288964 n

end A288964

/-! ## A288964.P11781163210091102907

`2*A288874(A133263(n))`
-/

namespace A288964.P11781163210091102907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A288874 (A133263 n).toNat

end

end A288964.P11781163210091102907

namespace A288964

/-- `2*A288874(A133263(n))` -/
def P11781163210091102907.Spec : Prop :=
  ∀ n, P11781163210091102907.a n = A288964 n

end A288964

/-! ## A288964.P13631359748213640733

`2*A288874(A238531(n+1))`
-/

namespace A288964.P13631359748213640733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A288874 (A238531 (n + 1)).toNat

end

end A288964.P13631359748213640733

namespace A288964

/-- `2*A288874(A238531(n+1))` -/
def P13631359748213640733.Spec : Prop :=
  ∀ n, P13631359748213640733.a n = A288964 n

end A288964

/-!
# A288965: Number of key comparisons to sort all n! permutations of n elements by the optimal dual-pivot quicksort.

The programs for A288965, there is no canonical definition to state claims against.
-/

/-! ## A288965.P4790343744172414013

`A289139(A035985(n²))`
-/

namespace A288965.P4790343744172414013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289139 (A035985 (n ^ 2)).toNat

end

end A288965.P4790343744172414013

/-! ## A288965.P4890974387524766278

`A152467(A111225((n+1)!))`
-/

namespace A288965.P4890974387524766278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152467 (A111225 (Nat.factorial (n + 1))).toNat

end

end A288965.P4890974387524766278

/-!
# A288966: a(n) = the number of iterations the "HyperbolaTiles" algorithm takes to factorize n.

The programs for A288966, there is no canonical definition to state claims against.
-/

/-! ## A288966.P12263406738582257078

`A060681(n+1)+A057237(n+1)`
-/

namespace A288966.P12263406738582257078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060681 (n + 1) + A057237 (n + 1)

end

end A288966.P12263406738582257078

/-! ## A288966.P6449540054457270408

`A057237(n+1)+∑{d}[n+1, A300721(#)]`
-/

namespace A288966.P6449540054457270408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057237 (n + 1) + ∑ d ∈ Nat.divisors (f1 n), A300721 d

end

end A288966.P6449540054457270408

/-! ## A288966.P10213331731520779131

`A057237(n+1)+1-A032742(n+1)+n`
-/

namespace A288966.P10213331731520779131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057237 (n + 1) + (1 - A032742 (n + 1) + (n : ℤ))

end

end A288966.P10213331731520779131

/-! ## A288966.P8227732854262849419

`A057237(n+1)+n-floor(n/A020639(n+1))`
-/

namespace A288966.P8227732854262849419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057237 (n + 1) + ((n : ℤ) - ⌊(n : ℚ) / (A020639 (n + 1) : ℚ)⌋)

end

end A288966.P8227732854262849419

/-! ## A288966.P11963274112194958485

`A057237(n+1)+ceil(n-n/A074828(n+1))`
-/

namespace A288966.P11963274112194958485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057237 (n + 1) + ⌈(n : ℚ) - (n : ℚ) / (A074828 (n + 1) : ℚ)⌉

end

end A288966.P11963274112194958485

/-! ## A288966.P2943814507091475538

`A020639(round(sqrt(n²+1))+1)-A032742(n+1)+n`
-/

namespace A288966.P2943814507091475538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ)) + 1).toNat - A032742 (n + 1) + (n : ℤ)

end

end A288966.P2943814507091475538

/-! ## A288966.P2162316230949810745

`A057237(n+1)+n+1-(n+1)/A020639(C(n+1, n))`
-/

namespace A288966.P2162316230949810745
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057237 (n + 1) : ℚ) + ((n + 1 : ℚ) - (n + 1 : ℚ) / (A020639 (Nat.choose (n + 1) n) : ℚ))

end

end A288966.P2162316230949810745

/-! ## A288966.P4582929609610490323

`A057237(n+1)+n+1-(n+1)/A020639(∏{p}[n+1, #])`
-/

namespace A288966.P4582929609610490323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057237 (n + 1) : ℚ) + ((n + 1 : ℚ) - (n + 1 : ℚ) / (A020639 (∏ p ∈ Nat.primeFactors (f1 n), p) : ℚ))

end

end A288966.P4582929609610490323

/-!
# A288968: Exponents a(1), a(2), ... such that E_2, 1 - 24*q - 72*q^2 - ... (A006352) is equal to (1-q)^a(1) (1-q^2)^a(2) (1-q^3)^a(3) ... .

The programs for A288968, there is no canonical definition to state claims against.
-/

/-! ## A288968.P18211207491205037112

`1/(n+1)*∑{d}[n+1, A008683((n+1)/#)*A289635(#)]`
-/

namespace A288968.P18211207491205037112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ d ∈ Nat.divisors (f1 n), A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A289635 d : ℤ) : ℚ)

end

end A288968.P18211207491205037112

/-! ## A288968.P8761693725371888232

`2+1/(12*(n+1))*∑{d}[n+1, A008683((n+1)/#)*A288877(#)]`
-/

namespace A288968.P8761693725371888232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 + 1 / (12 * (n + 1) : ℚ) * ((∑ d ∈ Nat.divisors (f1 n), A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A288877 d : ℤ) : ℚ)

end

end A288968.P8761693725371888232

/-! ## A288968.P16261892032089753028

`4*A289394(1+n)`
-/

namespace A288968.P16261892032089753028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A289394 (1 + n)

end

end A288968.P16261892032089753028

/-! ## A288968.P4357414262063292844

`4*ceil(A288995(n+1)/48)`
-/

namespace A288968.P4357414262063292844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ⌈(A288995 (n + 1) : ℚ) / 48⌉

end

end A288968.P4357414262063292844

/-! ## A288968.P8950812646387868924

`4*round(A288995(floor(sqrt((n+1)²+1)))/48)`
-/

namespace A288968.P8950812646387868924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * SequenceMachineLib.roundAway ((A288995 (Nat.sqrt ((n + 1) ^ 2 + 1)) : ℚ) / 48)

end

end A288968.P8950812646387868924

/-!
# A288969: Triangular array read by rows: row n is the list of the 2*n-1 successive values taken by the function z = n - floor(x) * floor(y) along the hyperbola with equation y = n/x, for 1 <= x <= n.

The programs for A288969, there is no canonical definition to state claims against.
-/

/-! ## A288969.P13792960863182614606

`A053615(A173517(n))%dr(A182731(n+1))`
-/

namespace A288969.P13792960863182614606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053615 (A173517 n).toNat) (SequenceMachineLib.digitalRoot (A182731 (n + 1)) : ℤ)

end

end A288969.P13792960863182614606

/-! ## A288969.P392472003250512803

`A053188(A023969(n)+n)%A182731(A182731(n+1))`
-/

namespace A288969.P392472003250512803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053188 (A023969 n + (n : ℤ)).toNat) (A182731 (A182731 (n + 1)).toNat)

end

end A288969.P392472003250512803

/-! ## A288969.P9250368473329717422

`(A004737(n+1)-1)%(A021007(A331461(2*(n+2)))-2)`
-/

namespace A288969.P9250368473329717422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004737 (n + 1) - 1) (A021007 (A331461 (2 * (n + 2))).toNat - 2)

end

end A288969.P9250368473329717422

/-! ## A288969.P1834113000557543422

`A053615(A173517(n))%A291348(A093178(n))`
-/

namespace A288969.P1834113000557543422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053615 (A173517 n).toNat) (A291348 (A093178 n).toNat)

end

end A288969.P1834113000557543422

/-! ## A288969.P16614108154266715341

`A039653(A130080(n+1))%A004737(n+1)`
-/

namespace A288969.P16614108154266715341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A039653 (A130080 (n + 1)).toNat) (A004737 (n + 1))

end

end A288969.P16614108154266715341

/-!
# A288970: Number of key comparisons to sort all n! permutations of n elements by the optimal trial-pivot quicksort.

The programs for A288970, there is no canonical definition to state claims against.
-/

/-! ## A288970.P6320254653932397063

`or(A194278(A322276(n)), A288971(n))`
-/

namespace A288970.P6320254653932397063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A194278 (A322276 n).toNat) (A288971 n)

end

end A288970.P6320254653932397063

/-! ## A288970.P4059681793725361780

`A288971(n)+A000073(A229164(n+1))`
-/

namespace A288970.P4059681793725361780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288971 n + A000073 (A229164 (n + 1)).toNat

end

end A288970.P4059681793725361780

/-! ## A288970.P947574962652771768

`A324802(A091808(n+1))+A288971(n)`
-/

namespace A288970.P947574962652771768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324802 (A091808 (n + 1)).toNat + A288971 n

end

end A288970.P947574962652771768

/-!
# A288971: Number of key comparisons to sort all n! permutations of n elements by the optimal quadral-pivot quicksort.

The programs for A288971, there is no canonical definition to state claims against.
-/

/-! ## A288971.P1786051484920540034

`A393211(A288970(n)+A032544(n+1))`
-/

namespace A288971.P1786051484920540034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393211 (A288970 n + A032544 (n + 1)).toNat

end

end A288971.P1786051484920540034

/-!
# A288972: Number A(n,k) of Dyck paths having exactly k peaks in each of the levels 1,...,n and no other peaks; square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A288972, there is no canonical definition to state claims against.
-/

/-! ## A288972.P10032031020456013254

`A279549(A355614(n))`
-/

namespace A288972.P10032031020456013254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279549 (A355614 n).toNat

end

end A288972.P10032031020456013254

/-!
# A288973: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 531", based on the 5-celled von Neumann neighborhood.

The programs for A288973, there is no canonical definition to state claims against.
-/

/-! ## A288973.P830545164046850983

`or(1, A000042(n+1)-A286774(n))`
-/

namespace A288973.P830545164046850983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A000042 (n + 1) - A286774 n)

end

end A288973.P830545164046850983

/-! ## A288973.P1953469468571252501

`A007088(A288975(n))`
-/

namespace A288973.P1953469468571252501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288975 n).toNat

end

end A288973.P1953469468571252501

/-! ## A288973.P2235941219738151719

`A305989(A288976(n))`
-/

namespace A288973.P2235941219738151719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A288976 n).toNat

end

end A288973.P2235941219738151719

/-!
# A288974: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 531", based on the 5-celled von Neumann neighborhood.

The programs for A288974, there is no canonical definition to state claims against.
-/

/-! ## A288974.P15932554144801792160

`A007088(A288976(n))`
-/

namespace A288974.P15932554144801792160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288976 n).toNat

end

end A288974.P15932554144801792160

/-! ## A288974.P5467296549087453864

`A305989(A288975(n))`
-/

namespace A288974.P5467296549087453864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A288975 n).toNat

end

end A288974.P5467296549087453864

/-!
# A288975: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 531", based on the 5-celled von Neumann neighborhood.

The programs for A288975, there is no canonical definition to state claims against.
-/

/-! ## A288975.P12036757869126136578

`or(1, A126646(n)-A286776(n))`
-/

namespace A288975.P12036757869126136578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A126646 n - A286776 n)

end

end A288975.P12036757869126136578

/-! ## A288975.P5478831295748939832

`A016116(n)-(A286776(n)-A288827(n))`
-/

namespace A288975.P5478831295748939832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n - (A286776 n - A288827 n)

end

end A288975.P5478831295748939832

/-! ## A288975.P15015201102309158699

`char[A012829(n)]+A126646(n)-A286776(n)`
-/

namespace A288975.P15015201102309158699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012829 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + (A126646 n - A286776 n)

end

end A288975.P15015201102309158699

/-! ## A288975.P7445228367280911698

`A126646(n)-A286776(n)%a(A023443(n))` with `a(0)=1`
-/

namespace A288975.P7445228367280911698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A126646 n - Int.tmod (A286776 n) (a (A023443 n).toNat)

end

end A288975.P7445228367280911698

/-! ## A288975.P18330135305660172578

`A143095(2*(n+1))-or(1, A286776(n))`
-/

namespace A288975.P18330135305660172578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143095 (2 * (n + 1)) - Int.lor 1 (A286776 n)

end

end A288975.P18330135305660172578

/-!
# A288976: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 531", based on the 5-celled von Neumann neighborhood.

The programs for A288976, there is no canonical definition to state claims against.
-/

/-! ## A288976.P5607798164948766544

`A057889(A288975(n))`
-/

namespace A288976.P5607798164948766544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057889 (A288975 n).toNat

end

end A288976.P5607798164948766544

/-! ## A288976.P7357816445337374912

`A325401(or(1, A288975(n)))`
-/

namespace A288976.P7357816445337374912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 (Int.lor 1 (A288975 n)).toNat

end

end A288976.P7357816445337374912

/-! ## A288976.P6750085858907948422

`A030101(A288975(n))`
-/

namespace A288976.P6750085858907948422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (A288975 n).toNat

end

end A288976.P6750085858907948422

/-!
# A288977: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 533", based on the 5-celled von Neumann neighborhood.

The programs for A288977, there is no canonical definition to state claims against.
-/

/-! ## A288977.P16292704858817617529

`A007088(A288979(n))`
-/

namespace A288977.P16292704858817617529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288979 n).toNat

end

end A288977.P16292704858817617529

/-! ## A288977.P15759649833093915706

`A185544(2*A288979(n))`
-/

namespace A288977.P15759649833093915706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288979 n).toNat

end

end A288977.P15759649833093915706

/-!
# A288978: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 533", based on the 5-celled von Neumann neighborhood.

The programs for A288978, there is no canonical definition to state claims against.
-/

/-! ## A288978.P14447230994765671567

`A007088(A288980(n))`
-/

namespace A288978.P14447230994765671567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288980 n).toNat

end

end A288978.P14447230994765671567

/-! ## A288978.P10576817062036152160

`A305989(A288979(n))`
-/

namespace A288978.P10576817062036152160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A288979 n).toNat

end

end A288978.P10576817062036152160

/-! ## A288978.P4832177093490888620

`A185544(2*A288980(n))`
-/

namespace A288978.P4832177093490888620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288980 n).toNat

end

end A288978.P4832177093490888620

/-!
# A288979: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 533", based on the 5-celled von Neumann neighborhood.

The programs for A288979, there is no canonical definition to state claims against.
-/

/-! ## A288979.P1640810564326506914

`A289048(n)-A309767(A213000(n))`
-/

namespace A288979.P1640810564326506914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289048 n - A309767 (A213000 n).toNat

end

end A288979.P1640810564326506914

/-! ## A288979.P5650428627177785458

`A289048(n)-A184955(A209061(n+3))`
-/

namespace A288979.P5650428627177785458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289048 n - A184955 (A209061 (n + 3)).toNat

end

end A288979.P5650428627177785458

/-! ## A288979.P3563009238022424741

`A289048(A004895(n+1))`
-/

namespace A288979.P3563009238022424741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289048 (A004895 (n + 1)).toNat

end

end A288979.P3563009238022424741

/-!
# A288980: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 533", based on the 5-celled von Neumann neighborhood.

The programs for A288980, there is no canonical definition to state claims against.
-/

/-! ## A288980.P10059570634988650906

`A325401(A288979(n))`
-/

namespace A288980.P10059570634988650906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 (A288979 n).toNat

end

end A288980.P10059570634988650906

/-! ## A288980.P10573905913824684120

`A030101(A288979(n))`
-/

namespace A288980.P10573905913824684120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (A288979 n).toNat

end

end A288980.P10573905913824684120

/-! ## A288980.P18348817577516468847

`A281589(2*A288979(n))`
-/

namespace A288980.P18348817577516468847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281589 (2 * A288979 n).toNat

end

end A288980.P18348817577516468847

/-!
# A288981: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 534", based on the 5-celled von Neumann neighborhood.

The programs for A288981, there is no canonical definition to state claims against.
-/

/-! ## A288981.P8224626297691506929

`A007088(A288983(n))`
-/

namespace A288981.P8224626297691506929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288983 n).toNat

end

end A288981.P8224626297691506929

/-! ## A288981.P18255579192432620

`A305989(A288984(n)/A060546(n))`
-/

namespace A288981.P18255579192432620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (SequenceMachineLib.roundAway ((A288984 n : ℚ) / (A060546 n : ℚ))).toNat

end

end A288981.P18255579192432620

/-! ## A288981.P4809083602932143955

`A185544(2*A288983(n))`
-/

namespace A288981.P4809083602932143955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288983 n).toNat

end

end A288981.P4809083602932143955

/-! ## A288981.P14715572540202730328

`A305989(A288984(n))`
-/

namespace A288981.P14715572540202730328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A288984 n).toNat

end

end A288981.P14715572540202730328

/-!
# A288982: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 534", based on the 5-celled von Neumann neighborhood.

The programs for A288982, there is no canonical definition to state claims against.
-/

/-! ## A288982.P1285736057008005258

`A007088(A288984(n))`
-/

namespace A288982.P1285736057008005258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288984 n).toNat

end

end A288982.P1285736057008005258

/-! ## A288982.P12787496509875810037

`A185544(2*A288984(n))`
-/

namespace A288982.P12787496509875810037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288984 n).toNat

end

end A288982.P12787496509875810037

/-!
# A288983: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 534", based on the 5-celled von Neumann neighborhood.

The programs for A288983, there is no canonical definition to state claims against.
-/

/-! ## A288983.P10811185867302874891

`A030101(A288984(n)/A060546(n))`
-/

namespace A288983.P10811185867302874891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (SequenceMachineLib.roundAway ((A288984 n : ℚ) / (A060546 n : ℚ))).toNat

end

end A288983.P10811185867302874891

/-! ## A288983.P3112970862386765241

`A281589(A288984(n))`
-/

namespace A288983.P3112970862386765241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281589 (A288984 n).toNat

end

end A288983.P3112970862386765241

/-! ## A288983.P11664137802827764859

`A030101(A288984(n))`
-/

namespace A288983.P11664137802827764859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (A288984 n).toNat

end

end A288983.P11664137802827764859

/-! ## A288983.P7314876241102862071

`A345965(A087745(n))`
-/

namespace A288983.P7314876241102862071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345965 (A087745 n).toNat

end

end A288983.P7314876241102862071

/-!
# A288984: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 534", based on the 5-celled von Neumann neighborhood.

The programs for A288984, there is no canonical definition to state claims against.
-/

/-! ## A288984.P15562201594646502488

`A030101(A288983(n))*A060546(n)`
-/

namespace A288984.P15562201594646502488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (A288983 n).toNat * A060546 n

end

end A288984.P15562201594646502488

/-! ## A288984.P15719972976803857372

`or(A080079(A308709(2*n+1)), A308709(n+2))`
-/

namespace A288984.P15719972976803857372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A080079 (A308709 (2 * n + 1)).toNat) (A308709 (n + 2))

end

end A288984.P15719972976803857372

/-! ## A288984.P4229346654183816879

`A289769(A046469(n))`
-/

namespace A288984.P4229346654183816879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289769 (A046469 n).toNat

end

end A288984.P4229346654183816879

/-! ## A288984.P17461273643150523779

`A065362(A282023(n))`
-/

namespace A288984.P17461273643150523779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065362 (A282023 n).toNat

end

end A288984.P17461273643150523779

/-!
# A288989: Denominators of coefficients in expansion of E_14/E_12.

The programs for A288989, there is no canonical definition to state claims against.
-/

/-! ## A288989.P16437761568672944245

`691^n`
-/

namespace A288989.P16437761568672944245
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  691 ^ n

end

end A288989.P16437761568672944245

/-!
# A288991: Fixed point of the mapping 00->0010, 01->001, 10->000, starting with 00.

The programs for A288991, there is no canonical definition to state claims against.
-/

/-! ## A288991.P12298040403149785365

`Δ[fp[A288993(n+1)]]`
-/

namespace A288991.P12298040403149785365
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288993 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288991.P12298040403149785365

/-! ## A288991.P8188990949350014265

`char[A288993(1+n)-1]`
-/

namespace A288991.P8188990949350014265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288993 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288991.P8188990949350014265

/-! ## A288991.P70386791931435631

`char[comp[A288992(1+n)-1]]`
-/

namespace A288991.P70386791931435631
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288992 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288991.P70386791931435631

/-! ## A288991.P1511590411009838360

`char[abs(A288993(Δ[n²]-n)-1)]`
-/

namespace A288991.P1511590411009838360
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A288993 ((f2 (n + 1) : ℤ) - (f2 n : ℤ) - (n : ℤ)).toNat - 1|

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288991.P1511590411009838360

/-! ## A288991.P5406429951055753238

`A057358(Δ[char[A288993(n+1)]]+1)`
-/

namespace A288991.P5406429951055753238
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288993 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057358 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1).toNat

end

end A288991.P5406429951055753238

/-! ## A288991.P12975281148741308192

`A249093(Δ[comp[A288993(n+1)+n]]+2)`
-/

namespace A288991.P12975281148741308192
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288993 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249093 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 2).toNat

end

end A288991.P12975281148741308192

/-! ## A288991.P18366788776903750890

`A288730(Δ[comp[A288993(n+1)+n]])-1`
-/

namespace A288991.P18366788776903750890
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288993 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288730 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A288991.P18366788776903750890

/-! ## A288991.P16461568908105909323

`A016921(n)%Δ[-comp[A288993(n+1)+n]]`
-/

namespace A288991.P16461568908105909323
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288993 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016921 n) (f1 (n + 1) - f1 n)

end

end A288991.P16461568908105909323

/-! ## A288991.P16307623590366845521

`A008578(n+1)%Δ[-comp[A288993(n+1)+n]]`
-/

namespace A288991.P16307623590366845521
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288993 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008578 (n + 1)) (f1 (n + 1) - f1 n)

end

end A288991.P16307623590366845521

/-! ## A288991.P13977809631877180532

`and(A014398(n), A134391(A081926(n+1)))`
-/

namespace A288991.P13977809631877180532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A014398 n) (A134391 (A081926 (n + 1)).toNat)

end

end A288991.P13977809631877180532

/-!
# A288992: Positions of 0 in A288991; complement of A288993.

The programs for A288992, there is no canonical definition to state claims against.
-/

/-! ## A288992.P9152115181851551082

`comp[A288993(1+n)-1]+1`
-/

namespace A288992.P9152115181851551082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288993 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288992.P9152115181851551082

/-! ## A288992.P4743601276111455511

`a(n-1)+A288991(a(n-1)+1)+1` with `a(0)=1`
-/

namespace A288992.P4743601276111455511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A288991 (a (n - 1) + 1).toNat + 1)

end

end A288992.P4743601276111455511

/-! ## A288992.P8986746720315144336

`eq[0, A288991(1+n)]+1`
-/

namespace A288992.P8986746720315144336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288991 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288992.P8986746720315144336

/-! ## A288992.P18110865536659182268

`lt[n*A288991(A028310(n)), n]`
-/

namespace A288992.P18110865536659182268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A288991 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A288992.P18110865536659182268

/-! ## A288992.P6101289781629698557

`lt[char[A288993(n+1)], A057427(n)]`
-/

namespace A288992.P6101289781629698557
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288993 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n

end

end A288992.P6101289781629698557

/-! ## A288992.P13837958690895755280

`record[n+1-A010004(n)*A288991(n+1)]`
-/

namespace A288992.P13837958690895755280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A010004 n * A288991 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288992.P13837958690895755280

/-! ## A288992.P17841324771658095451

`record[n+1-A016900(n)*A288991(n+1)]`
-/

namespace A288992.P17841324771658095451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A016900 n * A288991 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288992.P17841324771658095451

/-! ## A288992.P16137981697774929722

`record[n+1-A037465(n*A288991(n+1))]`
-/

namespace A288992.P16137981697774929722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A037465 ((n : ℤ) * A288991 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288992.P16137981697774929722

/-! ## A288992.P1174030277054982083

`lt[A288991(A028310(n)), A057427(n)]`
-/

namespace A288992.P1174030277054982083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288991 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288992.P1174030277054982083

/-! ## A288992.P15966269113641734478

`A000720(p?[A288991(n+1)+A000040(n+1)])`
-/

namespace A288992.P15966269113641734478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288991 (n + 1) + A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A288992.P15966269113641734478

/-!
# A288993: Positions of 1 in A288991; complement of A288992.

The programs for A288993, there is no canonical definition to state claims against.
-/

/-! ## A288993.P1400281264136445485

`comp[A288992(1+n)-1]+1`
-/

namespace A288993.P1400281264136445485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288992 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288993.P1400281264136445485

/-! ## A288993.P4517094418633478896

`lt[0, A288991(n+1)]+1`
-/

namespace A288993.P4517094418633478896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288991 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A288993.P4517094418633478896

/-! ## A288993.P4567386009764108187

`eq[1, A288991(1+n)]+1`
-/

namespace A288993.P4567386009764108187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288991 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288993.P4567386009764108187

/-! ## A288993.P12674885165638018380

`record[(n+3)*A288991(n+3)]`
-/

namespace A288993.P12674885165638018380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * A288991 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288993.P12674885165638018380

/-! ## A288993.P9571061672887709453

`eq[1, A288991(A028310(n))]`
-/

namespace A288993.P9571061672887709453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288991 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288993.P9571061672887709453

/-! ## A288993.P10279815720542031914

`filter[A090964(n), A288991(#)]`
-/

namespace A288993.P10279815720542031914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090964 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288991 (f1 j).toNat = 1) n)

end

end A288993.P10279815720542031914

/-! ## A288993.P17214981609855045629

`filter[A092486(n), A288991(#)]`
-/

namespace A288993.P17214981609855045629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092486 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288991 (f1 j).toNat = 1) n)

end

end A288993.P17214981609855045629

/-! ## A288993.P17297111661823159416

`filter[A116966(n), A288991(#)]`
-/

namespace A288993.P17297111661823159416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288991 (f1 j).toNat = 1) n)

end

end A288993.P17297111661823159416

/-! ## A288993.P16507536236493533648

`filter[A263449(n), A288991(#)]`
-/

namespace A288993.P16507536236493533648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263449 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288991 (f1 j).toNat = 1) n)

end

end A288993.P16507536236493533648

/-! ## A288993.P11075110960855482369

`filter[A271830(n), A288991(#)]`
-/

namespace A288993.P11075110960855482369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271830 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288991 (f1 j).toNat = 1) n)

end

end A288993.P11075110960855482369

/-! ## A288993.P5732175506087260409

`filter[A344180(n), A288991(#)]`
-/

namespace A288993.P5732175506087260409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288991 (f1 j).toNat = 1) n)

end

end A288993.P5732175506087260409

/-! ## A288993.P3446778466955007171

`A020725(eq[1, A288991(n+1)])`
-/

namespace A288993.P3446778466955007171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288991 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288993.P3446778466955007171

/-! ## A288993.P2190647182825845860

`filter[A014681(n+1), A288991(#)]`
-/

namespace A288993.P2190647182825845860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288991 (f1 j).toNat = 1) n)

end

end A288993.P2190647182825845860

/-! ## A288993.P3766546442945317780

`filter[A055266(n+1), A288991(#)]`
-/

namespace A288993.P3766546442945317780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055266 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288991 (f1 j).toNat = 1) n)

end

end A288993.P3766546442945317780

/-! ## A288993.P15069986543506721168

`filter[A056699(n+1), A288991(#)]`
-/

namespace A288993.P15069986543506721168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288991 (f1 j).toNat = 1) n)

end

end A288993.P15069986543506721168

/-! ## A288993.P14414814633286029253

`filter[A065187(n+1), A288991(#)]`
-/

namespace A288993.P14414814633286029253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065187 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288991 (f1 j).toNat = 1) n)

end

end A288993.P14414814633286029253

/-! ## A288993.P14260013067988524364

`filter[A305980(n+1), A288991(#)]`
-/

namespace A288993.P14260013067988524364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288991 (f1 j).toNat = 1) n)

end

end A288993.P14260013067988524364

/-! ## A288993.P15212812534096654817

`filter[A133259(n), A288991(#)]`
-/

namespace A288993.P15212812534096654817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133259 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288991 (f1 j).toNat = 1) n)

end

end A288993.P15212812534096654817

/-! ## A288993.P5106453395714873932

`filter[A064429(n+1), A288991(#)]`
-/

namespace A288993.P5106453395714873932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288991 (f1 j).toNat = 1) n)

end

end A288993.P5106453395714873932

/-! ## A288993.P15014195290243698

`filter[A065190(n+1), A288991(#)]`
-/

namespace A288993.P15014195290243698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065190 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288991 (f1 j).toNat = 1) n)

end

end A288993.P15014195290243698

/-!
# A288994: a(n) = n*(n+3) when n is congruent to 0 or 3 (mod 4), and n*(n+3)/2 otherwise.

The programs for A288994, the canonical program `A288994.P8191133829754154851` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288994 has offset 0).

The definition of A288994 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288994.P3498561016513354044

`n*(n+3)/2*(2-floor((n+1)/2)%2)`
-/

namespace A288994.P3498561016513354044
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n + 3) : ℚ) / 2 * (2 - Int.tmod ⌊(n + 1 : ℚ) / 2⌋ 2 : ℚ)

end

end A288994.P3498561016513354044

namespace A288994

/-- `n*(n+3)/2*(2-floor((n+1)/2)%2)` -/
def P3498561016513354044.Spec : Prop :=
  ∀ n, P3498561016513354044.a n = (A288994 n : ℚ)

end A288994

/-! ## A288994.P8191133829754154851

`2*n*(n+3)/(gcd(4, n+2)*gcd(4, n+3))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288994

/-- `2*n*(n+3)/(gcd(4, n+2)*gcd(4, n+3))` -/
def P8191133829754154851.Spec : Prop :=
  ∀ n, P8191133829754154851.a n = (A288994 n : ℚ)

end A288994

/-! ## A288994.P12380272395776784589

`ogf((2x-x^2+15x^3-16x^4+18x^5-9x^6+5x^7-2x^8)/(1-3x+6x^2-10x^3+12x^4-12x^5+10x^6-6x^7+3x^8-x^9))`
-/

namespace A288994.P12380272395776784589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -1, 15, -16, 18, -9, 5, -2] [1, -3, 6, -10, 12, -12, 10, -6, 3, -1] n

end

end A288994.P12380272395776784589

namespace A288994

/-- `ogf((2x-x^2+15x^3-16x^4+18x^5-9x^6+5x^7-2x^8)/(1-3x+6x^2-10x^3+12x^4-12x^5+10x^6-6x^7+3x^8-x^9))` -/
def P12380272395776784589.Spec : Prop :=
  ∀ n, P12380272395776784589.a n = A288994 n

end A288994

/-! ## A288994.P9599408793009050387

`(∑[n]+n)*gcd(2, ∑[n])`
-/

namespace A288994.P9599408793009050387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + n) * Nat.gcd 2 (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A288994.P9599408793009050387

namespace A288994

/-- `(∑[n]+n)*gcd(2, ∑[n])` -/
def P9599408793009050387.Spec : Prop :=
  ∀ n, (P9599408793009050387.a n : ℤ) = A288994 n

end A288994

/-! ## A288994.P7395963914660206937

`(n+3)*n/and(2, n+1)!`
-/

namespace A288994.P7395963914660206937
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) * ((n : ℚ) / (Nat.factorial (Nat.land 2 (n + 1)) : ℚ))

end

end A288994.P7395963914660206937

namespace A288994

/-- `(n+3)*n/and(2, n+1)!` -/
def P7395963914660206937.Spec : Prop :=
  ∀ n, P7395963914660206937.a n = (A288994 n : ℚ)

end A288994

/-! ## A288994.P3727683961494915392

`n*lcm(2, C(n+3, 2))/(n+2)`
-/

namespace A288994.P3727683961494915392
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((Nat.lcm 2 (Nat.choose (n + 3) 2) : ℚ) / (n + 2 : ℚ))

end

end A288994.P3727683961494915392

namespace A288994

/-- `n*lcm(2, C(n+3, 2))/(n+2)` -/
def P3727683961494915392.Spec : Prop :=
  ∀ n, P3727683961494915392.a n = (A288994 n : ℚ)

end A288994

/-! ## A288994.P621890515213715464

`2*n*(n+3)/(and(2, n+1)+2)`
-/

namespace A288994.P621890515213715464
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) * ((n + 3 : ℚ) / (Nat.land 2 (n + 1) + 2 : ℚ))

end

end A288994.P621890515213715464

namespace A288994

/-- `2*n*(n+3)/(and(2, n+1)+2)` -/
def P621890515213715464.Spec : Prop :=
  ∀ n, P621890515213715464.a n = (A288994 n : ℚ)

end A288994

/-! ## A288994.P15472479361908058942

`gcd(2, ∑[n])*A000096(n)`
-/

namespace A288994.P15472479361908058942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) * A000096 n

end

end A288994.P15472479361908058942

namespace A288994

/-- `gcd(2, ∑[n])*A000096(n)` -/
def P15472479361908058942.Spec : Prop :=
  ∀ n, P15472479361908058942.a n = A288994 n

end A288994

/-! ## A288994.P10274661431450643843

`(n+3)*n/A014695(n)`
-/

namespace A288994.P10274661431450643843
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) * ((n : ℚ) / (A014695 n : ℚ))

end

end A288994.P10274661431450643843

namespace A288994

/-- `(n+3)*n/A014695(n)` -/
def P10274661431450643843.Spec : Prop :=
  ∀ n, P10274661431450643843.a n = (A288994 n : ℚ)

end A288994

/-! ## A288994.P12301193290457019823

`A028552(n)/A014695(n)`
-/

namespace A288994.P12301193290457019823
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028552 n : ℚ) / (A014695 n : ℚ)

end

end A288994.P12301193290457019823

namespace A288994

/-- `A028552(n)/A014695(n)` -/
def P12301193290457019823.Spec : Prop :=
  ∀ n, P12301193290457019823.a n = (A288994 n : ℚ)

end A288994

/-! ## A288994.P13328792347259790873

`(A005563(n)+n)/A014695(n)`
-/

namespace A288994.P13328792347259790873
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005563 n + (n : ℤ) : ℚ) / (A014695 n : ℚ)

end

end A288994.P13328792347259790873

namespace A288994

/-- `(A005563(n)+n)/A014695(n)` -/
def P13328792347259790873.Spec : Prop :=
  ∀ n, P13328792347259790873.a n = (A288994 n : ℚ)

end A288994

/-! ## A288994.P2384134366235010132

`and(2, A016885(n))!*A000096(n)`
-/

namespace A288994.P2384134366235010132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (Int.land 2 (A016885 n)).toNat : ℤ) * A000096 n

end

end A288994.P2384134366235010132

namespace A288994

/-- `and(2, A016885(n))!*A000096(n)` -/
def P2384134366235010132.Spec : Prop :=
  ∀ n, P2384134366235010132.a n = A288994 n

end A288994

/-! ## A288994.P561450756123187219

`(A000096(n)+A000096(n))/A014695(n)`
-/

namespace A288994.P561450756123187219
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000096 n + A000096 n : ℚ) / (A014695 n : ℚ)

end

end A288994.P561450756123187219

namespace A288994

/-- `(A000096(n)+A000096(n))/A014695(n)` -/
def P561450756123187219.Spec : Prop :=
  ∀ n, P561450756123187219.a n = (A288994 n : ℚ)

end A288994

/-! ## A288994.P4322407466265146190

`A000096(n)+A000096(n)*A133872(n+1)`
-/

namespace A288994.P4322407466265146190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 n + A000096 n * A133872 (n + 1)

end

end A288994.P4322407466265146190

namespace A288994

/-- `A000096(n)+A000096(n)*A133872(n+1)` -/
def P4322407466265146190.Spec : Prop :=
  ∀ n, P4322407466265146190.a n = A288994 n

end A288994

/-! ## A288994.P4131003808265081518

`(n+3)*n/A130658(n+1)`
-/

namespace A288994.P4131003808265081518
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) * ((n : ℚ) / (A130658 (n + 1) : ℚ))

end

end A288994.P4131003808265081518

namespace A288994

/-- `(n+3)*n/A130658(n+1)` -/
def P4131003808265081518.Spec : Prop :=
  ∀ n, P4131003808265081518.a n = (A288994 n : ℚ)

end A288994

/-! ## A288994.P8628498562411480053

`A028552(n)/A130658(n+1)`
-/

namespace A288994.P8628498562411480053
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028552 n : ℚ) / (A130658 (n + 1) : ℚ)

end

end A288994.P8628498562411480053

namespace A288994

/-- `A028552(n)/A130658(n+1)` -/
def P8628498562411480053.Spec : Prop :=
  ∀ n, P8628498562411480053.a n = (A288994 n : ℚ)

end A288994

/-! ## A288994.P7030208031418630559

`(A000096(n)+A000096(n))/A130658(n+1)`
-/

namespace A288994.P7030208031418630559
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000096 n + A000096 n : ℚ) / (A130658 (n + 1) : ℚ)

end

end A288994.P7030208031418630559

namespace A288994

/-- `(A000096(n)+A000096(n))/A130658(n+1)` -/
def P7030208031418630559.Spec : Prop :=
  ∀ n, P7030208031418630559.a n = (A288994 n : ℚ)

end A288994

/-! ## A288994.P9261617338263201574

`A227316(n+1)-A227316(n+1)/A000217(n+1)`
-/

namespace A288994.P9261617338263201574
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A227316 (n + 1) : ℚ) - (A227316 (n + 1) : ℚ) / (A000217 (n + 1) : ℚ)

end

end A288994.P9261617338263201574

namespace A288994

/-- `A227316(n+1)-A227316(n+1)/A000217(n+1)` -/
def P9261617338263201574.Spec : Prop :=
  ∀ n, P9261617338263201574.a n = (A288994 n : ℚ)

end A288994

/-! ## A288994.P9360669074332108897

`A000096(n)*A014695(n+2)`
-/

namespace A288994.P9360669074332108897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 n * A014695 (n + 2)

end

end A288994.P9360669074332108897

namespace A288994

/-- `A000096(n)*A014695(n+2)` -/
def P9360669074332108897.Spec : Prop :=
  ∀ n, P9360669074332108897.a n = A288994 n

end A288994

/-! ## A288994.P6074110453515530064

`A186646(n+3)*A283971(n)`
-/

namespace A288994.P6074110453515530064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186646 (n + 3) * A283971 n

end

end A288994.P6074110453515530064

namespace A288994

/-- `A186646(n+3)*A283971(n)` -/
def P6074110453515530064.Spec : Prop :=
  ∀ n, P6074110453515530064.a n = A288994 n

end A288994

/-!
# A288995: a(n) = 12 * (A288968(n) - 2).

The programs for A288995, there is no canonical definition to state claims against.
-/

/-! ## A288995.P2693754768157889214

`12*(A288968(n+1)-2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A288995.P2693754768157889214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * (A288968 (n + 1) - 2)

end

end A288995.P2693754768157889214

/-! ## A288995.P2702333446313350157

`1/(n+1)*∑{d}[n+1, A008683((n+1)/#)*A288877(#)]`
-/

namespace A288995.P2702333446313350157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ d ∈ Nat.divisors (f1 n), A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A288877 d : ℤ) : ℚ)

end

end A288995.P2702333446313350157

/-!
# A288996: Length of n-th iterate of the mapping 00->0010, 01->001, 10->000, starting with 00.

The programs for A288996, there is no canonical definition to state claims against.
-/

/-! ## A288996.P18199393638972920818

`A287439(n)+A189632(A064184(n))`
-/

namespace A288996.P18199393638972920818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287439 n + A189632 (A064184 n).toNat

end

end A288996.P18199393638972920818

/-! ## A288996.P4597773852281465184

`A325328(A302018(n))+A078140(n+1)`
-/

namespace A288996.P4597773852281465184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325328 (A302018 n).toNat + A078140 (n + 1)

end

end A288996.P4597773852281465184

/-! ## A288996.P2771423268114526156

`A257639(A027068(n+2))+A008937(n)`
-/

namespace A288996.P2771423268114526156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257639 (A027068 (n + 2)).toNat + A008937 n

end

end A288996.P2771423268114526156

/-! ## A288996.P15793221091968265552

`A289019(n+1)-A028422(A064184(n))`
-/

namespace A288996.P15793221091968265552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289019 (n + 1) - A028422 (A064184 n).toNat

end

end A288996.P15793221091968265552

/-! ## A288996.P8074366478436961826

`A117995(n+1)+A001462(A026597(n+1))`
-/

namespace A288996.P8074366478436961826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117995 (n + 1) + A001462 (A026597 (n + 1)).toNat

end

end A288996.P8074366478436961826

/-!
# A288997: Fixed point of the mapping 00->0010, 01->001, 10->001, starting with 00.

The programs for A288997, the canonical program `A288997.P1517214951232274038` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288997 has offset 1).

The definition of A288997 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288997.P17597102903205250224

`char[comp[floor(n*sqrt(2))-4]]`
-/

namespace A288997.P17597102903205250224
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋ - 4

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288997.P17597102903205250224

namespace A288997

/-- `char[comp[floor(n*sqrt(2))-4]]` -/
def P17597102903205250224.Spec : Prop :=
  ∀ n, (P17597102903205250224.a n : ℤ) = A288997 (n + 1)

end A288997

/-! ## A288997.P17464427364552440621

`xor(1, Δ[floor((4+n)/sqrt(2))])`
-/

namespace A288997.P17464427364552440621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(4 + n : ℝ) / Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (f1 (n + 1) - f1 n)

end

end A288997.P17464427364552440621

namespace A288997

/-- `xor(1, Δ[floor((4+n)/sqrt(2))])` -/
def P17464427364552440621.Spec : Prop :=
  ∀ n, P17464427364552440621.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P6255374698097254649

`Δ[fp[A288999(n+1)]]`
-/

namespace A288997.P6255374698097254649
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288999 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288997.P6255374698097254649

namespace A288997

/-- `Δ[fp[A288999(n+1)]]` -/
def P6255374698097254649.Spec : Prop :=
  ∀ n, P6255374698097254649.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P1517214951232274038

`A159684(A081477(n+1)-n)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A288997

/-- `A159684(A081477(n+1)-n)` -/
def P1517214951232274038.Spec : Prop :=
  ∀ n, P1517214951232274038.a n = A288997 (n + 1)

theorem P1517214951232274038.correct : P1517214951232274038.Spec := by
  intro n
  simp only [A288997, Nat.add_sub_cancel]

end A288997

/-! ## A288997.P12415210142245966930

`1-A080764(n+3)`
-/

namespace A288997.P12415210142245966930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A080764 (n + 3)

end

end A288997.P12415210142245966930

namespace A288997

/-- `1-A080764(n+3)` -/
def P12415210142245966930.Spec : Prop :=
  ∀ n, P12415210142245966930.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P7124086129380749262

`A286665(n+3)-A320926(n+3)`
-/

namespace A288997.P7124086129380749262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286665 (n + 3) - A320926 (n + 3)

end

end A288997.P7124086129380749262

namespace A288997

/-- `A286665(n+3)-A320926(n+3)` -/
def P7124086129380749262.Spec : Prop :=
  ∀ n, P7124086129380749262.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P18422099363744339381

`A171588(4+n)`
-/

namespace A288997.P18422099363744339381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171588 (4 + n)

end

end A288997.P18422099363744339381

namespace A288997

/-- `A171588(4+n)` -/
def P18422099363744339381.Spec : Prop :=
  ∀ n, P18422099363744339381.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P11569592810617039410

`log2(Δ[A286924(n+3)])`
-/

namespace A288997.P11569592810617039410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286924 (n + 3)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (f1 (n + 1) - f1 n : ℝ)

end

end A288997.P11569592810617039410

namespace A288997

/-- `log2(Δ[A286924(n+3)])` -/
def P11569592810617039410.Spec : Prop :=
  ∀ n, P11569592810617039410.a n = (A288997 (n + 1) : ℝ)

end A288997

/-! ## A288997.P55389543436681341

`Δ[Δ[A183140(n+2)]]`
-/

namespace A288997.P55389543436681341
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183140 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288997.P55389543436681341

namespace A288997

/-- `Δ[Δ[A183140(n+2)]]` -/
def P55389543436681341.Spec : Prop :=
  ∀ n, P55389543436681341.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P12685201728299630881

`Δ[A183138(n+4)]`
-/

namespace A288997.P12685201728299630881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183138 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288997.P12685201728299630881

namespace A288997

/-- `Δ[A183138(n+4)]` -/
def P12685201728299630881.Spec : Prop :=
  ∀ n, P12685201728299630881.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P6667478498214486627

`Δ[A194920(n+4)]`
-/

namespace A288997.P6667478498214486627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194920 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288997.P6667478498214486627

namespace A288997

/-- `Δ[A194920(n+4)]` -/
def P6667478498214486627.Spec : Prop :=
  ∀ n, P6667478498214486627.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P16862192443557636898

`A289035(n+7)`
-/

namespace A288997.P16862192443557636898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289035 (n + 7)

end

end A288997.P16862192443557636898

namespace A288997

/-- `A289035(n+7)` -/
def P16862192443557636898.Spec : Prop :=
  ∀ n, P16862192443557636898.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P17071671040864123436

`A188398(A007071(n+2))*A188398(n+2)`
-/

namespace A288997.P17071671040864123436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188398 (A007071 (n + 2)).toNat * A188398 (n + 2)

end

end A288997.P17071671040864123436

namespace A288997

/-- `A188398(A007071(n+2))*A188398(n+2)` -/
def P17071671040864123436.Spec : Prop :=
  ∀ n, P17071671040864123436.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P10861507213919619703

`A187969(A187969(n+2)+A081477(n+2))`
-/

namespace A288997.P10861507213919619703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187969 (A187969 (n + 2) + A081477 (n + 2)).toNat

end

end A288997.P10861507213919619703

namespace A288997

/-- `A187969(A187969(n+2)+A081477(n+2))` -/
def P10861507213919619703.Spec : Prop :=
  ∀ n, P10861507213919619703.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P2573073546037517275

`A187969(A187969(n+2)+A080755(n+2))`
-/

namespace A288997.P2573073546037517275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187969 (A187969 (n + 2) + A080755 (n + 2)).toNat

end

end A288997.P2573073546037517275

namespace A288997

/-- `A187969(A187969(n+2)+A080755(n+2))` -/
def P2573073546037517275.Spec : Prop :=
  ∀ n, P2573073546037517275.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P3884997336123557895

`A263844(n+3)%2`
-/

namespace A288997.P3884997336123557895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A263844 (n + 3)) 2

end

end A288997.P3884997336123557895

namespace A288997

/-- `A263844(n+3)%2` -/
def P3884997336123557895.Spec : Prop :=
  ∀ n, P3884997336123557895.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P11259079162286625610

`A188374(n+2)*A263844(n+3)`
-/

namespace A288997.P11259079162286625610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188374 (n + 2) * A263844 (n + 3)

end

end A288997.P11259079162286625610

namespace A288997

/-- `A188374(n+2)*A263844(n+3)` -/
def P11259079162286625610.Spec : Prop :=
  ∀ n, P11259079162286625610.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P13862641867048982041

`A286726(2*(n+4))`
-/

namespace A288997.P13862641867048982041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286726 (2 * (n + 4))

end

end A288997.P13862641867048982041

namespace A288997

/-- `A286726(2*(n+4))` -/
def P13862641867048982041.Spec : Prop :=
  ∀ n, P13862641867048982041.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P8348317330965211116

`A286685(2*n+7)`
-/

namespace A288997.P8348317330965211116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286685 (2 * n + 7)

end

end A288997.P8348317330965211116

namespace A288997

/-- `A286685(2*n+7)` -/
def P8348317330965211116.Spec : Prop :=
  ∀ n, P8348317330965211116.a n = A288997 (n + 1)

end A288997

/-! ## A288997.P2164504018096883987

`A286688(2*n+7)`
-/

namespace A288997.P2164504018096883987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286688 (2 * n + 7)

end

end A288997.P2164504018096883987

namespace A288997

/-- `A286688(2*n+7)` -/
def P2164504018096883987.Spec : Prop :=
  ∀ n, P2164504018096883987.a n = A288997 (n + 1)

end A288997

/-!
# A288998: Positions of 0 in A288997; complement of A288999.

The programs for A288998, the canonical program `A288998.P4338287077442766216` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288998 has offset 1).

The definition of A288998 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288998.P4338287077442766216

`floor((3+n)*sqrt(2))-3`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288998

/-- `floor((3+n)*sqrt(2))-3` -/
def P4338287077442766216.Spec : Prop :=
  ∀ n, P4338287077442766216.a n = A288998 (n + 1)

theorem P4338287077442766216.correct : P4338287077442766216.Spec := by
  intro n
  simp only [A288998, Nat.add_sub_cancel]

end A288998

/-! ## A288998.P16091480942710667139

`∑[runs[floor((4+n)/sqrt(2))]]`
-/

namespace A288998.P16091480942710667139
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(4 + n : ℝ) / Real.sqrt (2 : ℝ)⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288998.P16091480942710667139

namespace A288998

/-- `∑[runs[floor((4+n)/sqrt(2))]]` -/
def P16091480942710667139.Spec : Prop :=
  ∀ n, (P16091480942710667139.a n : ℤ) = A288998 (n + 1)

end A288998

/-! ## A288998.P560997946315062437

`comp[A083051(n)-4]`
-/

namespace A288998.P560997946315062437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083051 n - 4

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288998.P560997946315062437

namespace A288998

/-- `comp[A083051(n)-4]` -/
def P560997946315062437.Spec : Prop :=
  ∀ n, (P560997946315062437.a n : ℤ) = A288998 (n + 1)

end A288998

/-! ## A288998.P977990270377402191

`comp[A184922(1+n)-2]`
-/

namespace A288998.P977990270377402191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184922 (1 + n) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288998.P977990270377402191

namespace A288998

/-- `comp[A184922(1+n)-2]` -/
def P977990270377402191.Spec : Prop :=
  ∀ n, (P977990270377402191.a n : ℤ) = A288998 (n + 1)

end A288998

/-! ## A288998.P762077519306952723

`comp[A001952(n+1)-3]`
-/

namespace A288998.P762077519306952723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001952 (n + 1) - 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288998.P762077519306952723

namespace A288998

/-- `comp[A001952(n+1)-3]` -/
def P762077519306952723.Spec : Prop :=
  ∀ n, (P762077519306952723.a n : ℤ) = A288998 (n + 1)

end A288998

/-! ## A288998.P2978993860549627456

`comp[A188375(2*n+1)-2]`
-/

namespace A288998.P2978993860549627456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188375 (2 * n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288998.P2978993860549627456

namespace A288998

/-- `comp[A188375(2*n+1)-2]` -/
def P2978993860549627456.Spec : Prop :=
  ∀ n, (P2978993860549627456.a n : ℤ) = A288998 (n + 1)

end A288998

/-! ## A288998.P3621041143465752595

`comp[A003152(2*(n+1))-3]`
-/

namespace A288998.P3621041143465752595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003152 (2 * (n + 1)) - 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288998.P3621041143465752595

namespace A288998

/-- `comp[A003152(2*(n+1))-3]` -/
def P3621041143465752595.Spec : Prop :=
  ∀ n, (P3621041143465752595.a n : ℤ) = A288998 (n + 1)

end A288998

/-! ## A288998.P10968507639412698079

`comp[A188298(2*n+3)-4]`
-/

namespace A288998.P10968507639412698079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188298 (2 * n + 3) - 4

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288998.P10968507639412698079

namespace A288998

/-- `comp[A188298(2*n+3)-4]` -/
def P10968507639412698079.Spec : Prop :=
  ∀ n, (P10968507639412698079.a n : ℤ) = A288998 (n + 1)

end A288998

/-! ## A288998.P8037587575556096898

`comp[A003151(n+1)-2+n]`
-/

namespace A288998.P8037587575556096898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003151 (n + 1) - 2 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288998.P8037587575556096898

namespace A288998

/-- `comp[A003151(n+1)-2+n]` -/
def P8037587575556096898.Spec : Prop :=
  ∀ n, (P8037587575556096898.a n : ℤ) = A288998 (n + 1)

end A288998

/-! ## A288998.P17317428462642640976

`comp[A001954(n)-A138330(n+1)]`
-/

namespace A288998.P17317428462642640976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001954 n - A138330 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288998.P17317428462642640976

namespace A288998

/-- `comp[A001954(n)-A138330(n+1)]` -/
def P17317428462642640976.Spec : Prop :=
  ∀ n, (P17317428462642640976.a n : ℤ) = A288998 (n + 1)

end A288998

/-! ## A288998.P14593068469036076024

`comp[comp[A001951(n)]-3]`
-/

namespace A288998.P14593068469036076024
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288998.P14593068469036076024

namespace A288998

/-- `comp[comp[A001951(n)]-3]` -/
def P14593068469036076024.Spec : Prop :=
  ∀ n, (P14593068469036076024.a n : ℤ) = A288998 (n + 1)

end A288998

/-! ## A288998.P11690967475452386032

`comp[A286666(A286666(n+1))-A286666(n+1)]`
-/

namespace A288998.P11690967475452386032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286666 (A286666 (n + 1)).toNat - A286666 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288998.P11690967475452386032

namespace A288998

/-- `comp[A286666(A286666(n+1))-A286666(n+1)]` -/
def P11690967475452386032.Spec : Prop :=
  ∀ n, (P11690967475452386032.a n : ℤ) = A288998 (n + 1)

end A288998

/-! ## A288998.P6434102474673915422

`A188397(A286926(n+1))`
-/

namespace A288998.P6434102474673915422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188397 (A286926 (n + 1)).toNat

end

end A288998.P6434102474673915422

namespace A288998

/-- `A188397(A286926(n+1))` -/
def P6434102474673915422.Spec : Prop :=
  ∀ n, P6434102474673915422.a n = A288998 (n + 1)

end A288998

/-! ## A288998.P3866666757755597593

`∩[A188397(n+1), A286997(n+1)]`
-/

namespace A288998.P3866666757755597593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188397 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286997 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288998.P3866666757755597593

namespace A288998

/-- `∩[A188397(n+1), A286997(n+1)]` -/
def P3866666757755597593.Spec : Prop :=
  ∀ n, (P3866666757755597593.a n : ℤ) = A288998 (n + 1)

end A288998

/-! ## A288998.P14580743533227227902

`filter[A286997(n+1), A188395(#)]`
-/

namespace A288998.P14580743533227227902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286997 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188395 (f1 j).toNat = 1) n)

end

end A288998.P14580743533227227902

namespace A288998

/-- `filter[A286997(n+1), A188395(#)]` -/
def P14580743533227227902.Spec : Prop :=
  ∀ n, P14580743533227227902.a n = A288998 (n + 1)

end A288998

/-! ## A288998.P16065144025661114800

`fp[∑[A080764(n+2)]]`
-/

namespace A288998.P16065144025661114800
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080764 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A288998.P16065144025661114800

namespace A288998

/-- `fp[∑[A080764(n+2)]]` -/
def P16065144025661114800.Spec : Prop :=
  ∀ n, (P16065144025661114800.a n : ℤ) = A288998 (n + 1)

end A288998

/-! ## A288998.P1707061734235918602

`eq[1, A099501(n+3)]`
-/

namespace A288998.P1707061734235918602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099501 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288998.P1707061734235918602

namespace A288998

/-- `eq[1, A099501(n+3)]` -/
def P1707061734235918602.Spec : Prop :=
  ∀ n, (P1707061734235918602.a n : ℤ) = A288998 (n + 1)

end A288998

/-! ## A288998.P10954864135528040371

`eq[2, A261865(n+3)]`
-/

namespace A288998.P10954864135528040371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261865 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288998.P10954864135528040371

namespace A288998

/-- `eq[2, A261865(n+3)]` -/
def P10954864135528040371.Spec : Prop :=
  ∀ n, (P10954864135528040371.a n : ℤ) = A288998 (n + 1)

end A288998

/-! ## A288998.P2909259238535867021

`A049472(A187967(n+1)+2*n+1)`
-/

namespace A288998.P2909259238535867021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049472 (A187967 (n + 1) + (2 * n + 1 : ℤ)).toNat

end

end A288998.P2909259238535867021

namespace A288998

/-- `A049472(A187967(n+1)+2*n+1)` -/
def P2909259238535867021.Spec : Prop :=
  ∀ n, P2909259238535867021.a n = A288998 (n + 1)

end A288998

/-! ## A288998.P4256355245478251249

`A002024(A247890(n+1))`
-/

namespace A288998.P4256355245478251249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A247890 (n + 1)).toNat

end

end A288998.P4256355245478251249

namespace A288998

/-- `A002024(A247890(n+1))` -/
def P4256355245478251249.Spec : Prop :=
  ∀ n, P4256355245478251249.a n = A288998 (n + 1)

end A288998

/-!
# A288999: Positions of 1 in A288997; complement of A288998.

The programs for A288999, the canonical program `A288999.P2126142726209126235` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288999 has offset 1).

The definition of A288999 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288999.P18317177642836411771

`comp[floor(n*sqrt(2))-4]+1`
-/

namespace A288999.P18317177642836411771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (2 : ℝ)⌋ - 4

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288999.P18317177642836411771

namespace A288999

/-- `comp[floor(n*sqrt(2))-4]+1` -/
def P18317177642836411771.Spec : Prop :=
  ∀ n, (P18317177642836411771.a n : ℤ) = A288999 (n + 1)

end A288999

/-! ## A288999.P15841884458150653395

`∑[2+runs[floor((2+n)/sqrt(2))]]`
-/

namespace A288999.P15841884458150653395
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 + n : ℝ) / Real.sqrt (2 : ℝ)⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288999.P15841884458150653395

namespace A288999

/-- `∑[2+runs[floor((2+n)/sqrt(2))]]` -/
def P15841884458150653395.Spec : Prop :=
  ∀ n, (P15841884458150653395.a n : ℤ) = A288999 (n + 1)

end A288999

/-! ## A288999.P11922284723109010318

`∑[2+Δ[ceil((n+1)*sqrt(2))]!]`
-/

namespace A288999.P11922284723109010318
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) * Real.sqrt (2 : ℝ)⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + Nat.factorial (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288999.P11922284723109010318

namespace A288999

/-- `∑[2+Δ[ceil((n+1)*sqrt(2))]!]` -/
def P11922284723109010318.Spec : Prop :=
  ∀ n, (P11922284723109010318.a n : ℤ) = A288999 (n + 1)

end A288999

/-! ## A288999.P2126142726209126235

`∑[3+A159684(n)]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288999

/-- `∑[3+A159684(n)]` -/
def P2126142726209126235.Spec : Prop :=
  ∀ n, P2126142726209126235.a n = A288999 (n + 1)

theorem P2126142726209126235.correct : P2126142726209126235.Spec := by
  intro n
  simp only [A288999, Nat.add_sub_cancel]

end A288999

/-! ## A288999.P13021524493484119818

`∑[1+A097509(n+1)]`
-/

namespace A288999.P13021524493484119818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A097509 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288999.P13021524493484119818

namespace A288999

/-- `∑[1+A097509(n+1)]` -/
def P13021524493484119818.Spec : Prop :=
  ∀ n, P13021524493484119818.a n = A288999 (n + 1)

end A288999

/-! ## A288999.P3008348677052746827

`∑[A276862(n+1)+1]`
-/

namespace A288999.P3008348677052746827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276862 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288999.P3008348677052746827

namespace A288999

/-- `∑[A276862(n+1)+1]` -/
def P3008348677052746827.Spec : Prop :=
  ∀ n, P3008348677052746827.a n = A288999 (n + 1)

end A288999

/-! ## A288999.P13125896659663131924

`∑[A006337(n+1)+2]`
-/

namespace A288999.P13125896659663131924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006337 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288999.P13125896659663131924

namespace A288999

/-- `∑[A006337(n+1)+2]` -/
def P13125896659663131924.Spec : Prop :=
  ∀ n, P13125896659663131924.a n = A288999 (n + 1)

end A288999

/-! ## A288999.P2086339340114724357

`∑[4-A144611(n+1)]`
-/

namespace A288999.P2086339340114724357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - A144611 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288999.P2086339340114724357

namespace A288999

/-- `∑[4-A144611(n+1)]` -/
def P2086339340114724357.Spec : Prop :=
  ∀ n, P2086339340114724357.a n = A288999 (n + 1)

end A288999

/-! ## A288999.P10274753892692769620

`∑[5-A080763(n+1)]`
-/

namespace A288999.P10274753892692769620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - A080763 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288999.P10274753892692769620

namespace A288999

/-- `∑[5-A080763(n+1)]` -/
def P10274753892692769620.Spec : Prop :=
  ∀ n, P10274753892692769620.a n = A288999 (n + 1)

end A288999

/-! ## A288999.P4942347311183559511

`∪[A188383(n+1), A188396(n+1)]`
-/

namespace A288999.P4942347311183559511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188383 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A288999.P4942347311183559511

namespace A288999

/-- `∪[A188383(n+1), A188396(n+1)]` -/
def P4942347311183559511.Spec : Prop :=
  ∀ n, (P4942347311183559511.a n : ℤ) = A288999 (n + 1)

end A288999

/-! ## A288999.P7999238699200772801

`∑[A276864(2+n)]`
-/

namespace A288999.P7999238699200772801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276864 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288999.P7999238699200772801

namespace A288999

/-- `∑[A276864(2+n)]` -/
def P7999238699200772801.Spec : Prop :=
  ∀ n, P7999238699200772801.a n = A288999 (n + 1)

end A288999

/-! ## A288999.P6622824979723719344

`Δ[A194102(n+1)+n²]`
-/

namespace A288999.P6622824979723719344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194102 (n + 1) + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288999.P6622824979723719344

namespace A288999

/-- `Δ[A194102(n+1)+n²]` -/
def P6622824979723719344.Spec : Prop :=
  ∀ n, P6622824979723719344.a n = A288999 (n + 1)

end A288999

/-! ## A288999.P16678433772763682478

`A001953(A082845(n+1))`
-/

namespace A288999.P16678433772763682478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001953 (A082845 (n + 1)).toNat

end

end A288999.P16678433772763682478

namespace A288999

/-- `A001953(A082845(n+1))` -/
def P16678433772763682478.Spec : Prop :=
  ∀ n, P16678433772763682478.a n = A288999 (n + 1)

end A288999

/-! ## A288999.P12314950042359452819

`A097432(A001951(n+2)+n)`
-/

namespace A288999.P12314950042359452819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097432 (A001951 (n + 2) + (n : ℤ)).toNat

end

end A288999.P12314950042359452819

namespace A288999

/-- `A097432(A001951(n+2)+n)` -/
def P12314950042359452819.Spec : Prop :=
  ∀ n, P12314950042359452819.a n = A288999 (n + 1)

end A288999

/-! ## A288999.P4436452372462791750

`A136119(A001951(n+2)+n)`
-/

namespace A288999.P4436452372462791750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136119 (A001951 (n + 2) + (n : ℤ)).toNat

end

end A288999.P4436452372462791750

namespace A288999

/-- `A136119(A001951(n+2)+n)` -/
def P4436452372462791750.Spec : Prop :=
  ∀ n, P4436452372462791750.a n = A288999 (n + 1)

end A288999

/-! ## A288999.P16847394752282075098

`A395101(A286666(n+2))`
-/

namespace A288999.P16847394752282075098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395101 (A286666 (n + 2)).toNat

end

end A288999.P16847394752282075098

namespace A288999

/-- `A395101(A286666(n+2))` -/
def P16847394752282075098.Spec : Prop :=
  ∀ n, P16847394752282075098.a n = A288999 (n + 1)

end A288999

/-! ## A288999.P8120308384586125022

`filter[A090964(n), A288997(#)]`
-/

namespace A288999.P8120308384586125022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090964 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288997 (f1 j).toNat = 1) n)

end

end A288999.P8120308384586125022

namespace A288999

/-- `filter[A090964(n), A288997(#)]` -/
def P8120308384586125022.Spec : Prop :=
  ∀ n, P8120308384586125022.a n = A288999 (n + 1)

end A288999

/-! ## A288999.P18336942282365232616

`filter[A092486(n), A288997(#)]`
-/

namespace A288999.P18336942282365232616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092486 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288997 (f1 j).toNat = 1) n)

end

end A288999.P18336942282365232616

namespace A288999

/-- `filter[A092486(n), A288997(#)]` -/
def P18336942282365232616.Spec : Prop :=
  ∀ n, P18336942282365232616.a n = A288999 (n + 1)

end A288999

/-! ## A288999.P6523819963089906377

`filter[A116966(n), A288997(#)]`
-/

namespace A288999.P6523819963089906377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288997 (f1 j).toNat = 1) n)

end

end A288999.P6523819963089906377

namespace A288999

/-- `filter[A116966(n), A288997(#)]` -/
def P6523819963089906377.Spec : Prop :=
  ∀ n, P6523819963089906377.a n = A288999 (n + 1)

end A288999

/-! ## A288999.P13590246049429082199

`filter[A214857(n), A288997(#)]`
-/

namespace A288999.P13590246049429082199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214857 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288997 (f1 j).toNat = 1) n)

end

end A288999.P13590246049429082199

namespace A288999

/-- `filter[A214857(n), A288997(#)]` -/
def P13590246049429082199.Spec : Prop :=
  ∀ n, P13590246049429082199.a n = A288999 (n + 1)

end A288999

