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
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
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
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A026500: For n >= 3, a(n) = least positive integer > a(n-1) and not a(i)^2 + a(j)^2 + a(k)^2 for 1<=i<=j<=k<=n.

The programs for A026500, there is no canonical definition to state claims against.
-/

/-! ## A026500.P11208394755474467780

`∑[A284011(A097581(n+1))/2]`
-/

namespace A026500.P11208394755474467780
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A284011 (A097581 (n + 1)).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026500.P11208394755474467780

/-! ## A026500.P72915029465967320

`lt[A165779(n+1), A181822(2*(n+1))]+1`
-/

namespace A026500.P72915029465967320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165779 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181822 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A026500.P72915029465967320

/-! ## A026500.P5040563502209818440

`∑[A003056(A284011(A097581(n+1)))]`
-/

namespace A026500.P5040563502209818440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A284011 (A097581 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026500.P5040563502209818440

/-! ## A026500.P5916728844147102321

`A004525(∑[A284011(A097581(n+1))])`
-/

namespace A026500.P5916728844147102321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284011 (A097581 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A026500.P5916728844147102321

/-! ## A026500.P18366779820164699120

`A038572(∑[A284011(A097581(n+1))])`
-/

namespace A026500.P18366779820164699120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284011 (A097581 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A026500.P18366779820164699120

/-!
# A026501: a(n) = least positive integer > a(n-1) and not a(j)*a(k) + a(k)*a(i) + a(i)*a(j) for 1<=i<j<k<n.

The programs for A026501, there is no canonical definition to state claims against.
-/

/-! ## A026501.P14384343763091053580

`A000926(n+1)-A210715(∑[A185284(n)])`
-/

namespace A026501.P14384343763091053580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000926 (n + 1) - A210715 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A026501.P14384343763091053580

/-! ## A026501.P5355054093325546731

`∪[A000926(n+1), A365877(A000142(n+2))]`
-/

namespace A026501.P5355054093325546731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000926 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365877 (A000142 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A026501.P5355054093325546731

/-!
# A026503: a(n) = least positive integer > a(n-1) and not a(j)*a(k) + a(k)*a(i) + a(i)*a(j) for 1<=i<j<k<=n.

The programs for A026503, there is no canonical definition to state claims against.
-/

/-! ## A026503.P1955680584977113109

`lt[A049345(A114699(n)), A110657(n)]`
-/

namespace A026503.P1955680584977113109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049345 (A114699 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110657 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026503.P1955680584977113109

/-! ## A026503.P7134365639496854451

`lt[A070211(A280698(n+1)), A166044(n)]`
-/

namespace A026503.P7134365639496854451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070211 (A280698 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166044 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026503.P7134365639496854451

/-! ## A026503.P3094325550605375566

`lt[A050393(n+1)+2, A240695(n+1)]`
-/

namespace A026503.P3094325550605375566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050393 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240695 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026503.P3094325550605375566

/-! ## A026503.P1189469145226636767

`lt[A073145(n), A064663(A000292(n+1))]`
-/

namespace A026503.P1189469145226636767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073145 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064663 (A000292 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026503.P1189469145226636767

/-! ## A026503.P4874581976954310911

`lt[A096419(2*n+1), A000009(A377021(n+1))]`
-/

namespace A026503.P4874581976954310911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096419 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (A377021 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026503.P4874581976954310911

/-!
# A026504: a(n) = least positive integer > a(n-1) and not a(j)*a(k) + a(k)*a(i) + a(i)*a(j) for 1<=i<=j<=k<=n.

The programs for A026504, there is no canonical definition to state claims against.
-/

/-! ## A026504.P18313246665112082508

`lt[A339721(n+1), A114327(A213598(n))]`
-/

namespace A026504.P18313246665112082508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339721 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114327 (A213598 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026504.P18313246665112082508

/-! ## A026504.P15038398702825710535

`lt[A347229(n+1), A347231(A347188(n+1))]`
-/

namespace A026504.P15038398702825710535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347231 (A347188 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026504.P15038398702825710535

/-! ## A026504.P1908618351076667472

`lt[A008836(n+1), A030214(A280773(n+1))]`
-/

namespace A026504.P1908618351076667472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030214 (A280773 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026504.P1908618351076667472

/-!
# A026505: a(n) is the least positive integer > a(n-1) and not a(j)*a(k) + a(k)*a(i) + a(i)*a(j) for 1 <= i < j < k <= n.

The programs for A026505, there is no canonical definition to state claims against.
-/

/-! ## A026505.P3618707430532544746

`A057428(A204657(n+1))+A026419(n+1)`
-/

namespace A026505.P3618707430532544746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 (A204657 (n + 1)).toNat + A026419 (n + 1)

end

end A026505.P3618707430532544746

/-! ## A026505.P14850422399546404242

`A057428(A097092(n+5))+A026419(n+1)`
-/

namespace A026505.P14850422399546404242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 (A097092 (n + 5)).toNat + A026419 (n + 1)

end

end A026505.P14850422399546404242

/-! ## A026505.P9300138761526050225

`A026419(n+1)-A157928(A026502(n+1)²)`
-/

namespace A026505.P9300138761526050225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026419 (n + 1) - A157928 (A026502 (n + 1) ^ 2).toNat

end

end A026505.P9300138761526050225

/-! ## A026505.P11363270969473520279

`A057428(A085150(n+1))+A026419(n+1)`
-/

namespace A026505.P11363270969473520279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 (A085150 (n + 1)).toNat + A026419 (n + 1)

end

end A026505.P11363270969473520279

/-!
# A026506: a(n) = least positive integer > a(n-1) and not a(j)*a(k) + a(k)*a(i) + a(i)*a(j) for 1<=i<=j<=k<=n.

The programs for A026506, there is no canonical definition to state claims against.
-/

/-! ## A026506.P3214593243005342054

`A026426(n+1)-A057427(A001523(n))`
-/

namespace A026506.P3214593243005342054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026426 (n + 1) - A057427 (A001523 n).toNat

end

end A026506.P3214593243005342054

/-! ## A026506.P11089078390544981062

`A026426(n+1)-A001065(A002385(n+1))`
-/

namespace A026506.P11089078390544981062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026426 (n + 1) - A001065 (A002385 (n + 1)).toNat

end

end A026506.P11089078390544981062

/-! ## A026506.P17111300505580762533

`A026426(n+1)-A001065(A084755(n+1))`
-/

namespace A026506.P17111300505580762533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026426 (n + 1) - A001065 (A084755 (n + 1)).toNat

end

end A026506.P17111300505580762533

/-! ## A026506.P11586901342926237797

`A026426(n+1)-A032741(A056210(n+1))`
-/

namespace A026506.P11586901342926237797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026426 (n + 1) - A032741 (A056210 (n + 1)).toNat

end

end A026506.P11586901342926237797

/-! ## A026506.P14804482098050170817

`A057428(A206806(n+2))+A026426(n+1)`
-/

namespace A026506.P14804482098050170817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 (A206806 (n + 2)).toNat + A026426 (n + 1)

end

end A026506.P14804482098050170817

/-!
# A026508: a(n) = least positive integer > a(n-1) and not (a(i)+a(j))^2 - a(k)^2 for 1<=i<=j<=k<=n.

The programs for A026508, there is no canonical definition to state claims against.
-/

/-! ## A026508.P12950020548871754337

`lt[A125181(A065764(n+1)), A008000(n)]`
-/

namespace A026508.P12950020548871754337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125181 (A065764 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008000 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026508.P12950020548871754337

/-! ## A026508.P18214005839315726271

`∑[A001221(A102131(n+1)-2^n)]`
-/

namespace A026508.P18214005839315726271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A102131 (n + 1) - (2 ^ n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026508.P18214005839315726271

/-! ## A026508.P3328649302510102459

`lt[A346871(n+1), dr(A193258(2*(n+2)))]`
-/

namespace A026508.P3328649302510102459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346871 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A193258 (2 * (n + 2)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A026508.P3328649302510102459

/-! ## A026508.P17517140904606059932

`∑[A007913(A078314(A250266(n)))]`
-/

namespace A026508.P17517140904606059932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A078314 (A250266 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026508.P17517140904606059932

/-! ## A026508.P15565654165754693563

`∑[A087802(A028263(A003512(n+1)))]`
-/

namespace A026508.P15565654165754693563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087802 (A028263 (A003512 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026508.P15565654165754693563

/-!
# A026509: a(n) = least positive integer > a(n-1) and not (a(i)+a(j))^2 - a(k)^2 for 1<=i<j<k<=n.

The programs for A026509, there is no canonical definition to state claims against.
-/

/-! ## A026509.P9358337850498215861

`∑[A156264(A090835(n+2))]`
-/

namespace A026509.P9358337850498215861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156264 (A090835 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026509.P9358337850498215861

/-!
# A026510: a(n) = least positive integer > a(n-1) and not (a(i)+a(j))^2 - a(k)^2 for 1<=i<=j<=k<=n.

The programs for A026510, there is no canonical definition to state claims against.
-/

/-! ## A026510.P4105891491110467107

`lt[n%2-a(floor(n/2)), 1]%A114011(3*n+5)` with `a(0)=1, a(1)=0`
-/

namespace A026510.P4105891491110467107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  ((n % 2 : ℕ) : ℤ) - f1 ⌊(n : ℚ) / 2⌋.toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ) (A114011 (3 * n + 5))

end

end A026510.P4105891491110467107

/-! ## A026510.P17182000702813876332

`∑[A030312(∑[A286796(n)])]`
-/

namespace A026510.P17182000702813876332
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286796 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030312 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026510.P17182000702813876332

/-! ## A026510.P6342845877263690466

`eq[C(2, n+2), A245536(A253563(n))]`
-/

namespace A026510.P6342845877263690466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245536 (A253563 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A026510.P6342845877263690466

/-! ## A026510.P6377325477409298380

`eq[A000007(n), A245536(A253563(n))]`
-/

namespace A026510.P6377325477409298380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245536 (A253563 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A026510.P6377325477409298380

/-! ## A026510.P1269191453008254873

`eq[A000038(n), A245536(A253563(n))]`
-/

namespace A026510.P1269191453008254873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245536 (A253563 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A026510.P1269191453008254873

/-!
# A026513: a(n) = t(2+3n), where t = A001285 (Thue-Morse sequence).

The programs for A026513, the canonical program `A026513.P10329277851152650728` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026513 has offset 0).

The definition of A026513 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A026513.P10329277851152650728

`1+A000120(3*n+2)%2`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A026513

/-- `1+A000120(3*n+2)%2` -/
def P10329277851152650728.Spec : Prop :=
  ∀ n, P10329277851152650728.a n = A026513 n

theorem P10329277851152650728.correct : P10329277851152650728.Spec := by
  intro n
  simp only [A026513]

end A026513

/-! ## A026513.P8673088029594760325

`A293164(n)+1`
-/

namespace A026513.P8673088029594760325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293164 n + 1

end

end A026513.P8673088029594760325

namespace A026513

/-- `A293164(n)+1` -/
def P8673088029594760325.Spec : Prop :=
  ∀ n, P8673088029594760325.a n = A026513 n

end A026513

/-! ## A026513.P9379531912217294533

`A046819(n)%2+1`
-/

namespace A026513.P9379531912217294533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046819 n) 2 + 1

end

end A026513.P9379531912217294533

namespace A026513

/-- `A046819(n)%2+1` -/
def P9379531912217294533.Spec : Prop :=
  ∀ n, P9379531912217294533.a n = A026513 n

end A026513

/-! ## A026513.P4773440865576432731

`2-A228495(6*n+5)`
-/

namespace A026513.P4773440865576432731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A228495 (6 * n + 5)

end

end A026513.P4773440865576432731

namespace A026513

/-- `2-A228495(6*n+5)` -/
def P4773440865576432731.Spec : Prop :=
  ∀ n, P4773440865576432731.a n = A026513 n

end A026513

/-! ## A026513.P14718587472079138057

`A001316(3*n+2)%3`
-/

namespace A026513.P14718587472079138057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001316 (3 * n + 2)) 3

end

end A026513.P14718587472079138057

namespace A026513

/-- `A001316(3*n+2)%3` -/
def P14718587472079138057.Spec : Prop :=
  ∀ n, P14718587472079138057.a n = A026513 n

end A026513

/-! ## A026513.P10419931469605910547

`A305422(3*n+2)%2+1`
-/

namespace A026513.P10419931469605910547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A305422 (3 * n + 2)) 2 + 1

end

end A026513.P10419931469605910547

namespace A026513

/-- `A305422(3*n+2)%2+1` -/
def P10419931469605910547.Spec : Prop :=
  ∀ n, P10419931469605910547.a n = A026513 n

end A026513

/-! ## A026513.P994194381020509051

`A000034(A046819(n))`
-/

namespace A026513.P994194381020509051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A046819 n).toNat

end

end A026513.P994194381020509051

namespace A026513

/-- `A000034(A046819(n))` -/
def P994194381020509051.Spec : Prop :=
  ∀ n, P994194381020509051.a n = A026513 n

end A026513

/-! ## A026513.P13809645608822973312

`A000035(A046819(n)²)+1`
-/

namespace A026513.P13809645608822973312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A046819 n ^ 2).toNat + 1

end

end A026513.P13809645608822973312

namespace A026513

/-- `A000035(A046819(n)²)+1` -/
def P13809645608822973312.Spec : Prop :=
  ∀ n, P13809645608822973312.a n = A026513 n

end A026513

/-! ## A026513.P4657584478557677662

`A005680(A001316(2*n+n+2))`
-/

namespace A026513.P4657584478557677662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005680 (A001316 (2 * n + (n + 2))).toNat

end

end A026513.P4657584478557677662

namespace A026513

/-- `A005680(A001316(2*n+n+2))` -/
def P4657584478557677662.Spec : Prop :=
  ∀ n, P4657584478557677662.a n = A026513 n

end A026513

/-! ## A026513.P5246335074331622352

`A010059(A173732(n))+1`
-/

namespace A026513.P5246335074331622352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 (A173732 n).toNat + 1

end

end A026513.P5246335074331622352

namespace A026513

/-- `A010059(A173732(n))+1` -/
def P5246335074331622352.Spec : Prop :=
  ∀ n, P5246335074331622352.a n = A026513 n

end A026513

/-! ## A026513.P1672715807460502229

`A010060(3*n+2)+1`
-/

namespace A026513.P1672715807460502229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (3 * n + 2) + 1

end

end A026513.P1672715807460502229

namespace A026513

/-- `A010060(3*n+2)+1` -/
def P1672715807460502229.Spec : Prop :=
  ∀ n, P1672715807460502229.a n = A026513 n

end A026513

/-! ## A026513.P11784730036150762493

`A163542(A017629(n))`
-/

namespace A026513.P11784730036150762493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163542 (A017629 n).toNat

end

end A026513.P11784730036150762493

namespace A026513

/-- `A163542(A017629(n))` -/
def P11784730036150762493.Spec : Prop :=
  ∀ n, P11784730036150762493.a n = A026513 n

end A026513

/-! ## A026513.P1122952187965067669

`A026498(A047485(n+1))`
-/

namespace A026513.P1122952187965067669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026498 (A047485 (n + 1)).toNat

end

end A026513.P1122952187965067669

namespace A026513

/-- `A026498(A047485(n+1))` -/
def P1122952187965067669.Spec : Prop :=
  ∀ n, P1122952187965067669.a n = A026513 n

end A026513

/-! ## A026513.P1844070683492548186

`A026498(Δ[n²])`
-/

namespace A026513.P1844070683492548186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026498 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A026513.P1844070683492548186

namespace A026513

/-- `A026498(Δ[n²])` -/
def P1844070683492548186.Spec : Prop :=
  ∀ n, P1844070683492548186.a n = A026513 n

end A026513

/-! ## A026513.P3427011365731459836

`A293163(Δ[n²])+1`
-/

namespace A026513.P3427011365731459836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293163 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A026513.P3427011365731459836

namespace A026513

/-- `A293163(Δ[n²])+1` -/
def P3427011365731459836.Spec : Prop :=
  ∀ n, P3427011365731459836.a n = A026513 n

end A026513

/-! ## A026513.P12948431753506304844

`2-A293164(Δ[n²])`
-/

namespace A026513.P12948431753506304844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A293164 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A026513.P12948431753506304844

namespace A026513

/-- `2-A293164(Δ[n²])` -/
def P12948431753506304844.Spec : Prop :=
  ∀ n, P12948431753506304844.a n = A026513 n

end A026513

/-! ## A026513.P13713982082304370993

`gcd(2, A240883(2*n+1))`
-/

namespace A026513.P13713982082304370993
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A240883 (2 * n + 1))

end

end A026513.P13713982082304370993

namespace A026513

/-- `gcd(2, A240883(2*n+1))` -/
def P13713982082304370993.Spec : Prop :=
  ∀ n, (P13713982082304370993.a n : ℤ) = A026513 n

end A026513

/-! ## A026513.P5019112970039104353

`and(1, A046818(2*n+1))+1`
-/

namespace A026513.P5019112970039104353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A046818 (2 * n + 1)) + 1

end

end A026513.P5019112970039104353

namespace A026513

/-- `and(1, A046818(2*n+1))+1` -/
def P5019112970039104353.Spec : Prop :=
  ∀ n, P5019112970039104353.a n = A026513 n

end A026513

/-! ## A026513.P11425567548492741815

`A001285(3*n+2)`
-/

namespace A026513.P11425567548492741815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (3 * n + 2)

end

end A026513.P11425567548492741815

namespace A026513

/-- `A001285(3*n+2)` -/
def P11425567548492741815.Spec : Prop :=
  ∀ n, P11425567548492741815.a n = A026513 n

end A026513

/-! ## A026513.P2934570375356293508

`A122458(A000120(A075677(n+1))²)`
-/

namespace A026513.P2934570375356293508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122458 (A000120 (A075677 (n + 1)).toNat ^ 2).toNat

end

end A026513.P2934570375356293508

namespace A026513

/-- `A122458(A000120(A075677(n+1))²)` -/
def P2934570375356293508.Spec : Prop :=
  ∀ n, P2934570375356293508.a n = A026513 n

end A026513

/-!
# A026514: a(n) = least positive integer > a(n-1) and not (a(i)+a(j))^2 + a(k)^2 for 1<=i<=j<=k<=n.

The programs for A026514, there is no canonical definition to state claims against.
-/

/-! ## A026514.P5122929527494510689

`lt[A084402(n+1), A084401(A005235(n+1))]`
-/

namespace A026514.P5122929527494510689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084401 (A005235 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026514.P5122929527494510689

/-! ## A026514.P1041528149073610897

`lt[A300219(n+1), A218320(A025011(n+1))]`
-/

namespace A026514.P1041528149073610897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300219 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218320 (A025011 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026514.P1041528149073610897

/-! ## A026514.P460457564785613331

`lt[A008482(n), A258651(A335513(2*n+5))]`
-/

namespace A026514.P460457564785613331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008482 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258651 (A335513 (2 * n + 5)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026514.P460457564785613331

/-! ## A026514.P10517091419897783340

`lt[A202394(A162507(2*(n+3))), 1]`
-/

namespace A026514.P10517091419897783340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202394 (A162507 (2 * (n + 3))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A026514.P10517091419897783340

/-! ## A026514.P608291260089972687

`lt[A120730(n), A010436(A027748(n+1))]`
-/

namespace A026514.P608291260089972687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120730 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010436 (A027748 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026514.P608291260089972687

/-!
# A026515: a(n) = length of n-th run of identical symbols in A026513.

The programs for A026515, the canonical program `A026515.P8276323896044920095` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026515 has offset 1).

The definition of A026515 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3337 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A026515.P2850938190547951388

`runs[A026513(n)]`
-/

namespace A026515.P2850938190547951388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026513 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026515.P2850938190547951388

namespace A026515

/-- `runs[A026513(n)]` -/
def P2850938190547951388.Spec : Prop :=
  ∀ n, (P2850938190547951388.a n : ℤ) = A026515 (n + 1)

end A026515

/-! ## A026515.P18444173793595004420

`runs[A293164(n)]`
-/

namespace A026515.P18444173793595004420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293164 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026515.P18444173793595004420

namespace A026515

/-- `runs[A293164(n)]` -/
def P18444173793595004420.Spec : Prop :=
  ∀ n, (P18444173793595004420.a n : ℤ) = A026515 (n + 1)

end A026515

/-! ## A026515.P8276323896044920095

`Δ[eq[A101660(n), A285383(n+1)]]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A026515

/-- `Δ[eq[A101660(n), A285383(n+1)]]` -/
def P8276323896044920095.Spec : Prop :=
  ∀ n, P8276323896044920095.a n = A026515 (n + 1)

theorem P8276323896044920095.correct : P8276323896044920095.Spec := by
  intro n
  simp only [A026515, Nat.add_sub_cancel]

end A026515

/-! ## A026515.P14070918186174346899

`runs[A010060(3*n+2)]`
-/

namespace A026515.P14070918186174346899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026515.P14070918186174346899

namespace A026515

/-- `runs[A010060(3*n+2)]` -/
def P14070918186174346899.Spec : Prop :=
  ∀ n, (P14070918186174346899.a n : ℤ) = A026515 (n + 1)

end A026515

/-! ## A026515.P7502660576676292890

`runs[A071053(3*n+2)%4]`
-/

namespace A026515.P7502660576676292890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A071053 (3 * n + 2)) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026515.P7502660576676292890

namespace A026515

/-- `runs[A071053(3*n+2)%4]` -/
def P7502660576676292890.Spec : Prop :=
  ∀ n, (P7502660576676292890.a n : ℤ) = A026515 (n + 1)

end A026515

/-! ## A026515.P10942172838602106390

`runs[and(2, A005823(3*(n+1)))]`
-/

namespace A026515.P10942172838602106390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A005823 (3 * (n + 1)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026515.P10942172838602106390

namespace A026515

/-- `runs[and(2, A005823(3*(n+1)))]` -/
def P10942172838602106390.Spec : Prop :=
  ∀ n, (P10942172838602106390.a n : ℤ) = A026515 (n + 1)

end A026515

/-! ## A026515.P2791706707879245584

`runs[A026498(2*n+1)]`
-/

namespace A026515.P2791706707879245584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026498 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026515.P2791706707879245584

namespace A026515

/-- `runs[A026498(2*n+1)]` -/
def P2791706707879245584.Spec : Prop :=
  ∀ n, (P2791706707879245584.a n : ℤ) = A026515 (n + 1)

end A026515

/-! ## A026515.P17733581886985018997

`runs[A293163(2*n+1)]`
-/

namespace A026515.P17733581886985018997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293163 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026515.P17733581886985018997

namespace A026515

/-- `runs[A293163(2*n+1)]` -/
def P17733581886985018997.Spec : Prop :=
  ∀ n, (P17733581886985018997.a n : ℤ) = A026515 (n + 1)

end A026515

/-! ## A026515.P5466587401488189026

`runs[A001285(3*n+2)]`
-/

namespace A026515.P5466587401488189026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026515.P5466587401488189026

namespace A026515

/-- `runs[A001285(3*n+2)]` -/
def P5466587401488189026.Spec : Prop :=
  ∀ n, (P5466587401488189026.a n : ℤ) = A026515 (n + 1)

end A026515

/-! ## A026515.P6845393969505430527

`runs[A005836(3*(n+1))%2]`
-/

namespace A026515.P6845393969505430527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005836 (3 * (n + 1))) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026515.P6845393969505430527

namespace A026515

/-- `runs[A005836(3*(n+1))%2]` -/
def P6845393969505430527.Spec : Prop :=
  ∀ n, (P6845393969505430527.a n : ℤ) = A026515 (n + 1)

end A026515

/-! ## A026515.P8007862883753588879

`runs[A023729(3*(n+1))%2]`
-/

namespace A026515.P8007862883753588879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023729 (3 * (n + 1))) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026515.P8007862883753588879

namespace A026515

/-- `runs[A023729(3*(n+1))%2]` -/
def P8007862883753588879.Spec : Prop :=
  ∀ n, (P8007862883753588879.a n : ℤ) = A026515 (n + 1)

end A026515

/-! ## A026515.P11382441567116770247

`runs[A000120(3*n+2)%2]`
-/

namespace A026515.P11382441567116770247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000120 (3 * n + 2)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026515.P11382441567116770247

namespace A026515

/-- `runs[A000120(3*n+2)%2]` -/
def P11382441567116770247.Spec : Prop :=
  ∀ n, (P11382441567116770247.a n : ℤ) = A026515 (n + 1)

end A026515

/-! ## A026515.P13927333806050749795

`runs[A048967(3*n+2)%3]`
-/

namespace A026515.P13927333806050749795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048967 (3 * n + 2)) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026515.P13927333806050749795

namespace A026515

/-- `runs[A048967(3*n+2)%3]` -/
def P13927333806050749795.Spec : Prop :=
  ∀ n, (P13927333806050749795.a n : ℤ) = A026515 (n + 1)

end A026515

/-! ## A026515.P1123114059702716380

`runs[A085058(A000120(3*n+2)²)]`
-/

namespace A026515.P1123114059702716380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085058 (A000120 (3 * n + 2) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026515.P1123114059702716380

namespace A026515

/-- `runs[A085058(A000120(3*n+2)²)]` -/
def P1123114059702716380.Spec : Prop :=
  ∀ n, (P1123114059702716380.a n : ℤ) = A026515 (n + 1)

end A026515

/-! ## A026515.P17123286571065632344

`runs[A091297(A000120(3*n+2)²)]`
-/

namespace A026515.P17123286571065632344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091297 (A000120 (3 * n + 2) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026515.P17123286571065632344

namespace A026515

/-- `runs[A091297(A000120(3*n+2)²)]` -/
def P17123286571065632344.Spec : Prop :=
  ∀ n, (P17123286571065632344.a n : ℤ) = A026515 (n + 1)

end A026515

/-! ## A026515.P5140945478523599358

`runs[A096268(A000120(3*n+2)²)]`
-/

namespace A026515.P5140945478523599358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096268 (A000120 (3 * n + 2) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026515.P5140945478523599358

namespace A026515

/-- `runs[A096268(A000120(3*n+2)²)]` -/
def P5140945478523599358.Spec : Prop :=
  ∀ n, (P5140945478523599358.a n : ℤ) = A026515 (n + 1)

end A026515

/-!
# A026516: a(n) = least positive integer > a(n-1) and not (a(i)+a(j))^2 + a(k)^2 for 1<=i<=j<=k<=n.

The programs for A026516, there is no canonical definition to state claims against.
-/

/-! ## A026516.P11694727805558292615

`∑[A050873(A006530(A084338(n+1)))]`
-/

namespace A026516.P11694727805558292615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050873 (A006530 (A084338 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026516.P11694727805558292615

/-! ## A026516.P9434150210481447066

`lt[A339704(n+1), A293616(2*(n+2))²]`
-/

namespace A026516.P9434150210481447066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339704 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293616 (2 * (n + 2)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026516.P9434150210481447066

/-! ## A026516.P13620764641173096994

`lt[A007427(n+1), A284099(A141214(n))]`
-/

namespace A026516.P13620764641173096994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007427 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284099 (A141214 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026516.P13620764641173096994

/-! ## A026516.P16078804517535522891

`lt[A008836(n+1), A284099(A141214(n))]`
-/

namespace A026516.P16078804517535522891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284099 (A141214 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026516.P16078804517535522891

/-! ## A026516.P12061028340812372451

`lt[A339717(n+1), A284099(A141214(n))]`
-/

namespace A026516.P12061028340812372451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339717 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284099 (A141214 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A026516.P12061028340812372451

/-!
# A026517: a(n) = t(5n), where t = A001285 (Thue-Morse sequence).

The programs for A026517, the canonical program `A026517.P14532650133324434253` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026517 has offset 0).

The definition of A026517 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A026517.P14532650133324434253

`1+A000120(5*n)%2`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A026517

/-- `1+A000120(5*n)%2` -/
def P14532650133324434253.Spec : Prop :=
  ∀ n, P14532650133324434253.a n = A026517 n

theorem P14532650133324434253.correct : P14532650133324434253.Spec := by
  intro n
  simp only [A026517]

end A026517

/-! ## A026517.P14581879115746617932

`A046820(n)%2+1`
-/

namespace A026517.P14581879115746617932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046820 n) 2 + 1

end

end A026517.P14581879115746617932

namespace A026517

/-- `A046820(n)%2+1` -/
def P14581879115746617932.Spec : Prop :=
  ∀ n, P14581879115746617932.a n = A026517 n

/-- Found by the tactic `unfold_references`. -/
theorem P14581879115746617932.correct : P14581879115746617932.Spec := by
  intro n
  simp only [A026517, Nat.add_sub_cancel, A026517.P14581879115746617932.a, A026517.P14532650133324434253.a, A000120, A000120.P2816527436160941581.a, A046820, A046820.P8521944609786113338.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A026517

/-! ## A026517.P4692388511982566134

`A001316(5*n)%3`
-/

namespace A026517.P4692388511982566134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001316 (5 * n)) 3

end

end A026517.P4692388511982566134

namespace A026517

/-- `A001316(5*n)%3` -/
def P4692388511982566134.Spec : Prop :=
  ∀ n, P4692388511982566134.a n = A026517 n

end A026517

/-! ## A026517.P9890425425912958248

`A000034(A046820(n))`
-/

namespace A026517.P9890425425912958248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A046820 n).toNat

end

end A026517.P9890425425912958248

namespace A026517

/-- `A000034(A046820(n))` -/
def P9890425425912958248.Spec : Prop :=
  ∀ n, P9890425425912958248.a n = A026517 n

end A026517

/-! ## A026517.P17000353388502839948

`A316828(A008592(n))+1`
-/

namespace A026517.P17000353388502839948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316828 (A008592 n).toNat + 1

end

end A026517.P17000353388502839948

namespace A026517

/-- `A316828(A008592(n))+1` -/
def P17000353388502839948.Spec : Prop :=
  ∀ n, P17000353388502839948.a n = A026517 n

end A026517

/-! ## A026517.P11368394124050945475

`3-A026535(2*n)`
-/

namespace A026517.P11368394124050945475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A026535 (2 * n)

end

end A026517.P11368394124050945475

namespace A026517

/-- `3-A026535(2*n)` -/
def P11368394124050945475.Spec : Prop :=
  ∀ n, P11368394124050945475.a n = A026517 n

end A026517

/-! ## A026517.P8611375143647110842

`gcd(2, A046821(2*n))`
-/

namespace A026517.P8611375143647110842
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A046821 (2 * n))

end

end A026517.P8611375143647110842

namespace A026517

/-- `gcd(2, A046821(2*n))` -/
def P8611375143647110842.Spec : Prop :=
  ∀ n, (P8611375143647110842.a n : ℤ) = A026517 n

end A026517

/-! ## A026517.P10752966760297280634

`A014695((A046821(2*n)+1)²)`
-/

namespace A026517.P10752966760297280634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014695 ((A046821 (2 * n) + 1) ^ 2).toNat

end

end A026517.P10752966760297280634

namespace A026517

/-- `A014695((A046821(2*n)+1)²)` -/
def P10752966760297280634.Spec : Prop :=
  ∀ n, P10752966760297280634.a n = A026517 n

end A026517

/-! ## A026517.P17873905071861674131

`2/A014695(A046821(2*n)²)`
-/

namespace A026517.P17873905071861674131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A014695 (A046821 (2 * n) ^ 2).toNat : ℚ)

end

end A026517.P17873905071861674131

namespace A026517

/-- `2/A014695(A046821(2*n)²)` -/
def P17873905071861674131.Spec : Prop :=
  ∀ n, P17873905071861674131.a n = (A026517 n : ℚ)

end A026517

/-! ## A026517.P18410334516970904159

`A010060(5*n)+1`
-/

namespace A026517.P18410334516970904159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (5 * n) + 1

end

end A026517.P18410334516970904159

namespace A026517

/-- `A010060(5*n)+1` -/
def P18410334516970904159.Spec : Prop :=
  ∀ n, P18410334516970904159.a n = A026517 n

end A026517

/-! ## A026517.P351768206391156691

`ceil(atan(A268726(2*n+3*n)+1))`
-/

namespace A026517.P351768206391156691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (A268726 (2 * n + 3 * n) + 1 : ℝ)⌉

end

end A026517.P351768206391156691

namespace A026517

/-- `ceil(atan(A268726(2*n+3*n)+1))` -/
def P351768206391156691.Spec : Prop :=
  ∀ n, P351768206391156691.a n = A026517 n

end A026517

/-! ## A026517.P8274995235112899381

`A163542(A215145(n))`
-/

namespace A026517.P8274995235112899381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163542 (A215145 n).toNat

end

end A026517.P8274995235112899381

namespace A026517

/-- `A163542(A215145(n))` -/
def P8274995235112899381.Spec : Prop :=
  ∀ n, P8274995235112899381.a n = A026517 n

end A026517

/-! ## A026517.P3539859795065755112

`2-A010060(xor(1, A008587(n)))`
-/

namespace A026517.P3539859795065755112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A010060 (Int.xor 1 (A008587 n)).toNat

end

end A026517.P3539859795065755112

namespace A026517

/-- `2-A010060(xor(1, A008587(n)))` -/
def P3539859795065755112.Spec : Prop :=
  ∀ n, P3539859795065755112.a n = A026517 n

end A026517

/-! ## A026517.P8592336103589899720

`A001285(5*n)`
-/

namespace A026517.P8592336103589899720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (5 * n)

end

end A026517.P8592336103589899720

namespace A026517

/-- `A001285(5*n)` -/
def P8592336103589899720.Spec : Prop :=
  ∀ n, P8592336103589899720.a n = A026517 n

end A026517

/-! ## A026517.P5949060060079894602

`2-A010059(5*n)`
-/

namespace A026517.P5949060060079894602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A010059 (5 * n)

end

end A026517.P5949060060079894602

namespace A026517

/-- `2-A010059(5*n)` -/
def P5949060060079894602.Spec : Prop :=
  ∀ n, P5949060060079894602.a n = A026517 n

end A026517

/-! ## A026517.P10372436122555836935

`A026535(A017077(n))`
-/

namespace A026517.P10372436122555836935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026535 (A017077 n).toNat

end

end A026517.P10372436122555836935

namespace A026517

/-- `A026535(A017077(n))` -/
def P10372436122555836935.Spec : Prop :=
  ∀ n, P10372436122555836935.a n = A026517 n

end A026517

/-! ## A026517.P12835058257770329459

`A036578(10*n)`
-/

namespace A026517.P12835058257770329459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036578 (10 * n)

end

end A026517.P12835058257770329459

namespace A026517

/-- `A036578(10*n)` -/
def P12835058257770329459.Spec : Prop :=
  ∀ n, P12835058257770329459.a n = A026517 n

end A026517

/-! ## A026517.P14869735368592845097

`A036583(10*n)`
-/

namespace A026517.P14869735368592845097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036583 (10 * n)

end

end A026517.P14869735368592845097

namespace A026517

/-- `A036583(10*n)` -/
def P14869735368592845097.Spec : Prop :=
  ∀ n, P14869735368592845097.a n = A026517 n

end A026517

/-! ## A026517.P4174941841242474333

`A245188(10*n)`
-/

namespace A026517.P4174941841242474333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245188 (10 * n)

end

end A026517.P4174941841242474333

namespace A026517

/-- `A245188(10*n)` -/
def P4174941841242474333.Spec : Prop :=
  ∀ n, P4174941841242474333.a n = A026517 n

end A026517

/-! ## A026517.P5331725237938509665

`A161175(A215145(n))`
-/

namespace A026517.P5331725237938509665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161175 (A215145 n).toNat

end

end A026517.P5331725237938509665

namespace A026517

/-- `A161175(A215145(n))` -/
def P5331725237938509665.Spec : Prop :=
  ∀ n, P5331725237938509665.a n = A026517 n

end A026517

/-!
# A026518: a(n) = length of n-th run of identical symbols in A026517.

The programs for A026518, the canonical program `A026518.P15189385487292695923` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026518 has offset 1).

The definition of A026518 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A026518.P15189385487292695923

`runs[A026517(n)]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A026518

/-- `runs[A026517(n)]` -/
def P15189385487292695923.Spec : Prop :=
  ∀ n, (P15189385487292695923.a n : ℤ) = A026518 (n + 1)

theorem P15189385487292695923.correct : P15189385487292695923.Spec := by
  intro n
  simp only [A026518, Nat.add_sub_cancel]

end A026518

/-! ## A026518.P10081164657227596782

`runs[A026535(2*n)]`
-/

namespace A026518.P10081164657227596782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026535 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026518.P10081164657227596782

namespace A026518

/-- `runs[A026535(2*n)]` -/
def P10081164657227596782.Spec : Prop :=
  ∀ n, (P10081164657227596782.a n : ℤ) = A026518 (n + 1)

end A026518

/-! ## A026518.P17550820443507602713

`runs[A010060(5*n)]`
-/

namespace A026518.P17550820443507602713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (5 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026518.P17550820443507602713

namespace A026518

/-- `runs[A010060(5*n)]` -/
def P17550820443507602713.Spec : Prop :=
  ∀ n, (P17550820443507602713.a n : ℤ) = A026518 (n + 1)

end A026518

/-! ## A026518.P13084737584917737954

`runs[A001285(5*n)]`
-/

namespace A026518.P13084737584917737954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (5 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026518.P13084737584917737954

namespace A026518

/-- `runs[A001285(5*n)]` -/
def P13084737584917737954.Spec : Prop :=
  ∀ n, (P13084737584917737954.a n : ℤ) = A026518 (n + 1)

end A026518

/-! ## A026518.P8589166579015544951

`runs[A065620(20*n+1)%2]`
-/

namespace A026518.P8589166579015544951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065620 (20 * n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026518.P8589166579015544951

namespace A026518

/-- `runs[A065620(20*n+1)%2]` -/
def P8589166579015544951.Spec : Prop :=
  ∀ n, (P8589166579015544951.a n : ℤ) = A026518 (n + 1)

end A026518

/-! ## A026518.P18186967796054144287

`runs[A005679(A008592(n)+1)]`
-/

namespace A026518.P18186967796054144287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005679 (A008592 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026518.P18186967796054144287

namespace A026518

/-- `runs[A005679(A008592(n)+1)]` -/
def P18186967796054144287.Spec : Prop :=
  ∀ n, (P18186967796054144287.a n : ℤ) = A026518 (n + 1)

end A026518

/-! ## A026518.P5040815629887993476

`runs[(A286728(A008592(n)+1)+1)%3]`
-/

namespace A026518.P5040815629887993476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A286728 (A008592 n + 1).toNat + 1) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A026518.P5040815629887993476

namespace A026518

/-- `runs[(A286728(A008592(n)+1)+1)%3]` -/
def P5040815629887993476.Spec : Prop :=
  ∀ n, (P5040815629887993476.a n : ℤ) = A026518 (n + 1)

end A026518

/-!
# A026519: Irregular triangular array T read by rows: T(n, k) = T(n-1, k-2) + T(n-1, k) if (n mod 2) = 0, otherwise T(n-1, k-2) + T(n-1, k-1) + T(n-1, k), with T(n, 0) = T(n, 2*n) = 1, T(n, 1) = T(n, 2*n-1) = floor((n+1)/2).

The programs for A026519, there is no canonical definition to state claims against.
-/

/-! ## A026519.P960663433293347076

`A342010(A247644(n+1)%A171674(2*n+3))`
-/

namespace A026519.P960663433293347076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342010 (Int.tmod (A247644 (n + 1)) (A171674 (2 * n + 3))).toNat

end

end A026519.P960663433293347076

/-! ## A026519.P12823399490209460112

`A001462(A226048(n)%A117416(n))`
-/

namespace A026519.P12823399490209460112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (Int.tmod (A226048 n) (A117416 n)).toNat

end

end A026519.P12823399490209460112

/-!
# A026520: a(n) = T(n,n), T given by A026519. Also a(n) = number of integer strings s(0), ..., s(n), counted by T, such that s(n) = 0.

The programs for A026520, there is no canonical definition to state claims against.
-/

/-! ## A026520.P16335834929204953210

`A026537(n)+A026537(A124625(n))`
-/

namespace A026520.P16335834929204953210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026537 n + A026537 (A124625 n).toNat

end

end A026520.P16335834929204953210

/-! ## A026520.P5724411388706331229

`A026553(n+1)-A026537(n+1)`
-/

namespace A026520.P5724411388706331229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026553 (n + 1) - A026537 (n + 1)

end

end A026520.P5724411388706331229

/-! ## A026520.P11123472314251394255

`2*A026531(n)-A026532(n+1)`
-/

namespace A026520.P11123472314251394255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026531 n - A026532 (n + 1)

end

end A026520.P11123472314251394255

/-! ## A026520.P6656893735389434959

`A026519(∑[2*n])`
-/

namespace A026520.P6656893735389434959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A026520.P6656893735389434959

/-!
# A026521: a(n) = T(n, n-1), T given by A026519. Also a(n) = number of integer strings s(0), ..., s(n), counted by T, such that s(n) = 1.

The programs for A026521, there is no canonical definition to state claims against.
-/

/-! ## A026521.P6182005212333542044

`A026537(n+2)/2`
-/

namespace A026521.P6182005212333542044
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026537 (n + 2) : ℚ) / 2

end

end A026521.P6182005212333542044

/-! ## A026521.P13527997152037838826

`record[A026537(n)]/A040000(n)`
-/

namespace A026521.P13527997152037838826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026537 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A040000 n : ℚ)

end

end A026521.P13527997152037838826

/-! ## A026521.P4122070762727044224

`record[A026537(n)]/A020639(A004277(n))`
-/

namespace A026521.P4122070762727044224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026537 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A020639 (A004277 n).toNat : ℚ)

end

end A026521.P4122070762727044224

/-! ## A026521.P8183016438197979018

`A026554(n+2)-A026538(n+2)`
-/

namespace A026521.P8183016438197979018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026554 (n + 2) - A026538 (n + 2)

end

end A026521.P8183016438197979018

/-! ## A026521.P15971713576452819898

`A026548(n+2)-A026532(n+2)`
-/

namespace A026521.P15971713576452819898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026548 (n + 2) - A026532 (n + 2)

end

end A026521.P15971713576452819898

/-! ## A026521.P14914708308702097196

`record[A026537(n)]/A014963(A137688(n))`
-/

namespace A026521.P14914708308702097196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026537 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A014963 (A137688 n).toNat : ℚ)

end

end A026521.P14914708308702097196

/-! ## A026521.P3543120439319527900

`A026519((1+n)²+n)`
-/

namespace A026521.P3543120439319527900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 ((1 + n) ^ 2 + n)

end

end A026521.P3543120439319527900

/-! ## A026521.P6003188160820884646

`A026536((n+2)*(n+3))/2`
-/

namespace A026521.P6003188160820884646
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026536 ((n + 2) * (n + 3)) : ℚ) / 2

end

end A026521.P6003188160820884646

/-!
# A026522: a(n) = T(n, n-2), where T is given by A026519. Also number of integer strings s(0), ..., s(n), counted by T, such that s(n) = 2.

The programs for A026522, there is no canonical definition to state claims against.
-/

/-! ## A026522.P6520354535736064985

`A026519(∑[2*(2+n)])`
-/

namespace A026522.P6520354535736064985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A026522.P6520354535736064985

/-! ## A026522.P8870755828886352183

`record[A026519(A014616(1+n))]`
-/

namespace A026522.P8870755828886352183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 (A014616 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026522.P8870755828886352183

/-! ## A026522.P16112113893476961583

`record[A026519(A193422(1+n))]`
-/

namespace A026522.P16112113893476961583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 (A193422 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026522.P16112113893476961583

/-! ## A026522.P811401601260745938

`record[A026519(2*n)/A091597(n)]`
-/

namespace A026522.P811401601260745938
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026519 (2 * n) : ℚ) / (A091597 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026522.P811401601260745938

/-! ## A026522.P9455734805831682805

`record[gcd(A026519(n+4), A026519(n))]`
-/

namespace A026522.P9455734805831682805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026519 (n + 4)) (A026519 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026522.P9455734805831682805

/-!
# A026523: a(n) = T(n, n-3), T given by A026519. Also a(n) = number of integer strings s(0), ..., s(n), counted by T, such that s(n) = 3.

The programs for A026523, there is no canonical definition to state claims against.
-/

/-! ## A026523.P14688905130629383891

`A026539(n+4)-A026521(n+3)`
-/

namespace A026523.P14688905130629383891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026539 (n + 4) - A026521 (n + 3)

end

end A026523.P14688905130629383891

/-! ## A026523.P1382202195280987242

`A026539(A028242(2*(n+2))+1)%A026521(n+3)`
-/

namespace A026523.P1382202195280987242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A026539 (A028242 (2 * (n + 2)) + 1).toNat) (A026521 (n + 3))

end

end A026523.P1382202195280987242

/-! ## A026523.P3104778654577324188

`A026556(n+4)-A026540(n+4)`
-/

namespace A026523.P3104778654577324188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026556 (n + 4) - A026540 (n + 4)

end

end A026523.P3104778654577324188

/-! ## A026523.P15309587549307632565

`A026519((3+n)²+n)`
-/

namespace A026523.P15309587549307632565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 ((3 + n) ^ 2 + n)

end

end A026523.P15309587549307632565

/-! ## A026523.P2956814533614292544

`record[A026519(2*n+1)/A091597(n+1)]`
-/

namespace A026523.P2956814533614292544
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026519 (2 * n + 1) : ℚ) / (A091597 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026523.P2956814533614292544

/-!
# A026524: a(n) = T(n, n-4), T given by A026519. Also a(n) = number of integer strings s(0), ..., s(n), counted by T, such that s(n) = 4.

The programs for A026524, there is no canonical definition to state claims against.
-/

/-! ## A026524.P824339104988571484

`A026540(n+5)-A026522(n+4)`
-/

namespace A026524.P824339104988571484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026540 (n + 5) - A026522 (n + 4)

end

end A026524.P824339104988571484

/-! ## A026524.P7370538074299906103

`A026557(n+5)-A026541(n+5)`
-/

namespace A026524.P7370538074299906103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026557 (n + 5) - A026541 (n + 5)

end

end A026524.P7370538074299906103

/-! ## A026524.P8638680435709931337

`A026519((n+4)²+n)`
-/

namespace A026524.P8638680435709931337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 ((n + 4) ^ 2 + n)

end

end A026524.P8638680435709931337

/-! ## A026524.P14388583376265762101

`record[A026519(2*n)/A091597(n+1)]`
-/

namespace A026524.P14388583376265762101
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026519 (2 * n) : ℚ) / (A091597 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026524.P14388583376265762101

/-! ## A026524.P34801787119931172

`record[A026519(2*(n+1))-A269214(n+3)]`
-/

namespace A026524.P34801787119931172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 (2 * (n + 1)) - A269214 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026524.P34801787119931172

/-!
# A026525: a(n) = T(2*n, n), where T is given by A026519.

The programs for A026525, there is no canonical definition to state claims against.
-/

/-! ## A026525.P4208018207956138581

`A026530(2*n)`
-/

namespace A026525.P4208018207956138581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026530 (2 * n)

end

end A026525.P4208018207956138581

/-! ## A026525.P16501719949475748907

`A026547(2*n)`
-/

namespace A026525.P16501719949475748907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026547 (2 * n)

end

end A026525.P16501719949475748907

/-! ## A026525.P3947623096166279884

`A026536((2*n)²+n)`
-/

namespace A026525.P3947623096166279884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 ((2 * n) ^ 2 + n)

end

end A026525.P3947623096166279884

/-! ## A026525.P15747540263223934287

`A026519(A007742(n))`
-/

namespace A026525.P15747540263223934287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 (A007742 n).toNat

end

end A026525.P15747540263223934287

/-!
# A026526: a(n) = T(2n,n-1), T given by A026519.

The programs for A026526, there is no canonical definition to state claims against.
-/

/-! ## A026526.P12049051186037307759

`A026536(Δ[A051662(n)])`
-/

namespace A026526.P12049051186037307759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051662 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 (f1 (n + 1) - f1 n).toNat

end

end A026526.P12049051186037307759

/-! ## A026526.P6286457612010048837

`record[A026536(A308217(n))]`
-/

namespace A026526.P6286457612010048837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 (A308217 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026526.P6286457612010048837

/-! ## A026526.P1841209855208760908

`A026519(A033951(n+1))`
-/

namespace A026526.P1841209855208760908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 (A033951 (n + 1)).toNat

end

end A026526.P1841209855208760908

/-!
# A026527: a(n) = T(2*n, n-2), where T is given by A026519.

The programs for A026527, there is no canonical definition to state claims against.
-/

/-! ## A026527.P8664354922328898118

`A026536(A185669(n+2))`
-/

namespace A026527.P8664354922328898118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 (A185669 (n + 2)).toNat

end

end A026527.P8664354922328898118

/-! ## A026527.P17025159602576087151

`A026519(A184635(n+2)+n)`
-/

namespace A026527.P17025159602576087151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 (A184635 (n + 2) + (n : ℤ)).toNat

end

end A026527.P17025159602576087151

/-!
# A026528: a(n) = T(2*n-1, n-1), T given by A026519.

The programs for A026528, there is no canonical definition to state claims against.
-/

/-! ## A026528.P5781314570050690250

`A026530(Δ[n²])`
-/

namespace A026528.P5781314570050690250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026530 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A026528.P5781314570050690250

/-! ## A026528.P2641953013873432874

`A026563(Δ[n²])`
-/

namespace A026528.P2641953013873432874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026563 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A026528.P2641953013873432874

/-! ## A026528.P13025367844558364769

`record[A026563(lcm(2, n)/2)]`
-/

namespace A026528.P13025367844558364769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026563 (SequenceMachineLib.roundAway ((Nat.lcm 2 n : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026528.P13025367844558364769

/-! ## A026528.P4619893172661563583

`record[A026563(n*n%2)]`
-/

namespace A026528.P4619893172661563583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026563 (n * (n % 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026528.P4619893172661563583

/-! ## A026528.P8914431879062906351

`record[A026563((-1)^n+n)]`
-/

namespace A026528.P8914431879062906351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026563 ((-1) ^ n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026528.P8914431879062906351

/-! ## A026528.P4480566423948030219

`record[A026530(gcd(n, A000096(n)))]`
-/

namespace A026528.P4480566423948030219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026530 (Int.gcd (n : ℤ) (A000096 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026528.P4480566423948030219

/-! ## A026528.P310711407263137720

`record[gcd(A026530(n), A026563(n))]`
-/

namespace A026528.P310711407263137720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026530 n) (A026563 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026528.P310711407263137720

/-! ## A026528.P9189102616560815600

`A026519(A001107(n+1))`
-/

namespace A026528.P9189102616560815600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 (A001107 (n + 1)).toNat

end

end A026528.P9189102616560815600

/-!
# A026529: a(n) = T(2*n-1, n-2), where T is given by A026519.

The programs for A026529, there is no canonical definition to state claims against.
-/

/-! ## A026529.P13216248961511583951

`A026559(n+2)-A026526(n+2)`
-/

namespace A026529.P13216248961511583951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026559 (n + 2) - A026526 (n + 2)

end

end A026529.P13216248961511583951

/-! ## A026529.P12415942412141306358

`A026559(round(sqrt((n+2)²+1)))%A026526(n+2)`
-/

namespace A026529.P12415942412141306358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A026559 (SequenceMachineLib.roundAway (Real.sqrt ((n + 2) ^ 2 + 1 : ℝ))).toNat) (A026526 (n + 2))

end

end A026529.P12415942412141306358

/-! ## A026529.P7044653647571144078

`A026519(∑[8*n+9])`
-/

namespace A026529.P7044653647571144078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n + 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A026529.P7044653647571144078

/-! ## A026529.P14634056389659981847

`A026552(∑[8*n+9])`
-/

namespace A026529.P14634056389659981847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n + 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A026529.P14634056389659981847

/-! ## A026529.P11089798708063603247

`record[A026552(A308217(n)+n)]`
-/

namespace A026529.P11089798708063603247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 (A308217 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026529.P11089798708063603247

/-!
# A026530: a(n) = T(n, floor(n/2)), T given by A026519.

The programs for A026530, there is no canonical definition to state claims against.
-/

/-! ## A026530.P10946178647466019534

`A026519(A035608(n))`
-/

namespace A026530.P10946178647466019534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026519 (A035608 n).toNat

end

end A026530.P10946178647466019534

/-! ## A026530.P9717609283171580187

`A031281(A003449(n+4))`
-/

namespace A026530.P9717609283171580187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031281 (A003449 (n + 4)).toNat

end

end A026530.P9717609283171580187

/-!
# A026531: a(n) = T(n,0) + T(n,1) + ... + T(n,n), T given by A026519.

The programs for A026531, there is no canonical definition to state claims against.
-/

/-! ## A026531.P16457239682661639565

`A026564(n+1)-Δ[A026550(n)]`
-/

namespace A026531.P16457239682661639565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026550 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026564 (n + 1) - (f1 (n + 1) - f1 n)

end

end A026531.P16457239682661639565

/-! ## A026531.P12300137892744443733

`A026564(n+1)-A026548(n+1)`
-/

namespace A026531.P12300137892744443733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026564 (n + 1) - A026548 (n + 1)

end

end A026531.P12300137892744443733

/-! ## A026531.P1784020141442010662

`(A026532(n+1)+A026520(n))/2`
-/

namespace A026531.P1784020141442010662
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026532 (n + 1) + A026520 n : ℚ) / 2

end

end A026531.P1784020141442010662

/-! ## A026531.P60456830250568057

`A026533(n)+A026550(n)-A026566(n)`
-/

namespace A026531.P60456830250568057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026533 n + (A026550 n - A026566 n)

end

end A026531.P60456830250568057

/-! ## A026531.P13291748181382759752

`A026533(n)+∑[A026548(n)]-A026566(n)`
-/

namespace A026531.P13291748181382759752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026548 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026533 n + (∑ j ∈ Finset.range (n + 1), f1 j - A026566 n)

end

end A026531.P13291748181382759752

/-! ## A026531.P12703384882819293028

`A026564(n)-Δ[A026550(n)-A026564(n)]`
-/

namespace A026531.P12703384882819293028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026550 n - A026564 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026564 n - (f1 (n + 1) - f1 n)

end

end A026531.P12703384882819293028

/-! ## A026531.P11653727083327387205

`Δ[A026566(n)-A026550(n)]`
-/

namespace A026531.P11653727083327387205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026566 n - A026550 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026531.P11653727083327387205

/-! ## A026531.P3489615298731879633

`Δ[∑[A026564(n)]-A026550(n)]`
-/

namespace A026531.P3489615298731879633
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026564 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A026550 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026531.P3489615298731879633

/-!
# A026532: Ratios of successive terms are 3, 2, 3, 2, 3, 2, 3, 2, ...

The programs for A026532, the canonical program `A026532.P11644222334377413788` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026532 has offset 1).

The definition of A026532 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A026532.P5649316118683484671

`ogf((1+3x)/(1-6x^2))`
-/

namespace A026532.P5649316118683484671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, 0, -6] n

end

end A026532.P5649316118683484671

namespace A026532

/-- `ogf((1+3x)/(1-6x^2))` -/
def P5649316118683484671.Spec : Prop :=
  ∀ n, P5649316118683484671.a n = A026532 (n + 1)

end A026532

/-! ## A026532.P11644222334377413788

`1/2*(5+(-1)^(n+1))*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A026532

/-- `1/2*(5+(-1)^(n+1))*a(n-1)` -/
def P11644222334377413788.Spec : Prop :=
  ∀ n, P11644222334377413788.a n = (A026532 (n + 1) : ℚ)

end A026532

/-! ## A026532.P2509457357592207402

`1/4*(3-(-1)^(n+1))*6^floor((n+1)/2)`
-/

namespace A026532.P2509457357592207402
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 4 * (3 - (-1) ^ (n + 1) : ℚ) * (6 : ℚ) ^ (⌊(n + 1 : ℚ) / 2⌋ : ℤ)

end

end A026532.P2509457357592207402

namespace A026532

/-- `1/4*(3-(-1)^(n+1))*6^floor((n+1)/2)` -/
def P2509457357592207402.Spec : Prop :=
  ∀ n, P2509457357592207402.a n = (A026532 (n + 1) : ℚ)

end A026532

/-! ## A026532.P8626279999226958882

`record[6*T(n-1,k-1)]` with `a(0)=1, a(1)=3`
-/

namespace A026532.P8626279999226958882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  6 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026532.P8626279999226958882

namespace A026532

/-- `record[6*T(n-1,k-1)]` -/
def P8626279999226958882.Spec : Prop :=
  ∀ n, (P8626279999226958882.a n : ℤ) = A026532 (n + 1)

end A026532

/-! ## A026532.P4876680411721818448

`record[6*T(n-1,k)]` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A026532.P4876680411721818448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3] fun n f1 =>
  6 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026532.P4876680411721818448

namespace A026532

/-- `record[6*T(n-1,k)]` -/
def P4876680411721818448.Spec : Prop :=
  ∀ n, (P4876680411721818448.a n : ℤ) = A026532 (n + 1)

end A026532

/-! ## A026532.P13133597979333824058

`∏[2+n%2]/2`
-/

namespace A026532.P13133597979333824058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n % 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2

end

end A026532.P13133597979333824058

namespace A026532

/-- `∏[2+n%2]/2` -/
def P13133597979333824058.Spec : Prop :=
  ∀ n, P13133597979333824058.a n = (A026532 (n + 1) : ℚ)

end A026532

/-! ## A026532.P6209513566182610831

`∏[4-gcd(2, n)]/2`
-/

namespace A026532.P6209513566182610831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - (Nat.gcd 2 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A026532.P6209513566182610831

namespace A026532

/-- `∏[4-gcd(2, n)]/2` -/
def P6209513566182610831.Spec : Prop :=
  ∀ n, P6209513566182610831.a n = (A026532 (n + 1) : ℚ)

end A026532

/-! ## A026532.P17879194279591577097

`∏[and(1, n)+2]/2`
-/

namespace A026532.P17879194279591577097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2

end

end A026532.P17879194279591577097

namespace A026532

/-- `∏[and(1, n)+2]/2` -/
def P17879194279591577097.Spec : Prop :=
  ∀ n, P17879194279591577097.a n = (A026532 (n + 1) : ℚ)

end A026532

/-! ## A026532.P10679561525634126256

`∏[5-a(n-1)]` with `a(0)=1, a(1)=3`
-/

namespace A026532.P10679561525634126256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  5 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026532.P10679561525634126256

namespace A026532

/-- `∏[5-a(n-1)]` -/
def P10679561525634126256.Spec : Prop :=
  ∀ n, P10679561525634126256.a n = A026532 (n + 1)

end A026532

/-! ## A026532.P11315872939073225554

`2*3*a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A026532.P11315872939073225554
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * (3 * a (n - 2))

end

end A026532.P11315872939073225554

namespace A026532

/-- `2*3*a(n-2)` -/
def P11315872939073225554.Spec : Prop :=
  ∀ n, (P11315872939073225554.a n : ℤ) = A026532 (n + 1)

end A026532

/-! ## A026532.P12931913134748498367

`∏[3-and(1, n-1)]/2`
-/

namespace A026532.P12931913134748498367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - Int.land 1 ((n : ℤ) - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A026532.P12931913134748498367

namespace A026532

/-- `∏[3-and(1, n-1)]/2` -/
def P12931913134748498367.Spec : Prop :=
  ∀ n, P12931913134748498367.a n = (A026532 (n + 1) : ℚ)

end A026532

/-! ## A026532.P7027591111458466230

`∏[n+3-or(1, n)]/2`
-/

namespace A026532.P7027591111458466230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - (Nat.lor 1 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A026532.P7027591111458466230

namespace A026532

/-- `∏[n+3-or(1, n)]/2` -/
def P7027591111458466230.Spec : Prop :=
  ∀ n, P7027591111458466230.a n = (A026532 (n + 1) : ℚ)

end A026532

/-! ## A026532.P10191155917281565431

`∏[runs[round((2*n+1)/5)]]`
-/

namespace A026532.P10191155917281565431
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 * n + 1 : ℚ) / 5)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026532.P10191155917281565431

namespace A026532

/-- `∏[runs[round((2*n+1)/5)]]` -/
def P10191155917281565431.Spec : Prop :=
  ∀ n, (P10191155917281565431.a n : ℤ) = A026532 (n + 1)

end A026532

/-! ## A026532.P10452429758654190685

`a(n-2)/(1-5/6)` with `a(0)=1, a(1)=3`
-/

namespace A026532.P10452429758654190685
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) / (1 - (5 : ℚ) / 6)

end

end A026532.P10452429758654190685

namespace A026532

/-- `a(n-2)/(1-5/6)` -/
def P10452429758654190685.Spec : Prop :=
  ∀ n, P10452429758654190685.a n = (A026532 (n + 1) : ℚ)

end A026532

/-! ## A026532.P14672851275135734257

`∏[gcd(n+1, n+3)+1]/2`
-/

namespace A026532.P14672851275135734257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (n + 3) + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2

end

end A026532.P14672851275135734257

namespace A026532

/-- `∏[gcd(n+1, n+3)+1]/2` -/
def P14672851275135734257.Spec : Prop :=
  ∀ n, P14672851275135734257.a n = (A026532 (n + 1) : ℚ)

end A026532

/-! ## A026532.P17282418621341956249

`∏[or(1, n-1)-(n-3)]/2`
-/

namespace A026532.P17282418621341956249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((n : ℤ) - 1) - ((n : ℤ) - 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A026532.P17282418621341956249

namespace A026532

/-- `∏[or(1, n-1)-(n-3)]/2` -/
def P17282418621341956249.Spec : Prop :=
  ∀ n, P17282418621341956249.a n = (A026532 (n + 1) : ℚ)

end A026532

/-! ## A026532.P11622806323796326199

`a(n-2)+lcm(5, a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A026532.P11622806323796326199
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + Nat.lcm 5 (a (n - 2))

end

end A026532.P11622806323796326199

namespace A026532

/-- `a(n-2)+lcm(5, a(n-2))` -/
def P11622806323796326199.Spec : Prop :=
  ∀ n, (P11622806323796326199.a n : ℤ) = A026532 (n + 1)

end A026532

/-! ## A026532.P14979477803483687022

`∏[dr(A040352(n))]`
-/

namespace A026532.P14979477803483687022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A040352 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026532.P14979477803483687022

namespace A026532

/-- `∏[dr(A040352(n))]` -/
def P14979477803483687022.Spec : Prop :=
  ∀ n, (P14979477803483687022.a n : ℤ) = A026532 (n + 1)

end A026532

/-! ## A026532.P2597538859532791692

`record[∏[A167373(n)]]`
-/

namespace A026532.P2597538859532791692
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167373 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026532.P2597538859532791692

namespace A026532

/-- `record[∏[A167373(n)]]` -/
def P2597538859532791692.Spec : Prop :=
  ∀ n, P2597538859532791692.a n = A026532 (n + 1)

end A026532

/-! ## A026532.P16878413828603966319

`∏[A186181(2*n)]`
-/

namespace A026532.P16878413828603966319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186181 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026532.P16878413828603966319

namespace A026532

/-- `∏[A186181(2*n)]` -/
def P16878413828603966319.Spec : Prop :=
  ∀ n, P16878413828603966319.a n = A026532 (n + 1)

end A026532

/-!
# A026533: a(n) = Sum_{i=0..n} Sum_{j=0..i} T(i,j), T given by A026519.

The programs for A026533, there is no canonical definition to state claims against.
-/

/-! ## A026533.P11432239735747858484

`∑[A026531(n)]`
-/

namespace A026533.P11432239735747858484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026531 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026533.P11432239735747858484

/-! ## A026533.P17170270177038102294

`A026531(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A026533.P17170270177038102294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A026531 n + a (A023443 n).toNat

end

end A026533.P17170270177038102294

/-! ## A026533.P13676715238861058688

`A026531(n)+a(A028310(n)-1)` with `a(0)=1`
-/

namespace A026533.P13676715238861058688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A026531 n + a (A028310 n - 1).toNat

end

end A026533.P13676715238861058688

/-! ## A026533.P18324893790217705349

`∑[A026564(1+n)-Δ[A026550(n)]]`
-/

namespace A026533.P18324893790217705349
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026550 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026564 (1 + n) - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026533.P18324893790217705349

/-! ## A026533.P12781309339373516765

`∑[(A026532(n+1)+A026520(n))/2]`
-/

namespace A026533.P12781309339373516765
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026532 (n + 1) + A026520 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026533.P12781309339373516765

/-! ## A026533.P15809664725927517143

`A026531(n)+A026566(n)-A026550(n)`
-/

namespace A026533.P15809664725927517143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026531 n + (A026566 n - A026550 n)

end

end A026533.P15809664725927517143

/-! ## A026533.P5143895261855202444

`A026566(n+1)-A026550(n+1)`
-/

namespace A026533.P5143895261855202444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026566 (n + 1) - A026550 (n + 1)

end

end A026533.P5143895261855202444

/-!
# A026534: a(n) = Sum_{i=0..2*n} Sum_{j=0..n-1} A026519(j, i).

The programs for A026534, the canonical program `A026534.P5983129732525761038` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026534 has offset 1).

The definition of A026534 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A026534.P9356262183371623411

`ogf((1+3x)/(1-x-6x^2+6x^3))`
-/

namespace A026534.P9356262183371623411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -1, -6, 6] n

end

end A026534.P9356262183371623411

namespace A026534

/-- `ogf((1+3x)/(1-x-6x^2+6x^3))` -/
def P9356262183371623411.Spec : Prop :=
  ∀ n, P9356262183371623411.a n = A026534 (n + 1)

end A026534

/-! ## A026534.P5983129732525761038

`1/60*(6^((n+2)/2)*((4*sqrt(6)-9)*(-1)^(n+1)+4*sqrt(6)+9)-48)`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A026534

/-- `1/60*(6^((n+2)/2)*((4*sqrt(6)-9)*(-1)^(n+1)+4*sqrt(6)+9)-48)` -/
def P5983129732525761038.Spec : Prop :=
  ∀ n, P5983129732525761038.a n = (A026534 (n + 1) : ℝ)

end A026534

/-! ## A026534.P759813645472047949

`∑[record[6*T(n-1,k)]]` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A026534.P759813645472047949
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3] fun n f2 =>
  6 * SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026534.P759813645472047949

namespace A026534

/-- `∑[record[6*T(n-1,k)]]` -/
def P759813645472047949.Spec : Prop :=
  ∀ n, (P759813645472047949.a n : ℤ) = A026534 (n + 1)

end A026534

/-! ## A026534.P14166071093898868665

`∑[ogf((1+3x)/(1-6x^2))]`
-/

namespace A026534.P14166071093898868665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, 0, -6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026534.P14166071093898868665

namespace A026534

/-- `∑[ogf((1+3x)/(1-6x^2))]` -/
def P14166071093898868665.Spec : Prop :=
  ∀ n, P14166071093898868665.a n = A026534 (n + 1)

end A026534

/-! ## A026534.P5881604266464069726

`∑[6*a(n-2)]` with `a(0)=1, a(1)=3`
-/

namespace A026534.P5881604266464069726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  6 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026534.P5881604266464069726

namespace A026534

/-- `∑[6*a(n-2)]` -/
def P5881604266464069726.Spec : Prop :=
  ∀ n, (P5881604266464069726.a n : ℤ) = A026534 (n + 1)

end A026534

/-! ## A026534.P7516620262775611082

`∑[∏[n%2+2]/2]`
-/

namespace A026534.P7516620262775611082
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2 + 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026534.P7516620262775611082

namespace A026534

/-- `∑[∏[n%2+2]/2]` -/
def P7516620262775611082.Spec : Prop :=
  ∀ n, P7516620262775611082.a n = (A026534 (n + 1) : ℚ)

end A026534

/-! ## A026534.P7599895645622806064

`∑[∏[and(1, n)+2]/2]`
-/

namespace A026534.P7599895645622806064
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n + 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026534.P7599895645622806064

namespace A026534

/-- `∑[∏[and(1, n)+2]/2]` -/
def P7599895645622806064.Spec : Prop :=
  ∀ n, P7599895645622806064.a n = (A026534 (n + 1) : ℚ)

end A026534

/-! ## A026534.P7186154574668831589

`∑[∏[xor(2, and(1, n))]/2]`
-/

namespace A026534.P7186154574668831589
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (Nat.land 1 n)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026534.P7186154574668831589

namespace A026534

/-- `∑[∏[xor(2, and(1, n))]/2]` -/
def P7186154574668831589.Spec : Prop :=
  ∀ n, P7186154574668831589.a n = (A026534 (n + 1) : ℚ)

end A026534

/-! ## A026534.P14471029047815056791

`6*a(n-2)+4` with `a(0)=1, a(1)=4`
-/

namespace A026534.P14471029047815056791
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  6 * a (n - 2) + 4

end

end A026534.P14471029047815056791

namespace A026534

/-- `6*a(n-2)+4` -/
def P14471029047815056791.Spec : Prop :=
  ∀ n, (P14471029047815056791.a n : ℤ) = A026534 (n + 1)

end A026534

/-! ## A026534.P11731619639145484257

`4-(a(n-2)-7*a(n-2))` with `a(0)=1, a(1)=4`
-/

namespace A026534.P11731619639145484257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  4 - (a (n - 2) - 7 * a (n - 2))

end

end A026534.P11731619639145484257

namespace A026534

/-- `4-(a(n-2)-7*a(n-2))` -/
def P11731619639145484257.Spec : Prop :=
  ∀ n, P11731619639145484257.a n = A026534 (n + 1)

end A026534

/-! ## A026534.P11067599182990958170

`∑[A026532(n+1)]`
-/

namespace A026534.P11067599182990958170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026532 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026534.P11067599182990958170

namespace A026534

/-- `∑[A026532(n+1)]` -/
def P11067599182990958170.Spec : Prop :=
  ∀ n, P11067599182990958170.a n = A026534 (n + 1)

end A026534

/-! ## A026534.P16513608600468831030

`∑[∏[A186181(2*n)]]`
-/

namespace A026534.P16513608600468831030
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186181 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026534.P16513608600468831030

namespace A026534

/-- `∑[∏[A186181(2*n)]]` -/
def P16513608600468831030.Spec : Prop :=
  ∀ n, P16513608600468831030.a n = A026534 (n + 1)

end A026534

/-! ## A026534.P14935649308170156922

`∑[∏[A010693(n)]/2]`
-/

namespace A026534.P14935649308170156922
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010693 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026534.P14935649308170156922

namespace A026534

/-- `∑[∏[A010693(n)]/2]` -/
def P14935649308170156922.Spec : Prop :=
  ∀ n, P14935649308170156922.a n = (A026534 (n + 1) : ℚ)

end A026534

/-! ## A026534.P15561025845864926136

`∑[A026549(n+1)/2]`
-/

namespace A026534.P15561025845864926136
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026549 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026534.P15561025845864926136

namespace A026534

/-- `∑[A026549(n+1)/2]` -/
def P15561025845864926136.Spec : Prop :=
  ∀ n, P15561025845864926136.a n = (A026534 (n + 1) : ℚ)

end A026534

/-! ## A026534.P5922691369612724984

`∑[(A164560(n+1)+1)/2]`
-/

namespace A026534.P5922691369612724984
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164560 (n + 1) + 1 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026534.P5922691369612724984

namespace A026534

/-- `∑[(A164560(n+1)+1)/2]` -/
def P5922691369612724984.Spec : Prop :=
  ∀ n, P5922691369612724984.a n = (A026534 (n + 1) : ℚ)

end A026534

/-! ## A026534.P17514666674083999878

`∑[∏[A020639(A008486(n))]]`
-/

namespace A026534.P17514666674083999878
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A008486 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026534.P17514666674083999878

namespace A026534

/-- `∑[∏[A020639(A008486(n))]]` -/
def P17514666674083999878.Spec : Prop :=
  ∀ n, P17514666674083999878.a n = A026534 (n + 1)

end A026534

/-! ## A026534.P2820318404234600665

`∑[∏[A006530(A071044(n))]]`
-/

namespace A026534.P2820318404234600665
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A071044 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026534.P2820318404234600665

namespace A026534

/-- `∑[∏[A006530(A071044(n))]]` -/
def P2820318404234600665.Spec : Prop :=
  ∀ n, P2820318404234600665.a n = A026534 (n + 1)

end A026534

/-! ## A026534.P4944575101724605480

`∑[∏[A164358(n*A164358(n))]]`
-/

namespace A026534.P4944575101724605480
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164358 ((n : ℤ) * A164358 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026534.P4944575101724605480

namespace A026534

/-- `∑[∏[A164358(n*A164358(n))]]` -/
def P4944575101724605480.Spec : Prop :=
  ∀ n, P4944575101724605480.a n = A026534 (n + 1)

end A026534

/-! ## A026534.P724228575012401563

`∑[A258439(n+1)*A258439(n)]`
-/

namespace A026534.P724228575012401563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258439 (n + 1) * A258439 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026534.P724228575012401563

namespace A026534

/-- `∑[A258439(n+1)*A258439(n)]` -/
def P724228575012401563.Spec : Prop :=
  ∀ n, P724228575012401563.a n = A026534 (n + 1)

end A026534

/-! ## A026534.P17234862131231665006

`A329114(n+2)+A329114(n+3)`
-/

namespace A026534.P17234862131231665006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329114 (n + 2) + A329114 (n + 3)

end

end A026534.P17234862131231665006

namespace A026534

/-- `A329114(n+2)+A329114(n+3)` -/
def P17234862131231665006.Spec : Prop :=
  ∀ n, P17234862131231665006.a n = A026534 (n + 1)

end A026534

/-!
# A026535: a(n) = t(1+5n) where t = A001285 (Thue-Morse sequence).

The programs for A026535, the canonical program `A026535.P9991868265811698580` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026535 has offset 0).

The definition of A026535 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A026535.P9991868265811698580

`1+A000120(5*n+1)%2`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A026535

/-- `1+A000120(5*n+1)%2` -/
def P9991868265811698580.Spec : Prop :=
  ∀ n, P9991868265811698580.a n = A026535 n

theorem P9991868265811698580.correct : P9991868265811698580.Spec := by
  intro n
  simp only [A026535]

end A026535

/-! ## A026535.P10477693799362943917

`A046821(n)%2+1`
-/

namespace A026535.P10477693799362943917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046821 n) 2 + 1

end

end A026535.P10477693799362943917

namespace A026535

/-- `A046821(n)%2+1` -/
def P10477693799362943917.Spec : Prop :=
  ∀ n, P10477693799362943917.a n = A026535 n

end A026535

/-! ## A026535.P3473713263889247215

`A001316(5*n+1)%3`
-/

namespace A026535.P3473713263889247215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001316 (5 * n + 1)) 3

end

end A026535.P3473713263889247215

namespace A026535

/-- `A001316(5*n+1)%3` -/
def P3473713263889247215.Spec : Prop :=
  ∀ n, P3473713263889247215.a n = A026535 n

end A026535

/-! ## A026535.P9989629223536088245

`A000034(A046821(n))`
-/

namespace A026535.P9989629223536088245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A046821 n).toNat

end

end A026535.P9989629223536088245

namespace A026535

/-- `A000034(A046821(n))` -/
def P9989629223536088245.Spec : Prop :=
  ∀ n, P9989629223536088245.a n = A026535 n

end A026535

/-! ## A026535.P623203884522618389

`A014695(A046821(n)²)`
-/

namespace A026535.P623203884522618389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014695 (A046821 n ^ 2).toNat

end

end A026535.P623203884522618389

namespace A026535

/-- `A014695(A046821(n)²)` -/
def P623203884522618389.Spec : Prop :=
  ∀ n, P623203884522618389.a n = A026535 n

end A026535

/-! ## A026535.P14991770315491325625

`gcd(2, A046823(2*n))`
-/

namespace A026535.P14991770315491325625
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A046823 (2 * n))

end

end A026535.P14991770315491325625

namespace A026535

/-- `gcd(2, A046823(2*n))` -/
def P14991770315491325625.Spec : Prop :=
  ∀ n, (P14991770315491325625.a n : ℤ) = A026535 n

end A026535

/-! ## A026535.P4282790107033178170

`1+A010060(5*n+1)`
-/

namespace A026535.P4282790107033178170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A010060 (5 * n + 1)

end

end A026535.P4282790107033178170

namespace A026535

/-- `1+A010060(5*n+1)` -/
def P4282790107033178170.Spec : Prop :=
  ∀ n, P4282790107033178170.a n = A026535 n

end A026535

/-! ## A026535.P4801421534663715751

`A163542(5*(4*n+1))`
-/

namespace A026535.P4801421534663715751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163542 (5 * (4 * n + 1))

end

end A026535.P4801421534663715751

namespace A026535

/-- `A163542(5*(4*n+1))` -/
def P4801421534663715751.Spec : Prop :=
  ∀ n, P4801421534663715751.a n = A026535 n

end A026535

/-! ## A026535.P395673007993091062

`A001285(1+n*5)`
-/

namespace A026535.P395673007993091062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (1 + n * 5)

end

end A026535.P395673007993091062

namespace A026535

/-- `A001285(1+n*5)` -/
def P395673007993091062.Spec : Prop :=
  ∀ n, P395673007993091062.a n = A026535 n

end A026535

/-! ## A026535.P16753902154251089648

`2-A010059(5*n+1)`
-/

namespace A026535.P16753902154251089648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A010059 (5 * n + 1)

end

end A026535.P16753902154251089648

namespace A026535

/-- `2-A010059(5*n+1)` -/
def P16753902154251089648.Spec : Prop :=
  ∀ n, P16753902154251089648.a n = A026535 n

end A026535

/-! ## A026535.P14043650311969394975

`gcd(10, A000069(4*n+2+n))`
-/

namespace A026535.P14043650311969394975
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 10 (A000069 (4 * n + 2 + n))

end

end A026535.P14043650311969394975

namespace A026535

/-- `gcd(10, A000069(4*n+2+n))` -/
def P14043650311969394975.Spec : Prop :=
  ∀ n, (P14043650311969394975.a n : ℤ) = A026535 n

end A026535

/-! ## A026535.P5443641186996779121

`A040001(A000069(5*n+2))`
-/

namespace A026535.P5443641186996779121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A000069 (5 * n + 2)).toNat

end

end A026535.P5443641186996779121

namespace A026535

/-- `A040001(A000069(5*n+2))` -/
def P5443641186996779121.Spec : Prop :=
  ∀ n, P5443641186996779121.a n = A026535 n

end A026535

/-! ## A026535.P7391853482978455778

`(A000120(A016873(n)-1)%2)²+1`
-/

namespace A026535.P7391853482978455778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000120 (A016873 n - 1).toNat) 2 ^ 2 + 1

end

end A026535.P7391853482978455778

namespace A026535

/-- `(A000120(A016873(n)-1)%2)²+1` -/
def P7391853482978455778.Spec : Prop :=
  ∀ n, P7391853482978455778.a n = A026535 n

end A026535

/-! ## A026535.P7474817561607741727

`A277822(A017101(n)+2*n)`
-/

namespace A026535.P7474817561607741727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277822 (A017101 n + (2 * n : ℤ)).toNat

end

end A026535.P7474817561607741727

namespace A026535

/-- `A277822(A017101(n)+2*n)` -/
def P7474817561607741727.Spec : Prop :=
  ∀ n, P7474817561607741727.a n = A026535 n

end A026535

/-! ## A026535.P9609850322691371842

`A010059(10*n+3)+1`
-/

namespace A026535.P9609850322691371842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 (10 * n + 3) + 1

end

end A026535.P9609850322691371842

namespace A026535

/-- `A010059(10*n+3)+1` -/
def P9609850322691371842.Spec : Prop :=
  ∀ n, P9609850322691371842.a n = A026535 n

end A026535

/-! ## A026535.P17666140318427811858

`A000069(10*n+4)%5`
-/

namespace A026535.P17666140318427811858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000069 (10 * n + 4)) 5

end

end A026535.P17666140318427811858

namespace A026535

/-- `A000069(10*n+4)%5` -/
def P17666140318427811858.Spec : Prop :=
  ∀ n, P17666140318427811858.a n = A026535 n

end A026535

/-! ## A026535.P8886019944671152677

`gcd(6, A005836(10*n+4))`
-/

namespace A026535.P8886019944671152677
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 6 (A005836 (10 * n + 4))

end

end A026535.P8886019944671152677

namespace A026535

/-- `gcd(6, A005836(10*n+4))` -/
def P8886019944671152677.Spec : Prop :=
  ∀ n, (P8886019944671152677.a n : ℤ) = A026535 n

end A026535

/-! ## A026535.P2625956763507073035

`A036578(A017293(n))`
-/

namespace A026535.P2625956763507073035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036578 (A017293 n).toNat

end

end A026535.P2625956763507073035

namespace A026535

/-- `A036578(A017293(n))` -/
def P2625956763507073035.Spec : Prop :=
  ∀ n, P2625956763507073035.a n = A026535 n

end A026535

/-! ## A026535.P7617808455507583889

`A036583(A139245(n+1))`
-/

namespace A026535.P7617808455507583889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036583 (A139245 (n + 1)).toNat

end

end A026535.P7617808455507583889

namespace A026535

/-- `A036583(A139245(n+1))` -/
def P7617808455507583889.Spec : Prop :=
  ∀ n, P7617808455507583889.a n = A026535 n

end A026535

/-! ## A026535.P4764293639886305783

`A026517(A063152(n+1))`
-/

namespace A026535.P4764293639886305783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026517 (A063152 (n + 1)).toNat

end

end A026535.P4764293639886305783

namespace A026535

/-- `A026517(A063152(n+1))` -/
def P4764293639886305783.Spec : Prop :=
  ∀ n, P4764293639886305783.a n = A026535 n

end A026535

/-!
# A026536: Irregular triangular array T read by rows: T(i,0 ) = T(i,2i) = 1 for i >= 0; T(i,1) = T(i,2i-1) = floor(i/2) for i >= 1; for even n >= 2, T(i,j) = T(i-1,j-2) + T(i-1,j-1) + T(i-1,j) for j = 2..2i-2, for odd n >= 3, T(i,j) = T(i-1,j-2) + T(i-1,j) for j = 2..2i-2.

The programs for A026536, there is no canonical definition to state claims against.
-/

/-! ## A026536.P10918891627368153148

`or(A024996(n), A257000(A293642(n)))`
-/

namespace A026536.P10918891627368153148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A024996 n) (A257000 (A293642 n).toNat)

end

end A026536.P10918891627368153148

/-! ## A026536.P14043337152671266773

`A257000(A097331(n))+A024996(n)`
-/

namespace A026536.P14043337152671266773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257000 (A097331 n).toNat + A024996 n

end

end A026536.P14043337152671266773

/-! ## A026536.P11015708914908740985

`A024996(n)^A368280(A368300(n+2))`
-/

namespace A026536.P11015708914908740985
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024996 n : ℚ) ^ (A368280 (A368300 (n + 2)).toNat : ℤ)

end

end A026536.P11015708914908740985

/-! ## A026536.P12263918079795557892

`or(A024996(n), A030315(A124669(n+1)))`
-/

namespace A026536.P12263918079795557892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A024996 n) (A030315 (A124669 (n + 1)).toNat)

end

end A026536.P12263918079795557892

/-! ## A026536.P1787096865814224230

`or(A024996(n), A200246(A252695(n+4)))`
-/

namespace A026536.P1787096865814224230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A024996 n) (A200246 (A252695 (n + 4)).toNat)

end

end A026536.P1787096865814224230

/-!
# A026537: a(n) = T(n,n), T given by A026536. Also a(n) = number of integer strings s(0), ..., s(n), counted by T, such that s(n)=0.

The programs for A026537, there is no canonical definition to state claims against.
-/

/-! ## A026537.P14412782511919678477

`2*A026548(n)-A026549(n)`
-/

namespace A026537.P14412782511919678477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026548 n - A026549 n

end

end A026537.P14412782511919678477

/-! ## A026537.P12688322392400928869

`A026536(∑[2*n])`
-/

namespace A026537.P12688322392400928869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A026537.P12688322392400928869

/-!
# A026538: a(n) = T(n,n-1), T given by A026536. Also a(n) = number of integer strings s(0), ..., s(n), counted by T, such that s(n) = 1.

The programs for A026538, there is no canonical definition to state claims against.
-/

/-! ## A026538.P12432926469400563308

`A026536((1+n)²+n)`
-/

namespace A026538.P12432926469400563308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 ((1 + n) ^ 2 + n)

end

end A026538.P12432926469400563308

/-!
# A026539: a(n) = T(n,n-2), T given by A026536. Also a(n) = number of integer strings s(0), ..., s(n), counted by T, such that s(n) = 2.

The programs for A026539, there is no canonical definition to state claims against.
-/

/-! ## A026539.P3018523141193807481

`A026536(∑[2*(2+n)])`
-/

namespace A026539.P3018523141193807481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A026539.P3018523141193807481

/-! ## A026539.P4134490959727730393

`Δ[A026536((n+3)*n)+a(n-1)]` with `a(0)=7`
-/

namespace A026539.P4134490959727730393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7] fun n f1 =>
  A026536 ((n + 3) * n) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026539.P4134490959727730393

/-!
# A026540: a(n) = T(n,n-3), T given by A026536. Also number of integer strings s(0), ..., s(n), counted by T, such that s(n) = 3.

The programs for A026540, there is no canonical definition to state claims against.
-/

/-! ## A026540.P11833929706829105846

`A026536((3+n)²+n)`
-/

namespace A026540.P11833929706829105846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 ((3 + n) ^ 2 + n)

end

end A026540.P11833929706829105846

/-! ## A026540.P14815074779274276208

`record[A026536(∑[A092535(n)])]`
-/

namespace A026540.P14815074779274276208
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092535 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026540.P14815074779274276208

/-! ## A026540.P12019097513417112454

`record[A026536(∑[A004278(1+n)]-1)]`
-/

namespace A026540.P12019097513417112454
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004278 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 (∑ j ∈ Finset.range (n + 1), f2 j - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026540.P12019097513417112454

/-! ## A026540.P16483715510456597468

`record[A026536(2*n+3)/A098473(n)]`
-/

namespace A026540.P16483715510456597468
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026536 (2 * n + 3) : ℚ) / (A098473 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026540.P16483715510456597468

/-! ## A026540.P5744786954696300413

`record[A026536(2*n+1)/A107230(n+1)]`
-/

namespace A026540.P5744786954696300413
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026536 (2 * n + 1) : ℚ) / (A107230 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026540.P5744786954696300413

/-!
# A026541: a(n) = T(n,n-4), T given by A026536. Also a(n) = number of integer strings s(0), ..., s(n), counted by T, such that s(n) = 4.

The programs for A026541, there is no canonical definition to state claims against.
-/

/-! ## A026541.P10598881633892121270

`A026536((4+n)²+n)`
-/

namespace A026541.P10598881633892121270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 ((4 + n) ^ 2 + n)

end

end A026541.P10598881633892121270

/-! ## A026541.P16776326826613137285

`record[A026536(n*(n-1)+4)]`
-/

namespace A026541.P16776326826613137285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 ((n : ℤ) * ((n : ℤ) - 1) + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026541.P16776326826613137285

/-! ## A026541.P1923056080587150806

`record[A026536(2*n)/A107230(n+1)]`
-/

namespace A026541.P1923056080587150806
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026536 (2 * n) : ℚ) / (A107230 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026541.P1923056080587150806

/-!
# A026542: Expansion of 1/((1-2*x)*(1-6*x)*(1-7*x)*(1-11*x)).

The programs for A026542, the canonical program `A026542.P11902449526600879087` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026542 has offset 0).

The definition of A026542 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+233x^2-832x^3+924x^4))` (program `A026542.P11902449526600879087`, by `A026542.P11902449526600879087.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A026542.P11902449526600879087

`ogf(1/(1-26x+233x^2-832x^3+924x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A026542

/-- `ogf(1/(1-26x+233x^2-832x^3+924x^4))` -/
def P11902449526600879087.Spec : Prop :=
  ∀ n, P11902449526600879087.a n = A026542 n

theorem P11902449526600879087.correct : P11902449526600879087.Spec := by
  intro n
  simp only [A026542]

end A026542

/-! ## A026542.P1113381856411554348

`(11^(n+3)-9*7^(n+3)+9*6^(n+3)-2^(n+3))/180`
-/

namespace A026542.P1113381856411554348
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 3) : ℤ) - (9 * 7 ^ (n + 3) : ℤ) + (9 * 6 ^ (n + 3) : ℤ) - (2 ^ (n + 3) : ℤ) : ℚ) / 180

end

end A026542.P1113381856411554348

namespace A026542

/-- `(11^(n+3)-9*7^(n+3)+9*6^(n+3)-2^(n+3))/180` -/
def P1113381856411554348.Spec : Prop :=
  ∀ n, P1113381856411554348.a n = (A026542 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1113381856411554348.correct : P1113381856411554348.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026542, Nat.add_sub_cancel, A026542.P1113381856411554348.a, A026542.P11902449526600879087.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A026542

/-! ## A026542.P16011282403234073733

`A020573(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A026542.P16011282403234073733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020573 n + 2 * a (n - 1)

end

end A026542.P16011282403234073733

namespace A026542

/-- `A020573(n)+2*a(n-1)` -/
def P16011282403234073733.Spec : Prop :=
  ∀ n, P16011282403234073733.a n = A026542 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16011282403234073733.correct : P16011282403234073733.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026542] [A026542.P16011282403234073733.a, A026542.P11902449526600879087.a] [A020573, A020573.P15908875469293147504.a]

end A026542

/-! ## A026542.P16281272658493600778

`A016314(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A026542.P16281272658493600778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016314 n + 6 * a (n - 1)

end

end A026542.P16281272658493600778

namespace A026542

/-- `A016314(n)+6*a(n-1)` -/
def P16281272658493600778.Spec : Prop :=
  ∀ n, P16281272658493600778.a n = A026542 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16281272658493600778.correct : P16281272658493600778.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026542] [A026542.P16281272658493600778.a, A026542.P11902449526600879087.a] [A016314, A016314.P17577069745223508229.a]

end A026542

/-! ## A026542.P11469639543333141621

`2*A021244(n)-A021174(n)`
-/

namespace A026542.P11469639543333141621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021244 n - A021174 n

end

end A026542.P11469639543333141621

namespace A026542

/-- `2*A021244(n)-A021174(n)` -/
def P11469639543333141621.Spec : Prop :=
  ∀ n, P11469639543333141621.a n = A026542 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11469639543333141621.correct : P11469639543333141621.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026542, Nat.add_sub_cancel, A026542.P11469639543333141621.a, A026542.P11902449526600879087.a, A021174, A021174.P6931284834891717298.a, A021244, A021244.P14968163150115551335.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 233, -832, 924] [1, -16, 83, -152, 84] [1, -42, 732, -6870, 37611, -121440, 222728, -210336, 77616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 133, -267, 154] [1, -21, 158, -492, 504] [1, -42, 732, -6870, 37611, -121440, 222728, -210336, 77616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -152, 84] [1, -26, 233, -832, 924] [1, -42, 732, -6870, 37611, -121440, 222728, -210336, 77616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A026542

/-! ## A026542.P15041843082606718450

`2*A025941(n)-A025937(n)`
-/

namespace A026542.P15041843082606718450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025941 n - A025937 n

end

end A026542.P15041843082606718450

namespace A026542

/-- `2*A025941(n)-A025937(n)` -/
def P15041843082606718450.Spec : Prop :=
  ∀ n, P15041843082606718450.a n = A026542 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15041843082606718450.correct : P15041843082606718450.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026542, Nat.add_sub_cancel, A026542.P15041843082606718450.a, A026542.P11902449526600879087.a, A025937, A025937.P16511030986786114502.a, A025941, A025941.P7086496740029948699.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 233, -832, 924] [1, -18, 113, -288, 252] [1, -44, 814, -8252, 49969, -184304, 402744, -475776, 232848] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 157, -432, 396] [1, -22, 173, -560, 588] [1, -44, 814, -8252, 49969, -184304, 402744, -475776, 232848] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 113, -288, 252] [1, -26, 233, -832, 924] [1, -44, 814, -8252, 49969, -184304, 402744, -475776, 232848] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A026542

/-! ## A026542.P17939476989774483488

`A021229(n)+A021294(n)-A021174(n)`
-/

namespace A026542.P17939476989774483488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021229 n + (A021294 n - A021174 n)

end

end A026542.P17939476989774483488

namespace A026542

/-- `A021229(n)+A021294(n)-A021174(n)` -/
def P17939476989774483488.Spec : Prop :=
  ∀ n, P17939476989774483488.a n = A026542 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17939476989774483488.correct : P17939476989774483488.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026542, Nat.add_sub_cancel, A026542.P17939476989774483488.a, A026542.P11902449526600879087.a, A021174, A021174.P6931284834891717298.a, A021229, A021229.P11328576648863332156.a, A021294, A021294.P11565409429936747982.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -26, 233, -832, 924] [1, -35, 500, -3758, 16013, -39131, 53542, -37716, 10584] [1, -61, 1643, -25745, 260265, -1779423, 8390633, -27342539, 60819490, -89767000, 83318592, -43655472, 9779616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -23, 161, -337, 198] [1, -38, 608, -5306, 27335, -84032, 148456, -136416, 49392] [1, -61, 1643, -25745, 260265, -1779423, 8390633, -27342539, 60819490, -89767000, 83318592, -43655472, 9779616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -19, 113, -221, 126] [1, -42, 732, -6870, 37611, -121440, 222728, -210336, 77616] [1, -61, 1643, -25745, 260265, -1779423, 8390633, -27342539, 60819490, -89767000, 83318592, -43655472, 9779616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -16, 83, -152, 84] [1, -45, 840, -8418, 48933, -166341, 317642, -309036, 116424] [1, -61, 1643, -25745, 260265, -1779423, 8390633, -27342539, 60819490, -89767000, 83318592, -43655472, 9779616] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A026542

/-! ## A026542.P4230960075788319582

`A025995(n)+A025995(n)-A025990(n)`
-/

namespace A026542.P4230960075788319582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025995 n + (A025995 n - A025990 n)

end

end A026542.P4230960075788319582

namespace A026542

/-- `A025995(n)+A025995(n)-A025990(n)` -/
def P4230960075788319582.Spec : Prop :=
  ∀ n, P4230960075788319582.a n = A026542 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4230960075788319582.correct : P4230960075788319582.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026542, Nat.add_sub_cancel, A026542.P4230960075788319582.a, A026542.P11902449526600879087.a, A025990, A025990.P10115998802854494895.a, A025995, A025995.P15709415879383879307.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 233, -832, 924] [1, -24, 195, -632, 660] [1, -50, 1052, -12126, 83419, -348832, 859784, -1133088, 609840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 213, -719, 770] [1, -25, 214, -732, 792] [1, -50, 1052, -12126, 83419, -348832, 859784, -1133088, 609840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 195, -632, 660] [1, -26, 233, -832, 924] [1, -50, 1052, -12126, 83419, -348832, 859784, -1133088, 609840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A026542

/-! ## A026542.P11859044671122372895

`Δ[A021244(n)-A021204(n)]`
-/

namespace A026542.P11859044671122372895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021244 n - A021204 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026542.P11859044671122372895

namespace A026542

/-- `Δ[A021244(n)-A021204(n)]` -/
def P11859044671122372895.Spec : Prop :=
  ∀ n, P11859044671122372895.a n = A026542 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11859044671122372895.correct : P11859044671122372895.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026542, Nat.add_sub_cancel, A026542.P11859044671122372895.f1, A026542.P11859044671122372895.a, A026542.P11902449526600879087.a, A021204, A021204.P9941965411782220331.a, A021244, A021244.P14968163150115551335.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 233, -832, 924] [1, -20, 119, -232, 132] [1, -46, 872, -8818, 51455, -174976, 333736, -324192, 121968] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -21, 133, -267, 154] [1, -25, 214, -732, 792] [1, -46, 872, -8818, 51455, -174976, 333736, -324192, 121968] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -20, 119, -232, 132] [1, -26, 233, -832, 924] [1, -46, 872, -8818, 51455, -174976, 333736, -324192, 121968] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 133, -267, 154] [1, -25, 214, -732, 792] [1, -46, 872, -8818, 51455, -174976, 333736, -324192, 121968] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 119, -232, 132] [1, -26, 233, -832, 924] [1, -46, 872, -8818, 51455, -174976, 333736, -324192, 121968] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A026542

/-! ## A026542.P7702103372503624240

`2*A025995(n)-A025990(n)`
-/

namespace A026542.P7702103372503624240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025995 n - A025990 n

end

end A026542.P7702103372503624240

namespace A026542

/-- `2*A025995(n)-A025990(n)` -/
def P7702103372503624240.Spec : Prop :=
  ∀ n, P7702103372503624240.a n = A026542 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7702103372503624240.correct : P7702103372503624240.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026542, Nat.add_sub_cancel, A026542.P7702103372503624240.a, A026542.P11902449526600879087.a, A025990, A025990.P10115998802854494895.a, A025995, A025995.P15709415879383879307.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 233, -832, 924] [1, -24, 195, -632, 660] [1, -50, 1052, -12126, 83419, -348832, 859784, -1133088, 609840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 213, -719, 770] [1, -25, 214, -732, 792] [1, -50, 1052, -12126, 83419, -348832, 859784, -1133088, 609840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 195, -632, 660] [1, -26, 233, -832, 924] [1, -50, 1052, -12126, 83419, -348832, 859784, -1133088, 609840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A026542

/-!
# A026543: Expansion of 1/((1-2*x)*(1-6*x)*(1-7*x)*(1-12*x)).

The programs for A026543, there is no canonical definition to state claims against.
-/

/-! ## A026543.P12940855692309786908

`a(n-1)+A020577(n)+a(n-1)` with `a(0)=1`
-/

namespace A026543.P12940855692309786908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A020577 n + a (n - 1))

end

end A026543.P12940855692309786908

/-! ## A026543.P182854527728042259

`A016315(n)+5*a(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A026543.P182854527728042259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016315 n + 5 * a (n - 1) + a (n - 1)

end

end A026543.P182854527728042259

/-! ## A026543.P8841826059768336941

`Δ[A021254(n)-A021214(n)]`
-/

namespace A026543.P8841826059768336941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021254 n - A021214 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026543.P8841826059768336941

/-! ## A026543.P17304444909363136791

`2*A016315(n)-A016304(n)`
-/

namespace A026543.P17304444909363136791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016315 n - A016304 n

end

end A026543.P17304444909363136791

/-! ## A026543.P16197554257621898305

`2*A025996(n)-A025991(n)`
-/

namespace A026543.P16197554257621898305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025996 n - A025991 n

end

end A026543.P16197554257621898305

/-! ## A026543.P10403739905871911134

`A016315(n+1)-A016309(n+1)`
-/

namespace A026543.P10403739905871911134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016315 (n + 1) - A016309 (n + 1)

end

end A026543.P10403739905871911134

/-! ## A026543.P2463693659136287446

`A021214(n)+A021254(n)-A021174(n)`
-/

namespace A026543.P2463693659136287446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021214 n + (A021254 n - A021174 n)

end

end A026543.P2463693659136287446

/-!
# A026545: a(n) = T(2n-1, n-1), T given by A026536.

The programs for A026545, there is no canonical definition to state claims against.
-/

/-! ## A026545.P12655433877673239904

`A026547(Δ[n²])`
-/

namespace A026545.P12655433877673239904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026547 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A026545.P12655433877673239904

/-! ## A026545.P3451724967290435623

`A026536(A001107(n+1))`
-/

namespace A026545.P3451724967290435623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 (A001107 (n + 1)).toNat

end

end A026545.P3451724967290435623

/-!
# A026546: a(n) = T(2n-1,n-2), T given by A026536.

The programs for A026546, there is no canonical definition to state claims against.
-/

/-! ## A026546.P8767687664340121592

`A026536(∑[A004768(n)])`
-/

namespace A026546.P8767687664340121592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004768 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A026546.P8767687664340121592

/-! ## A026546.P16494347093382226122

`record[A026536(A308217(n)+n)]`
-/

namespace A026546.P16494347093382226122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 (A308217 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026546.P16494347093382226122

/-!
# A026547: a(n) = T(n, floor(n/2)), T given by A026536.

The programs for A026547, there is no canonical definition to state claims against.
-/

/-! ## A026547.P150825856299612856

`A026536(A035608(n))`
-/

namespace A026547.P150825856299612856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026536 (A035608 n).toNat

end

end A026547.P150825856299612856

/-!
# A026548: a(n) = T(n,0) + T(n,1) + ... + T(n,n), T given by A026536.

The programs for A026548, there is no canonical definition to state claims against.
-/

/-! ## A026548.P17358532440004153311

`A026531(n)-n%2*a(n-1)` with `a(0)=1`
-/

namespace A026548.P17358532440004153311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A026531 n - ((n % 2 : ℕ) : ℤ) * a (n - 1)

end

end A026548.P17358532440004153311

/-! ## A026548.P981459760069547044

`(A026549(n)+A026537(n))/2`
-/

namespace A026548.P981459760069547044
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026549 n + A026537 n : ℚ) / 2

end

end A026548.P981459760069547044

/-! ## A026548.P526329414819486225

`A026537(n)+A014682(A026549(n)-A026537(n))`
-/

namespace A026548.P526329414819486225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026537 n + A014682 (A026549 n - A026537 n).toNat

end

end A026548.P526329414819486225

/-! ## A026548.P5698587664919305236

`A014682(A026549(n)+A026537(n))`
-/

namespace A026548.P5698587664919305236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A026549 n + A026537 n).toNat

end

end A026548.P5698587664919305236

/-! ## A026548.P4974454946299452187

`A304529(A026549(n)+A026537(n))`
-/

namespace A026548.P4974454946299452187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304529 (A026549 n + A026537 n).toNat

end

end A026548.P4974454946299452187

/-!
# A026549: Ratios of successive terms are 2, 3, 2, 3, 2, 3, 2, 3, ...

The programs for A026549, the canonical program `A026549.P5486993898927830943` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026549 has offset 0).

The definition of A026549 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A026549.P4492400813491043632

`ogf((1+2x)/(1-6x^2))`
-/

namespace A026549.P4492400813491043632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, 0, -6] n

end

end A026549.P4492400813491043632

namespace A026549

/-- `ogf((1+2x)/(1-6x^2))` -/
def P4492400813491043632.Spec : Prop :=
  ∀ n, P4492400813491043632.a n = A026549 n

/-- Found by the tactic `generating_function`. -/
theorem P4492400813491043632.correct : P4492400813491043632.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026549, Nat.add_sub_cancel, A026549.P4492400813491043632.a, A026549.P5486993898927830943.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026549

/-! ## A026549.P5486993898927830943

`6*a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A026549

/-- `6*a(n-2)` -/
def P5486993898927830943.Spec : Prop :=
  ∀ n, (P5486993898927830943.a n : ℤ) = A026549 n

theorem P5486993898927830943.correct : P5486993898927830943.Spec := by
  intro n
  simp only [A026549]

end A026549

/-! ## A026549.P5506250015259784279

`1/2*(3-(-1)^n)*6^floor(n/2)`
-/

namespace A026549.P5506250015259784279
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (3 - (-1) ^ n : ℚ) * (6 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A026549.P5506250015259784279

namespace A026549

/-- `1/2*(3-(-1)^n)*6^floor(n/2)` -/
def P5506250015259784279.Spec : Prop :=
  ∀ n, P5506250015259784279.a n = (A026549 n : ℚ)

end A026549

/-! ## A026549.P2243340000175309259

`record[6*T(n-1,k-1)]` with `a(0)=1, a(1)=2`
-/

namespace A026549.P2243340000175309259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  6 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026549.P2243340000175309259

namespace A026549

/-- `record[6*T(n-1,k-1)]` -/
def P2243340000175309259.Spec : Prop :=
  ∀ n, (P2243340000175309259.a n : ℤ) = A026549 n

end A026549

/-! ## A026549.P8524772404717549663

`record[6*T(n-1,k)]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A026549.P8524772404717549663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  6 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026549.P8524772404717549663

namespace A026549

/-- `record[6*T(n-1,k)]` -/
def P8524772404717549663.Spec : Prop :=
  ∀ n, (P8524772404717549663.a n : ℤ) = A026549 n

end A026549

/-! ## A026549.P4507983943290591570

`∏[2+(n-1)%2]`
-/

namespace A026549.P4507983943290591570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + Int.tmod ((n : ℤ) - 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026549.P4507983943290591570

namespace A026549

/-- `∏[2+(n-1)%2]` -/
def P4507983943290591570.Spec : Prop :=
  ∀ n, P4507983943290591570.a n = A026549 n

end A026549

/-! ## A026549.P11737200421392769916

`∏[runs[ceil(2*n/5)]]`
-/

namespace A026549.P11737200421392769916
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 * ((n : ℚ) / 5)⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026549.P11737200421392769916

namespace A026549

/-- `∏[runs[ceil(2*n/5)]]` -/
def P11737200421392769916.Spec : Prop :=
  ∀ n, (P11737200421392769916.a n : ℤ) = A026549 n

end A026549

/-! ## A026549.P2848752771250537212

`∏[5-a(n-1)]` with `a(0)=1, a(1)=2`
-/

namespace A026549.P2848752771250537212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  5 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026549.P2848752771250537212

namespace A026549

/-- `∏[5-a(n-1)]` -/
def P2848752771250537212.Spec : Prop :=
  ∀ n, P2848752771250537212.a n = A026549 n

end A026549

/-! ## A026549.P14796360219096368069

`-∏[or(2, n-1)%4]`
-/

namespace A026549.P14796360219096368069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.lor 2 ((n : ℤ) - 1)) 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f1 j)

end

end A026549.P14796360219096368069

namespace A026549

/-- `-∏[or(2, n-1)%4]` -/
def P14796360219096368069.Spec : Prop :=
  ∀ n, P14796360219096368069.a n = A026549 n

end A026549

/-! ## A026549.P15570801521382160463

`∏[or(3, (n+2)²)%(n+2)]`
-/

namespace A026549.P15570801521382160463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 ((n + 2) ^ 2) % (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026549.P15570801521382160463

namespace A026549

/-- `∏[or(3, (n+2)²)%(n+2)]` -/
def P15570801521382160463.Spec : Prop :=
  ∀ n, (P15570801521382160463.a n : ℤ) = A026549 n

end A026549

/-! ## A026549.P13848420829034848870

`a(n-2)/(1-5/6)` with `a(0)=1, a(1)=2`
-/

namespace A026549.P13848420829034848870
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) / (1 - (5 : ℚ) / 6)

end

end A026549.P13848420829034848870

namespace A026549

/-- `a(n-2)/(1-5/6)` -/
def P13848420829034848870.Spec : Prop :=
  ∀ n, P13848420829034848870.a n = (A026549 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13848420829034848870.correct : P13848420829034848870.Spec := by
  sequence_tactic Tactics.offset_window_closers [A026549] [A026549.P13848420829034848870.a, A026549.P5486993898927830943.a] []

end A026549

/-! ## A026549.P11526950940412804774

`a(n-2)+lcm(5, a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A026549.P11526950940412804774
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + Nat.lcm 5 (a (n - 2))

end

end A026549.P11526950940412804774

namespace A026549

/-- `a(n-2)+lcm(5, a(n-2))` -/
def P11526950940412804774.Spec : Prop :=
  ∀ n, (P11526950940412804774.a n : ℤ) = A026549 n

end A026549

/-! ## A026549.P650999471450804557

`record[A100851(n)]`
-/

namespace A026549.P650999471450804557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100851 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026549.P650999471450804557

namespace A026549

/-- `record[A100851(n)]` -/
def P650999471450804557.Spec : Prop :=
  ∀ n, P650999471450804557.a n = A026549 n

end A026549

/-! ## A026549.P17002805623948942284

`∏[A158478(n+1)]`
-/

namespace A026549.P17002805623948942284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026549.P17002805623948942284

namespace A026549

/-- `∏[A158478(n+1)]` -/
def P17002805623948942284.Spec : Prop :=
  ∀ n, P17002805623948942284.a n = A026549 n

end A026549

/-! ## A026549.P7536892228455441069

`∏[∑[A359738(2*n)]]`
-/

namespace A026549.P7536892228455441069
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359738 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026549.P7536892228455441069

namespace A026549

/-- `∏[∑[A359738(2*n)]]` -/
def P7536892228455441069.Spec : Prop :=
  ∀ n, P7536892228455441069.a n = A026549 n

end A026549

/-! ## A026549.P383838920963370359

`∏[A000705(a(n-1))]` with `a(0)=1`
-/

namespace A026549.P383838920963370359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A000705 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026549.P383838920963370359

namespace A026549

/-- `∏[A000705(a(n-1))]` -/
def P383838920963370359.Spec : Prop :=
  ∀ n, P383838920963370359.a n = A026549 n

end A026549

/-! ## A026549.P11988398702156393699

`∏[A002175(a(n-1))]` with `a(0)=1`
-/

namespace A026549.P11988398702156393699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A002175 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026549.P11988398702156393699

namespace A026549

/-- `∏[A002175(a(n-1))]` -/
def P11988398702156393699.Spec : Prop :=
  ∀ n, P11988398702156393699.a n = A026549 n

end A026549

/-! ## A026549.P5904781687633286324

`∏[A003589(a(n-1))]` with `a(0)=1`
-/

namespace A026549.P5904781687633286324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A003589 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026549.P5904781687633286324

namespace A026549

/-- `∏[A003589(a(n-1))]` -/
def P5904781687633286324.Spec : Prop :=
  ∀ n, P5904781687633286324.a n = A026549 n

end A026549

/-! ## A026549.P16694358956171026104

`∏[A004596(a(n-1))]` with `a(0)=1`
-/

namespace A026549.P16694358956171026104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A004596 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026549.P16694358956171026104

namespace A026549

/-- `∏[A004596(a(n-1))]` -/
def P16694358956171026104.Spec : Prop :=
  ∀ n, P16694358956171026104.a n = A026549 n

end A026549

/-! ## A026549.P18365613634512019270

`∏[A006047(a(n-1))]` with `a(0)=1`
-/

namespace A026549.P18365613634512019270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A006047 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026549.P18365613634512019270

namespace A026549

/-- `∏[A006047(a(n-1))]` -/
def P18365613634512019270.Spec : Prop :=
  ∀ n, P18365613634512019270.a n = A026549 n

end A026549

/-!
# A026550: a(n) = Sum_{i=0..n} Sum_{j=0..i} T(i,j), T given by A026536.

The programs for A026550, there is no canonical definition to state claims against.
-/

/-! ## A026550.P4769885023033090523

`∑[A026548(n)]`
-/

namespace A026550.P4769885023033090523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026548 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026550.P4769885023033090523

/-! ## A026550.P3438054283965520798

`A026548(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A026550.P3438054283965520798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A026548 n + a (A023443 n).toNat

end

end A026550.P3438054283965520798

/-! ## A026550.P15882501899969083210

`∑[(A026549(n)+A026537(n))/2]`
-/

namespace A026550.P15882501899969083210
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026549 n + A026537 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026550.P15882501899969083210

/-! ## A026550.P9929419467191528439

`A026531(n)+A026566(n)-A026533(n)`
-/

namespace A026550.P9929419467191528439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026531 n + (A026566 n - A026533 n)

end

end A026550.P9929419467191528439

/-!
# A026551: Expansion of 3*(1+2*x-2*x^2)/((1-x)*(1-6*x^2)).

The programs for A026551, the canonical program `A026551.P5913624096478906761` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026551 has offset 0).

The definition of A026551 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((3+6x-6x^2)/(1-x-6x^2+6x^3))` (program `A026551.P5913624096478906761`, by `A026551.P5913624096478906761.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A026551.P5913624096478906761

`ogf((3+6x-6x^2)/(1-x-6x^2+6x^3))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A026551

/-- `ogf((3+6x-6x^2)/(1-x-6x^2+6x^3))` -/
def P5913624096478906761.Spec : Prop :=
  ∀ n, P5913624096478906761.a n = A026551 n

theorem P5913624096478906761.correct : P5913624096478906761.Spec := by
  intro n
  simp only [A026551]

end A026551

/-! ## A026551.P7487970766085755038

`record[3+6*T(n-1,k)]` with `a(0)=3, a(1)=1`
-/

namespace A026551.P7487970766085755038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 1] fun n f1 =>
  3 + 6 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026551.P7487970766085755038

namespace A026551

/-- `record[3+6*T(n-1,k)]` -/
def P7487970766085755038.Spec : Prop :=
  ∀ n, (P7487970766085755038.a n : ℤ) = A026551 n

end A026551

/-! ## A026551.P2440442608550288286

`1+∑[∏[2+n%2]]`
-/

namespace A026551.P2440442608550288286
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n % 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026551.P2440442608550288286

namespace A026551

/-- `1+∑[∏[2+n%2]]` -/
def P2440442608550288286.Spec : Prop :=
  ∀ n, (P2440442608550288286.a n : ℤ) = A026551 n

end A026551

/-! ## A026551.P11977078664871824735

`∑[∏[4-gcd(2, n)]]+1`
-/

namespace A026551.P11977078664871824735
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - (Nat.gcd 2 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A026551.P11977078664871824735

namespace A026551

/-- `∑[∏[4-gcd(2, n)]]+1` -/
def P11977078664871824735.Spec : Prop :=
  ∀ n, P11977078664871824735.a n = A026551 n

end A026551

/-! ## A026551.P11233838826476970610

`∑[∏[and(1, n)+2]]+1`
-/

namespace A026551.P11233838826476970610
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A026551.P11233838826476970610

namespace A026551

/-- `∑[∏[and(1, n)+2]]+1` -/
def P11233838826476970610.Spec : Prop :=
  ∀ n, (P11233838826476970610.a n : ℤ) = A026551 n

end A026551

/-! ## A026551.P15477735592479221612

`∑[record[6*T(n-1,k-1)]]` with `a(0)=3, a(1)=-1, a(2)=1, a(3)=2`
-/

namespace A026551.P15477735592479221612
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, -1, 1, 2] fun n f2 =>
  6 * SequenceMachineLib.triUpLeft f2 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026551.P15477735592479221612

namespace A026551

/-- `∑[record[6*T(n-1,k-1)]]` -/
def P15477735592479221612.Spec : Prop :=
  ∀ n, P15477735592479221612.a n = A026551 n

end A026551

/-! ## A026551.P12023338851804788062

`∑[ogf((3+6x-6x^2)/(1-6x^2))]`
-/

namespace A026551.P12023338851804788062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 6, -6] [1, 0, -6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026551.P12023338851804788062

namespace A026551

/-- `∑[ogf((3+6x-6x^2)/(1-6x^2))]` -/
def P12023338851804788062.Spec : Prop :=
  ∀ n, P12023338851804788062.a n = A026551 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12023338851804788062.correct : P12023338851804788062.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026551, Nat.add_sub_cancel, A026551.P12023338851804788062.f1, A026551.P12023338851804788062.a, A026551.P5913624096478906761.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [3, 6, -6] [1, -1, -6, 6] [1] [1, -1, -6, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [3, 6, -6] [1, 0, -6] [1] [1, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A026551

/-! ## A026551.P16002301553157029090

`6*a(n-2)+3` with `a(0)=3, a(1)=9`
-/

namespace A026551.P16002301553157029090
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 9] fun n a =>
  6 * a (n - 2) + 3

end

end A026551.P16002301553157029090

namespace A026551

/-- `6*a(n-2)+3` -/
def P16002301553157029090.Spec : Prop :=
  ∀ n, (P16002301553157029090.a n : ℤ) = A026551 n

/-- Found by the tactic `generating_function`. -/
theorem P16002301553157029090.correct : P16002301553157029090.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026551, Nat.add_sub_cancel, A026551.P16002301553157029090.a, A026551.P5913624096478906761.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026551

/-! ## A026551.P15509281176001002705

`∑[6*a(n-2)]` with `a(0)=3, a(1)=6, a(2)=12`
-/

namespace A026551.P15509281176001002705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 6, 12] fun n f1 =>
  6 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026551.P15509281176001002705

namespace A026551

/-- `∑[6*a(n-2)]` -/
def P15509281176001002705.Spec : Prop :=
  ∀ n, (P15509281176001002705.a n : ℤ) = A026551 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15509281176001002705.correct : P15509281176001002705.Spec := by
  sequence_tactic Tactics.keepers_merged [A026551] [A026551.P15509281176001002705.f1, A026551.P15509281176001002705.a, A026551.P5913624096478906761.a] []

end A026551

/-! ## A026551.P4290717645512366139

`∑[∏[char[2*n+1]+2]]+1`
-/

namespace A026551.P4290717645512366139
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f3 j = n then 1 else 0) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A026551.P4290717645512366139

namespace A026551

/-- `∑[∏[char[2*n+1]+2]]+1` -/
def P4290717645512366139.Spec : Prop :=
  ∀ n, (P4290717645512366139.a n : ℤ) = A026551 n

end A026551

/-! ## A026551.P14219830179424735366

`(A026534(n+3)-1)/3`
-/

namespace A026551.P14219830179424735366
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026534 (n + 3) - 1 : ℚ) / 3

end

end A026551.P14219830179424735366

namespace A026551

/-- `(A026534(n+3)-1)/3` -/
def P14219830179424735366.Spec : Prop :=
  ∀ n, P14219830179424735366.a n = (A026551 n : ℚ)

end A026551

/-! ## A026551.P10094796993977139739

`ceil((∑[2*∏[A010693(n)]]+1)/2)`
-/

namespace A026551.P10094796993977139739
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010693 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∏ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 2⌉

end

end A026551.P10094796993977139739

namespace A026551

/-- `ceil((∑[2*∏[A010693(n)]]+1)/2)` -/
def P10094796993977139739.Spec : Prop :=
  ∀ n, P10094796993977139739.a n = A026551 n

end A026551

/-! ## A026551.P7457035133554099812

`∑[A026565(2*n+1)/A026565(n)]`
-/

namespace A026551.P7457035133554099812
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026565 (2 * n + 1) : ℚ) / (A026565 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026551.P7457035133554099812

namespace A026551

/-- `∑[A026565(2*n+1)/A026565(n)]` -/
def P7457035133554099812.Spec : Prop :=
  ∀ n, P7457035133554099812.a n = (A026551 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P7457035133554099812.correct : P7457035133554099812.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A026551] [A026551.P7457035133554099812.f1, A026551.P7457035133554099812.a, A026551.P5913624096478906761.a] [A026565, A026565.P9861676584698251468.a]

end A026551

/-!
# A026552: Irregular triangular array T read by rows: T(n, 0) = T(n, 2*n) = 1, T(n, 1) = T(n, 2*n-1) = floor(n/2 + 1), for even n >= 2, T(n, k) = T(n-1, k-2) + T(n-1, k-1) + T(n-1, k), otherwise T(n, k) = T(n-1, k-2) + T(n-1, k).

The programs for A026552, there is no canonical definition to state claims against.
-/

/-! ## A026552.P5945808322673549019

`A117707(∑{d}[A247644(n+1), #])`
-/

namespace A026552.P5945808322673549019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247644 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A026552.P5945808322673549019

/-! ## A026552.P3921223297710755034

`A086833(A161127(n+1)+1)`
-/

namespace A026552.P3921223297710755034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086833 (A161127 (n + 1) + 1).toNat

end

end A026552.P3921223297710755034

/-! ## A026552.P16057222111938351470

`A007828(A306234(n+1))+1`
-/

namespace A026552.P16057222111938351470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007828 (A306234 (n + 1)).toNat + 1

end

end A026552.P16057222111938351470

/-! ## A026552.P16639919373615655901

`A234287(2*A306234(n+1))`
-/

namespace A026552.P16639919373615655901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234287 (2 * A306234 (n + 1)).toNat

end

end A026552.P16639919373615655901

/-! ## A026552.P4306110407593486341

`∑{#}[A059317(n), A151905(A285867(#))]`
-/

namespace A026552.P4306110407593486341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059317 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A151905 (A285867 k).toNat

end

end A026552.P4306110407593486341

/-!
# A026553: a(n) = T(n,n), T given by A026552. Also a(n) is the number of integer strings s(0),...,s(n) counted by T, such that s(n)=0.

The programs for A026553, there is no canonical definition to state claims against.
-/

/-! ## A026553.P16870197137267243288

`2*A026564(n)-A026565(n)`
-/

namespace A026553.P16870197137267243288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026564 n - A026565 n

end

end A026553.P16870197137267243288

/-! ## A026553.P14233814043402693312

`A026552(∑[2*n])`
-/

namespace A026553.P14233814043402693312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A026553.P14233814043402693312

/-!
# A026554: a(n) = T(n,n-1), T given by A026552. Also a(n) is the number of integer strings s(0),...,s(n) counted by T, such that s(n)=1.

The programs for A026554, there is no canonical definition to state claims against.
-/

/-! ## A026554.P1965633858698937301

`A026520(n+2)/2`
-/

namespace A026554.P1965633858698937301
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026520 (n + 2) : ℚ) / 2

end

end A026554.P1965633858698937301

/-! ## A026554.P6060105066907993105

`record[A026520(n)/A040000(n)]`
-/

namespace A026554.P6060105066907993105
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026520 n : ℚ) / (A040000 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026554.P6060105066907993105

/-! ## A026554.P4038637407103116075

`record[A026520(n)/gcd(2, A026537(n))]`
-/

namespace A026554.P4038637407103116075
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026520 n : ℚ) / (Int.gcd 2 (A026537 n) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026554.P4038637407103116075

/-! ## A026554.P453145380338109218

`record[A026520(n)/A020639(A004277(n))]`
-/

namespace A026554.P453145380338109218
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026520 n : ℚ) / (A020639 (A004277 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026554.P453145380338109218

/-! ## A026554.P2441407598545648688

`A026531(n+2)-A026565(n+1)`
-/

namespace A026554.P2441407598545648688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026531 (n + 2) - A026565 (n + 1)

end

end A026554.P2441407598545648688

/-! ## A026554.P12585153614884236264

`A026552((1+n)²+n)`
-/

namespace A026554.P12585153614884236264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 ((1 + n) ^ 2 + n)

end

end A026554.P12585153614884236264

/-! ## A026554.P16262027509166486700

`record[A026552(floor((n/2*n+2)/2))]`
-/

namespace A026554.P16262027509166486700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 ⌊((n : ℚ) / 2 * (n : ℚ) + 2) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026554.P16262027509166486700

/-! ## A026554.P6244243834350520078

`record[A026552(2*n+1)/A013609(n)]`
-/

namespace A026554.P6244243834350520078
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026552 (2 * n + 1) : ℚ) / (A013609 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026554.P6244243834350520078

/-! ## A026554.P18111940912167918552

`record[A026552(2*n+1)/A140303(n)]`
-/

namespace A026554.P18111940912167918552
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026552 (2 * n + 1) : ℚ) / (A140303 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026554.P18111940912167918552

/-! ## A026554.P15797017904003400788

`record[gcd(A026552(2*n+1), A297328(n))]`
-/

namespace A026554.P15797017904003400788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026552 (2 * n + 1)) (A297328 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026554.P15797017904003400788

/-! ## A026554.P3279522308984951642

`record[A026552(2*n+1)/A286159(n+2)]`
-/

namespace A026554.P3279522308984951642
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026552 (2 * n + 1) : ℚ) / (A286159 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026554.P3279522308984951642

/-!
# A026555: a(n) = T(n, n-2), T given by A026552. Also a(n) = number of integer strings s(0), ..., s(n) counted by T, such that s(n) = 2.

The programs for A026555, there is no canonical definition to state claims against.
-/

/-! ## A026555.P15357128737319681277

`A026552(∑[2*(2+n)])`
-/

namespace A026555.P15357128737319681277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A026555.P15357128737319681277

/-! ## A026555.P3343528820113064949

`record[A026552(A144873(n))]`
-/

namespace A026555.P3343528820113064949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 (A144873 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026555.P3343528820113064949

/-! ## A026555.P16422179942080876110

`record[A026552(A014616(1+n))]`
-/

namespace A026555.P16422179942080876110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 (A014616 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026555.P16422179942080876110

/-! ## A026555.P4178204590307221990

`record[A026552(n+1+A400197(n))]`
-/

namespace A026555.P4178204590307221990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 ((n + 1 : ℤ) + A400197 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026555.P4178204590307221990

/-! ## A026555.P6530161631198630449

`record[A026552(2*n)/A140303(n)]`
-/

namespace A026555.P6530161631198630449
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026552 (2 * n) : ℚ) / (A140303 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026555.P6530161631198630449

/-! ## A026555.P1956257070862633604

`record[gcd(A026552(2*n), A297328(n))]`
-/

namespace A026555.P1956257070862633604
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026552 (2 * n)) (A297328 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026555.P1956257070862633604

/-! ## A026555.P4252480770552816925

`record[A026552(2*n)/A013609(n+1)]`
-/

namespace A026555.P4252480770552816925
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026552 (2 * n) : ℚ) / (A013609 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026555.P4252480770552816925

/-! ## A026555.P7861827914640845117

`record[A026552(2*n)/A286159(n+2)]`
-/

namespace A026555.P7861827914640845117
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026552 (2 * n) : ℚ) / (A286159 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026555.P7861827914640845117

/-!
# A026556: a(n) = T(n, n-3), T given by A026552. Also a(n) = number of integer strings s(0), ..., s(n) counted by T, such that s(n) = 3.

The programs for A026556, there is no canonical definition to state claims against.
-/

/-! ## A026556.P16208599323167150479

`A026552((3+n)²+n)`
-/

namespace A026556.P16208599323167150479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 ((3 + n) ^ 2 + n)

end

end A026556.P16208599323167150479

/-! ## A026556.P16767883243570395778

`record[A026552(comp[2*(n+1)])/A140303(n)]`
-/

namespace A026556.P16767883243570395778
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026552 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n) : ℚ) / (A140303 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026556.P16767883243570395778

/-! ## A026556.P174499620135905652

`record[A026552(A014681(n+1)+A008642(2*n))]`
-/

namespace A026556.P174499620135905652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 (A014681 (n + 1) + A008642 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026556.P174499620135905652

/-!
# A026557: a(n) = T(n, n-4), T given by A026552. Also a(n) = number of integer strings s(0),...,s(n) counted by T, such that s(n)=4.

The programs for A026557, there is no canonical definition to state claims against.
-/

/-! ## A026557.P408158809266006300

`A026552((4+n)²+n)`
-/

namespace A026557.P408158809266006300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 ((4 + n) ^ 2 + n)

end

end A026557.P408158809266006300

/-! ## A026557.P7220784149544883980

`record[A026552(2*(∑[n]+2))]`
-/

namespace A026557.P7220784149544883980
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 (2 * (∑ j ∈ Finset.range (n + 1), f2 j + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026557.P7220784149544883980

/-!
# A026558: a(n) = T(2*n, n), where T is given by A026552.

The programs for A026558, there is no canonical definition to state claims against.
-/

/-! ## A026558.P18366908083570090403

`A026563(2*n)`
-/

namespace A026558.P18366908083570090403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026563 (2 * n)

end

end A026558.P18366908083570090403

/-! ## A026558.P12567409594396376032

`record[A026563(and(n+1, n))]`
-/

namespace A026558.P12567409594396376032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026563 (Nat.land (n + 1) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026558.P12567409594396376032

/-! ## A026558.P10379830709665796842

`record[A026563(lcm(2, n)/2+1)]`
-/

namespace A026558.P10379830709665796842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026563 (SequenceMachineLib.roundAway ((Nat.lcm 2 n : ℚ) / 2 + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026558.P10379830709665796842

/-! ## A026558.P10136196958479253466

`record[A026563(n^((1+n)%2))]`
-/

namespace A026558.P10136196958479253466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026563 (n ^ ((1 + n) % 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026558.P10136196958479253466

/-! ## A026558.P16869443561709169074

`record[A026563(n)/xor(n, n+1)]`
-/

namespace A026558.P16869443561709169074
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026563 n : ℚ) / (Nat.xor n (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026558.P16869443561709169074

/-! ## A026558.P3325724563261159419

`record[A026563(A014681(n))]`
-/

namespace A026558.P3325724563261159419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026563 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026558.P3325724563261159419

/-! ## A026558.P15510308645018020125

`record[A026563(A131380(n))]`
-/

namespace A026558.P15510308645018020125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026563 (A131380 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026558.P15510308645018020125

/-! ## A026558.P7207775925975267136

`record[A026563(A026741(n)+1)]`
-/

namespace A026558.P7207775925975267136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026563 (A026741 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026558.P7207775925975267136

/-! ## A026558.P17372124735008799070

`record[A026563(A022998(n)-n)]`
-/

namespace A026558.P17372124735008799070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026563 (A022998 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026558.P17372124735008799070

/-! ## A026558.P11599864412907549069

`record[A026563(A000265(n+1)-1)]`
-/

namespace A026558.P11599864412907549069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026563 (A000265 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026558.P11599864412907549069

/-! ## A026558.P5560311933629342336

`record[A026563(n)/A006519(n+1)]`
-/

namespace A026558.P5560311933629342336
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026563 n : ℚ) / (A006519 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026558.P5560311933629342336

/-! ## A026558.P7120529273540430377

`record[A026563(A158405(n+1)-1)]`
-/

namespace A026558.P7120529273540430377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026563 (A158405 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026558.P7120529273540430377

/-!
# A026559: a(n) = T(2*n, n-1), where T is given by A026552.

The programs for A026559, there is no canonical definition to state claims against.
-/

/-! ## A026559.P5777248702327974199

`A026552((2*(n+1))²+n)`
-/

namespace A026559.P5777248702327974199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 ((2 * (n + 1)) ^ 2 + n)

end

end A026559.P5777248702327974199

/-! ## A026559.P17889107289970089063

`record[A026552(A308217(n))]`
-/

namespace A026559.P17889107289970089063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 (A308217 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026559.P17889107289970089063

/-! ## A026559.P12845388151486952138

`record[A026552(A142717(n+1)+A008619(n))]`
-/

namespace A026559.P12845388151486952138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 (A142717 (n + 1) + A008619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026559.P12845388151486952138

/-!
# A026560: a(n) = T(2*n, n-2), where T is given by A026552.

The programs for A026560, there is no canonical definition to state claims against.
-/

/-! ## A026560.P9000290036257413974

`A026552((2*(n+2))²+n)`
-/

namespace A026560.P9000290036257413974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 ((2 * (n + 2)) ^ 2 + n)

end

end A026560.P9000290036257413974

/-! ## A026560.P4138678511809569254

`record[A026552(A308217(n)+1)]`
-/

namespace A026560.P4138678511809569254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 (A308217 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026560.P4138678511809569254

/-!
# A026561: Expansion of 1/((1-2x)(1-6x)(1-8x)(1-9x)).

The programs for A026561, the canonical program `A026561.P547401526926660392` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026561 has offset 0).

The definition of A026561 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+220x^2-780x^3+864x^4))` (program `A026561.P547401526926660392`, by `A026561.P547401526926660392.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A026561.P547401526926660392

`ogf(1/(1-25x+220x^2-780x^3+864x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A026561

/-- `ogf(1/(1-25x+220x^2-780x^3+864x^4))` -/
def P547401526926660392.Spec : Prop :=
  ∀ n, P547401526926660392.a n = A026561 n

theorem P547401526926660392.correct : P547401526926660392.Spec := by
  intro n
  simp only [A026561]

end A026561

/-! ## A026561.P15216908254015800815

`A020579(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A026561.P15216908254015800815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020579 n + 2 * a (n - 1)

end

end A026561.P15216908254015800815

namespace A026561

/-- `A020579(n)+2*a(n-1)` -/
def P15216908254015800815.Spec : Prop :=
  ∀ n, P15216908254015800815.a n = A026561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15216908254015800815.correct : P15216908254015800815.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026561] [A026561.P15216908254015800815.a, A026561.P547401526926660392.a] [A020579, A020579.P4202147418402487725.a]

end A026561

/-! ## A026561.P796135851724444473

`A016316(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A026561.P796135851724444473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016316 n + 6 * a (n - 1)

end

end A026561.P796135851724444473

namespace A026561

/-- `A016316(n)+6*a(n-1)` -/
def P796135851724444473.Spec : Prop :=
  ∀ n, P796135851724444473.a n = A026561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P796135851724444473.correct : P796135851724444473.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026561] [A026561.P796135851724444473.a, A026561.P547401526926660392.a] [A016316, A016316.P11305439540744214303.a]

end A026561

/-! ## A026561.P15321915399918972261

`Δ[A021194(n)-A021184(n)]`
-/

namespace A026561.P15321915399918972261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021194 n - A021184 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026561.P15321915399918972261

namespace A026561

/-- `Δ[A021194(n)-A021184(n)]` -/
def P15321915399918972261.Spec : Prop :=
  ∀ n, P15321915399918972261.a n = A026561 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15321915399918972261.correct : P15321915399918972261.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026561, Nat.add_sub_cancel, A026561.P15321915399918972261.f1, A026561.P15321915399918972261.a, A026561.P547401526926660392.a, A021184, A021184.P17717853491178020863.a, A021194, A021194.P16034336651775927824.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 220, -780, 864] [1, -17, 92, -172, 96] [1, -42, 737, -6992, 38760, -126688, 234768, -223488, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -18, 101, -192, 108] [1, -24, 204, -704, 768] [1, -42, 737, -6992, 38760, -126688, 234768, -223488, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -17, 92, -172, 96] [1, -25, 220, -780, 864] [1, -42, 737, -6992, 38760, -126688, 234768, -223488, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 101, -192, 108] [1, -24, 204, -704, 768] [1, -42, 737, -6992, 38760, -126688, 234768, -223488, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 92, -172, 96] [1, -25, 220, -780, 864] [1, -42, 737, -6992, 38760, -126688, 234768, -223488, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A026561

/-! ## A026561.P1399154404959823945

`2*A025948(n)-A025938(n)`
-/

namespace A026561.P1399154404959823945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025948 n - A025938 n

end

end A026561.P1399154404959823945

namespace A026561

/-- `2*A025948(n)-A025938(n)` -/
def P1399154404959823945.Spec : Prop :=
  ∀ n, P1399154404959823945.a n = A026561 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1399154404959823945.correct : P1399154404959823945.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026561, Nat.add_sub_cancel, A026561.P1399154404959823945.a, A026561.P547401526926660392.a, A025938, A025938.P1078947030807843564.a, A025948, A025948.P8675465775709391496.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 220, -780, 864] [1, -19, 124, -324, 288] [1, -44, 819, -8384, 51352, -191616, 423216, -504576, 248832] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 163, -462, 432] [1, -22, 172, -552, 576] [1, -44, 819, -8384, 51352, -191616, 423216, -504576, 248832] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 124, -324, 288] [1, -25, 220, -780, 864] [1, -44, 819, -8384, 51352, -191616, 423216, -504576, 248832] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A026561

/-! ## A026561.P14384840767565311339

`2*A025976(n)-A025967(n)`
-/

namespace A026561.P14384840767565311339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025976 n - A025967 n

end

end A026561.P14384840767565311339

namespace A026561

/-- `2*A025976(n)-A025967(n)` -/
def P14384840767565311339.Spec : Prop :=
  ∀ n, P14384840767565311339.a n = A026561 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14384840767565311339.correct : P14384840767565311339.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026561, Nat.add_sub_cancel, A026561.P14384840767565311339.a, A026561.P547401526926660392.a, A025967, A025967.P18256091866271679677.a, A025976, A025976.P16845304846366393094.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 220, -780, 864] [1, -21, 152, -444, 432] [1, -46, 897, -9644, 62216, -245184, 572688, -720576, 373248] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 182, -568, 576] [1, -23, 186, -612, 648] [1, -46, 897, -9644, 62216, -245184, 572688, -720576, 373248] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 152, -444, 432] [1, -25, 220, -780, 864] [1, -46, 897, -9644, 62216, -245184, 572688, -720576, 373248] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A026561

/-! ## A026561.P6535819113122792242

`A016306(n+1)-A016305(n+1)`
-/

namespace A026561.P6535819113122792242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016306 (n + 1) - A016305 (n + 1)

end

end A026561.P6535819113122792242

namespace A026561

/-- `A016306(n+1)-A016305(n+1)` -/
def P6535819113122792242.Spec : Prop :=
  ∀ n, P6535819113122792242.a n = A026561 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6535819113122792242.correct : P6535819113122792242.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026561, Nat.add_sub_cancel, A026561.P6535819113122792242.a, A026561.P547401526926660392.a, A016305, A016305.P3694826121651103929.a, A016306, A016306.P14595320327137861710.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -25, 220, -780, 864] [1] [1, -25, 220, -780, 864] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -17, 84, -108] [1, -8] [1, -25, 220, -780, 864] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -16, 76, -96] [1, -9] [1, -25, 220, -780, 864] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A026561

/-! ## A026561.P18124510177984756699

`A025948(n)+A028080(n)-A025952(n)`
-/

namespace A026561.P18124510177984756699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025948 n + (A028080 n - A025952 n)

end

end A026561.P18124510177984756699

namespace A026561

/-- `A025948(n)+A028080(n)-A025952(n)` -/
def P18124510177984756699.Spec : Prop :=
  ∀ n, P18124510177984756699.a n = A026561 n

end A026561

/-!
# A026562: Expansion of 1/((1-2*x)*(1-6*x)*(1-8*x)*(1-10*x)).

The programs for A026562, the canonical program `A026562.P11417507066149240086` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026562 has offset 0).

The definition of A026562 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+236x^2-856x^3+960x^4))` (program `A026562.P11417507066149240086`, by `A026562.P11417507066149240086.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A026562.P11417507066149240086

`ogf(1/(1-26x+236x^2-856x^3+960x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A026562

/-- `ogf(1/(1-26x+236x^2-856x^3+960x^4))` -/
def P11417507066149240086.Spec : Prop :=
  ∀ n, P11417507066149240086.a n = A026562 n

theorem P11417507066149240086.correct : P11417507066149240086.Spec := by
  intro n
  simp only [A026562]

end A026562

/-! ## A026562.P5140227166962634131

`2^n*A021344(n)`
-/

namespace A026562.P5140227166962634131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A021344 n

end

end A026562.P5140227166962634131

namespace A026562

/-- `2^n*A021344(n)` -/
def P5140227166962634131.Spec : Prop :=
  ∀ n, P5140227166962634131.a n = A026562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5140227166962634131.correct : P5140227166962634131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026562] [A026562.P5140227166962634131.a, A026562.P11417507066149240086.a] [A021344, A021344.P500651923286587914.a]

end A026562

/-! ## A026562.P437269452275973329

`2^n*∑[A016753(n)]`
-/

namespace A026562.P437269452275973329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016753 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A026562.P437269452275973329

namespace A026562

/-- `2^n*∑[A016753(n)]` -/
def P437269452275973329.Spec : Prop :=
  ∀ n, P437269452275973329.a n = A026562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P437269452275973329.correct : P437269452275973329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026562] [A026562.P437269452275973329.f1, A026562.P437269452275973329.a, A026562.P11417507066149240086.a] [A016753, A016753.P4778269406227184547.a]

end A026562

/-! ## A026562.P5215874093788508681

`A020584(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A026562.P5215874093788508681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020584 n + 2 * a (n - 1)

end

end A026562.P5215874093788508681

namespace A026562

/-- `A020584(n)+2*a(n-1)` -/
def P5215874093788508681.Spec : Prop :=
  ∀ n, P5215874093788508681.a n = A026562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5215874093788508681.correct : P5215874093788508681.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026562] [A026562.P5215874093788508681.a, A026562.P11417507066149240086.a] [A020584, A020584.P7170469604239023309.a]

end A026562

/-! ## A026562.P17551196515426884680

`∑[A016753(n)]*A000079(n)`
-/

namespace A026562.P17551196515426884680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016753 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A026562.P17551196515426884680

namespace A026562

/-- `∑[A016753(n)]*A000079(n)` -/
def P17551196515426884680.Spec : Prop :=
  ∀ n, P17551196515426884680.a n = A026562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17551196515426884680.correct : P17551196515426884680.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026562] [A026562.P17551196515426884680.f1, A026562.P17551196515426884680.a, A026562.P11417507066149240086.a] [A000079, A000079.P10855139691139572931.a, A016753, A016753.P4778269406227184547.a]

end A026562

/-! ## A026562.P10747834518269127346

`∑[A016753(n)]*A016116(2*n)`
-/

namespace A026562.P10747834518269127346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016753 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A016116 (2 * n)

end

end A026562.P10747834518269127346

namespace A026562

/-- `∑[A016753(n)]*A016116(2*n)` -/
def P10747834518269127346.Spec : Prop :=
  ∀ n, P10747834518269127346.a n = A026562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10747834518269127346.correct : P10747834518269127346.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026562] [A026562.P10747834518269127346.f1, A026562.P10747834518269127346.a, A026562.P11417507066149240086.a] [A016116, A016116.P661627231399665482.a, A016753, A016753.P4778269406227184547.a]

end A026562

/-! ## A026562.P16253404540181930913

`∑[A245019(n+2)/2]*A000079(n)`
-/

namespace A026562.P16253404540181930913
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A245019 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000079 n : ℚ)

end

end A026562.P16253404540181930913

namespace A026562

/-- `∑[A245019(n+2)/2]*A000079(n)` -/
def P16253404540181930913.Spec : Prop :=
  ∀ n, P16253404540181930913.a n = (A026562 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16253404540181930913.correct : P16253404540181930913.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026562] [A026562.P16253404540181930913.f1, A026562.P16253404540181930913.a, A026562.P11417507066149240086.a] [A000079, A000079.P10855139691139572931.a, A245019, A245019.P16773901950714333175.a]

end A026562

/-! ## A026562.P4423746533939054124

`∑[A005059(n+2)-A005061(n+2)]*A000079(n)`
-/

namespace A026562.P4423746533939054124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005059 (n + 2) - A005061 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A026562.P4423746533939054124

namespace A026562

/-- `∑[A005059(n+2)-A005061(n+2)]*A000079(n)` -/
def P4423746533939054124.Spec : Prop :=
  ∀ n, P4423746533939054124.a n = A026562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4423746533939054124.correct : P4423746533939054124.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026562] [A026562.P4423746533939054124.f1, A026562.P4423746533939054124.a, A026562.P11417507066149240086.a] [A000079, A000079.P10855139691139572931.a, A005059, A005059.P6285211703840618083.a, A005061, A005061.P16496871994776631977.a]

end A026562

/-!
# A026563: a(n) = T(n, floor(n/2)), where T is given by A026552.

The programs for A026563, there is no canonical definition to state claims against.
-/

/-! ## A026563.P4901037857709770593

`A026552(A035608(n))`
-/

namespace A026563.P4901037857709770593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026552 (A035608 n).toNat

end

end A026563.P4901037857709770593

/-!
# A026564: a(n) = Sum_{j=0..n} T(n, j), where T is given by A026552.

The programs for A026564, there is no canonical definition to state claims against.
-/

/-! ## A026564.P7564470205424064918

`(A026565(n)+A026553(n))/2`
-/

namespace A026564.P7564470205424064918
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026565 n + A026553 n : ℚ) / 2

end

end A026564.P7564470205424064918

/-! ## A026564.P2931309351155018653

`A014682(A026565(n)+A026553(n))`
-/

namespace A026564.P2931309351155018653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A026565 n + A026553 n).toNat

end

end A026564.P2931309351155018653

/-!
# A026565: a(n) = 6*a(n-2), starting with 1, 3, 9.

The programs for A026565, the canonical program `A026565.P9861676584698251468` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026565 has offset 0).

The definition of A026565 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-2)` (program `A026565.P9861676584698251468`, by `A026565.P9861676584698251468.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A026565.P11820779184110041538

`ogf((1+3x+3x^2)/(1-6x^2))`
-/

namespace A026565.P11820779184110041538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 3] [1, 0, -6] n

end

end A026565.P11820779184110041538

namespace A026565

/-- `ogf((1+3x+3x^2)/(1-6x^2))` -/
def P11820779184110041538.Spec : Prop :=
  ∀ n, P11820779184110041538.a n = A026565 n

/-- Found by the tactic `generating_function`. -/
theorem P11820779184110041538.correct : P11820779184110041538.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026565, Nat.add_sub_cancel, A026565.P11820779184110041538.a, A026565.P9861676584698251468.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026565

/-! ## A026565.P9861676584698251468

`6*a(n-2)` with `a(0)=1, a(1)=3, a(2)=9`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A026565

/-- `6*a(n-2)` -/
def P9861676584698251468.Spec : Prop :=
  ∀ n, (P9861676584698251468.a n : ℤ) = A026565 n

theorem P9861676584698251468.correct : P9861676584698251468.Spec := by
  intro n
  simp only [A026565]

end A026565

/-! ## A026565.P18254220461714979301

`∏[5-a(n-1)]` with `a(0)=1, a(1)=3, a(2)=3`
-/

namespace A026565.P18254220461714979301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 3] fun n f1 =>
  5 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026565.P18254220461714979301

namespace A026565

/-- `∏[5-a(n-1)]` -/
def P18254220461714979301.Spec : Prop :=
  ∀ n, P18254220461714979301.a n = A026565 n

end A026565

/-! ## A026565.P17543915712945831427

`a(n-2)/(1-5/6)` with `a(0)=1, a(1)=3, a(2)=9`
-/

namespace A026565.P17543915712945831427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3, 9] fun n a =>
  a (n - 2) / (1 - (5 : ℚ) / 6)

end

end A026565.P17543915712945831427

namespace A026565

/-- `a(n-2)/(1-5/6)` -/
def P17543915712945831427.Spec : Prop :=
  ∀ n, P17543915712945831427.a n = (A026565 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17543915712945831427.correct : P17543915712945831427.Spec := by
  sequence_tactic Tactics.offset_window_closers [A026565] [A026565.P17543915712945831427.a, A026565.P9861676584698251468.a] []

end A026565

/-! ## A026565.P7852122815780845243

`a(n-1)+a(n-1)+and(and(1, n)-1, a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A026565.P7852122815780845243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + (a (n - 1) + Int.land ((Nat.land 1 n : ℤ) - 1) (a (n - 1)))

end

end A026565.P7852122815780845243

namespace A026565

/-- `a(n-1)+a(n-1)+and(and(1, n)-1, a(n-1))` -/
def P7852122815780845243.Spec : Prop :=
  ∀ n, P7852122815780845243.a n = A026565 n

end A026565

/-! ## A026565.P2504556980355690910

`A100852(A165157(n))`
-/

namespace A026565.P2504556980355690910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100852 (A165157 n).toNat

end

end A026565.P2504556980355690910

namespace A026565

/-- `A100852(A165157(n))` -/
def P2504556980355690910.Spec : Prop :=
  ∀ n, P2504556980355690910.a n = A026565 n

end A026565

/-! ## A026565.P17003359102022944728

`A056449(n)*A074323(n)`
-/

namespace A026565.P17003359102022944728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056449 n * A074323 n

end

end A026565.P17003359102022944728

namespace A026565

/-- `A056449(n)*A074323(n)` -/
def P17003359102022944728.Spec : Prop :=
  ∀ n, P17003359102022944728.a n = A026565 n

end A026565

/-! ## A026565.P17945490725584816911

`∏[A020639(A267048(n+1))]`
-/

namespace A026565.P17945490725584816911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A267048 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A026565.P17945490725584816911

namespace A026565

/-- `∏[A020639(A267048(n+1))]` -/
def P17945490725584816911.Spec : Prop :=
  ∀ n, P17945490725584816911.a n = A026565 n

end A026565

/-! ## A026565.P18000752665395676179

`2*A026564(n)-A026553(n)`
-/

namespace A026565.P18000752665395676179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026564 n - A026553 n

end

end A026565.P18000752665395676179

namespace A026565

/-- `2*A026564(n)-A026553(n)` -/
def P18000752665395676179.Spec : Prop :=
  ∀ n, P18000752665395676179.a n = A026565 n

end A026565

/-! ## A026565.P11716297082238279672

`floor(A026549(n)+A026549(n)/2)`
-/

namespace A026565.P11716297082238279672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A026549 n : ℚ) + (A026549 n : ℚ) / 2⌋

end

end A026565.P11716297082238279672

namespace A026565

/-- `floor(A026549(n)+A026549(n)/2)` -/
def P11716297082238279672.Spec : Prop :=
  ∀ n, P11716297082238279672.a n = A026565 n

end A026565

/-! ## A026565.P9060308802708288981

`A029744(2*n+1)/A029744(n+2)*A038754(n+1)`
-/

namespace A026565.P9060308802708288981
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029744 (2 * n + 1) : ℚ) / (A029744 (n + 2) : ℚ) * (A038754 (n + 1) : ℚ)

end

end A026565.P9060308802708288981

namespace A026565

/-- `A029744(2*n+1)/A029744(n+2)*A038754(n+1)` -/
def P9060308802708288981.Spec : Prop :=
  ∀ n, P9060308802708288981.a n = (A026565 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9060308802708288981.correct : P9060308802708288981.Spec := by
  sequence_tactic Tactics.window7_closers_references [A026565] [A026565.P9060308802708288981.a, A026565.P9861676584698251468.a] [A029744, A029744.P1115822501332250061.a, A038754, A038754.P7116722868587840909.a]

end A026565

/-! ## A026565.P12684355749277844619

`floor(A026532(n+2)/2)`
-/

namespace A026565.P12684355749277844619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A026532 (n + 2) : ℚ) / 2⌋

end

end A026565.P12684355749277844619

namespace A026565

/-- `floor(A026532(n+2)/2)` -/
def P12684355749277844619.Spec : Prop :=
  ∀ n, P12684355749277844619.a n = A026565 n

end A026565

/-! ## A026565.P3363700132882813820

`floor(∏[A020639(3*(n+1))]/2)`
-/

namespace A026565.P3363700132882813820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2⌋

end

end A026565.P3363700132882813820

namespace A026565

/-- `floor(∏[A020639(3*(n+1))]/2)` -/
def P3363700132882813820.Spec : Prop :=
  ∀ n, P3363700132882813820.a n = A026565 n

end A026565

/-! ## A026565.P3944070168819781042

`A026532(n+2)/(A049084(2*(n+1))+2)`
-/

namespace A026565.P3944070168819781042
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026532 (n + 2) : ℚ) / (A049084 (2 * (n + 1)) + 2 : ℚ)

end

end A026565.P3944070168819781042

namespace A026565

/-- `A026532(n+2)/(A049084(2*(n+1))+2)` -/
def P3944070168819781042.Spec : Prop :=
  ∀ n, P3944070168819781042.a n = (A026565 n : ℚ)

end A026565

/-! ## A026565.P5139935444197213161

`A027276(n)/(n+1)`
-/

namespace A026565.P5139935444197213161
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027276 n : ℚ) / (n + 1 : ℚ)

end

end A026565.P5139935444197213161

namespace A026565

/-- `A027276(n)/(n+1)` -/
def P5139935444197213161.Spec : Prop :=
  ∀ n, P5139935444197213161.a n = (A026565 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5139935444197213161.correct : P5139935444197213161.Spec := by
  intro n
  simp only [A026565, Nat.add_sub_cancel, A026565.P5139935444197213161.a, A026565.P9861676584698251468.a, A027276, A027276.P17807976514733924573.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A026565

/-! ## A026565.P3305429296937381984

`A130505(n)/A182522(n)`
-/

namespace A026565.P3305429296937381984
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130505 n : ℚ) / (A182522 n : ℚ)

end

end A026565.P3305429296937381984

namespace A026565

/-- `A130505(n)/A182522(n)` -/
def P3305429296937381984.Spec : Prop :=
  ∀ n, P3305429296937381984.a n = (A026565 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3305429296937381984.correct : P3305429296937381984.Spec := by
  sequence_tactic Tactics.window7_closers_references [A026565] [A026565.P3305429296937381984.a, A026565.P9861676584698251468.a] [A130505, A130505.P10593945286097140961.a, A182522, A182522.P14682687547002529594.a]

end A026565

/-! ## A026565.P15126688873742972908

`A247936(A116940(n))`
-/

namespace A026565.P15126688873742972908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247936 (A116940 n).toNat

end

end A026565.P15126688873742972908

namespace A026565

/-- `A247936(A116940(n))` -/
def P15126688873742972908.Spec : Prop :=
  ∀ n, P15126688873742972908.a n = A026565 n

end A026565

/-! ## A026565.P16044692579830180827

`A155118(A080827(n+2))`
-/

namespace A026565.P16044692579830180827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155118 (A080827 (n + 2)).toNat

end

end A026565.P16044692579830180827

namespace A026565

/-- `A155118(A080827(n+2))` -/
def P16044692579830180827.Spec : Prop :=
  ∀ n, P16044692579830180827.a n = A026565 n

end A026565

/-!
# A026566: a(n) = Sum{T(i,j)}, 0<=j<=i, 0<=i<=n, T given by A026552.

The programs for A026566, there is no canonical definition to state claims against.
-/

/-! ## A026566.P4782810832091260932

`∑[A026564(n)]`
-/

namespace A026566.P4782810832091260932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026564 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026566.P4782810832091260932

/-! ## A026566.P12582914127952041656

`A026564(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A026566.P12582914127952041656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A026564 n + a (A023443 n).toNat

end

end A026566.P12582914127952041656

/-! ## A026566.P16811521733931200924

`∑[(A026565(n)+A026553(n))/2]`
-/

namespace A026566.P16811521733931200924
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026565 n + A026553 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026566.P16811521733931200924

/-! ## A026566.P7165442490395583858

`A026564(n)+a(n-1)-A000007(n)` with `a(0)=1`
-/

namespace A026566.P7165442490395583858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A026564 n + a (n - 1) - A000007 n

end

end A026566.P7165442490395583858

/-! ## A026566.P16250749895328021017

`A026533(n)+A026550(n)-A026531(n)`
-/

namespace A026566.P16250749895328021017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026533 n + (A026550 n - A026531 n)

end

end A026566.P16250749895328021017

/-!
# A026567: a(n) = Sum_{i=0..2*n} Sum_{j=0..i} T(i, j), where T is given by A026552.

The programs for A026567, the canonical program `A026567.P12840231256313437065` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026567 has offset 0).

The definition of A026567 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A026567.P14166477285706214221

`ogf((1+3x+3x^2)/(1-x-6x^2+6x^3))`
-/

namespace A026567.P14166477285706214221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 3] [1, -1, -6, 6] n

end

end A026567.P14166477285706214221

namespace A026567

/-- `ogf((1+3x+3x^2)/(1-x-6x^2+6x^3))` -/
def P14166477285706214221.Spec : Prop :=
  ∀ n, P14166477285706214221.a n = A026567 n

/-- Found by the tactic `generating_function`. -/
theorem P14166477285706214221.correct : P14166477285706214221.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026567, Nat.add_sub_cancel, A026567.P14166477285706214221.a, A026567.P12840231256313437065.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026567

/-! ## A026567.P12840231256313437065

`6*a(n-2)+7` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A026567

/-- `6*a(n-2)+7` -/
def P12840231256313437065.Spec : Prop :=
  ∀ n, (P12840231256313437065.a n : ℤ) = A026567 n

theorem P12840231256313437065.correct : P12840231256313437065.Spec := by
  intro n
  simp only [A026567]

end A026567

/-! ## A026567.P11576348550488522502

`∑[ogf((1+3x+3x^2)/(1-6x^2))]`
-/

namespace A026567.P11576348550488522502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 3] [1, 0, -6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026567.P11576348550488522502

namespace A026567

/-- `∑[ogf((1+3x+3x^2)/(1-6x^2))]` -/
def P11576348550488522502.Spec : Prop :=
  ∀ n, P11576348550488522502.a n = A026567 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11576348550488522502.correct : P11576348550488522502.Spec := by
  sequence_tactic Tactics.keepers_merged [A026567] [A026567.P11576348550488522502.f1, A026567.P11576348550488522502.a, A026567.P12840231256313437065.a] []

end A026567

/-! ## A026567.P538043264683205744

`∑[6*a(n-2)]` with `a(0)=1, a(1)=3, a(2)=9`
-/

namespace A026567.P538043264683205744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 9] fun n f1 =>
  6 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026567.P538043264683205744

namespace A026567

/-- `∑[6*a(n-2)]` -/
def P538043264683205744.Spec : Prop :=
  ∀ n, (P538043264683205744.a n : ℤ) = A026567 n

/-- Found by the tactic `keepers_merged`. -/
theorem P538043264683205744.correct : P538043264683205744.Spec := by
  sequence_tactic Tactics.keepers_merged [A026567] [A026567.P538043264683205744.f1, A026567.P538043264683205744.a, A026567.P12840231256313437065.a] []

end A026567

/-! ## A026567.P15409516838961426933

`∑[A026565(n)]`
-/

namespace A026567.P15409516838961426933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026565 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026567.P15409516838961426933

namespace A026567

/-- `∑[A026565(n)]` -/
def P15409516838961426933.Spec : Prop :=
  ∀ n, P15409516838961426933.a n = A026567 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15409516838961426933.correct : P15409516838961426933.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026567] [A026567.P15409516838961426933.f1, A026567.P15409516838961426933.a, A026567.P12840231256313437065.a] [A026565, A026565.P9861676584698251468.a]

end A026567

/-! ## A026567.P13063869911560352089

`∑[A100852(A165157(n))]`
-/

namespace A026567.P13063869911560352089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100852 (A165157 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026567.P13063869911560352089

namespace A026567

/-- `∑[A100852(A165157(n))]` -/
def P13063869911560352089.Spec : Prop :=
  ∀ n, P13063869911560352089.a n = A026567 n

end A026567

/-! ## A026567.P4489585188677166938

`∑[∏[A020639(A267048(n+1))]]`
-/

namespace A026567.P4489585188677166938
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A267048 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026567.P4489585188677166938

namespace A026567

/-- `∑[∏[A020639(A267048(n+1))]]` -/
def P4489585188677166938.Spec : Prop :=
  ∀ n, P4489585188677166938.a n = A026567 n

end A026567

/-! ## A026567.P10620782157492169613

`7-(a(n-2)-7*a(n-2))` with `a(0)=1, a(1)=4`
-/

namespace A026567.P10620782157492169613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  7 - (a (n - 2) - 7 * a (n - 2))

end

end A026567.P10620782157492169613

namespace A026567

/-- `7-(a(n-2)-7*a(n-2))` -/
def P10620782157492169613.Spec : Prop :=
  ∀ n, P10620782157492169613.a n = A026567 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10620782157492169613.correct : P10620782157492169613.Spec := by
  sequence_tactic Tactics.keepers_merged [A026567] [A026567.P10620782157492169613.a, A026567.P12840231256313437065.a] []

end A026567

/-! ## A026567.P1492908487461336060

`A026534(n+2)/2-1`
-/

namespace A026567.P1492908487461336060
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026534 (n + 2) : ℚ) / 2 - 1

end

end A026567.P1492908487461336060

namespace A026567

/-- `A026534(n+2)/2-1` -/
def P1492908487461336060.Spec : Prop :=
  ∀ n, P1492908487461336060.a n = (A026567 n : ℚ)

end A026567

/-! ## A026567.P10948105862249745046

`∑[floor(∏[A020639(3*(n+1))]/2)]`
-/

namespace A026567.P10948105862249745046
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (3 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∏ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026567.P10948105862249745046

namespace A026567

/-- `∑[floor(∏[A020639(3*(n+1))]/2)]` -/
def P10948105862249745046.Spec : Prop :=
  ∀ n, P10948105862249745046.a n = A026567 n

end A026567

/-! ## A026567.P2091682629971913454

`A026534(n+1)+A026551(n)-A026565(n+1)`
-/

namespace A026567.P2091682629971913454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026534 (n + 1) + (A026551 n - A026565 (n + 1))

end

end A026567.P2091682629971913454

namespace A026567

/-- `A026534(n+1)+A026551(n)-A026565(n+1)` -/
def P2091682629971913454.Spec : Prop :=
  ∀ n, P2091682629971913454.a n = A026567 n

end A026567

/-! ## A026567.P16660484242765788497

`∑[A027276(n)/(n+1)]`
-/

namespace A026567.P16660484242765788497
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027276 n : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026567.P16660484242765788497

namespace A026567

/-- `∑[A027276(n)/(n+1)]` -/
def P16660484242765788497.Spec : Prop :=
  ∀ n, P16660484242765788497.a n = (A026567 n : ℚ)

end A026567

/-! ## A026567.P2530942302040116299

`∑[A036561(∑[or(1, n)])]-1`
-/

namespace A026567.P2530942302040116299
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A026567.P2530942302040116299

namespace A026567

/-- `∑[A036561(∑[or(1, n)])]-1` -/
def P2530942302040116299.Spec : Prop :=
  ∀ n, P2530942302040116299.a n = A026567 n

end A026567

/-! ## A026567.P11850751674130674103

`∑[A155118(A080827(n+2))]`
-/

namespace A026567.P11850751674130674103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155118 (A080827 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026567.P11850751674130674103

namespace A026567

/-- `∑[A155118(A080827(n+2))]` -/
def P11850751674130674103.Spec : Prop :=
  ∀ n, P11850751674130674103.a n = A026567 n

end A026567

/-! ## A026567.P6187628734994649660

`∑[A036561(A004525((n+1)²))]-1`
-/

namespace A026567.P6187628734994649660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 (A004525 ((n + 1) ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A026567.P6187628734994649660

namespace A026567

/-- `∑[A036561(A004525((n+1)²))]-1` -/
def P6187628734994649660.Spec : Prop :=
  ∀ n, P6187628734994649660.a n = A026567 n

end A026567

/-!
# A026568: Irregular triangular array T read by rows: T(i,0) = T(i,2i) = 1 for i >= 0; T(i,1) = T(i,2i-1) = [ (i+1)/2 ] for i >= 1; and for i >= 2 and 2 <=j <= i - 2, T(i,j) = T(i-1,j-2) + T(i-1,j-1) + T(i-1,j) if i + j is even, T(i,j) = T(i-1,j-2) + T(i-1,j) if i + j is odd.

The programs for A026568, there is no canonical definition to state claims against.
-/

/-! ## A026568.P14909620581586404189

`A225644(A030101(A015718(n+1)*A084600(n)))`
-/

namespace A026568.P14909620581586404189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225644 (A030101 (A015718 (n + 1) * A084600 n).toNat).toNat

end

end A026568.P14909620581586404189

/-! ## A026568.P6262485458878914589

`A196169(lcm(2, A350733(n)))`
-/

namespace A026568.P6262485458878914589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196169 (Int.lcm 2 (A350733 n))

end

end A026568.P6262485458878914589

/-! ## A026568.P4354744445143632155

`or(A010054(A249163(n)), A026519(n))`
-/

namespace A026568.P4354744445143632155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010054 (A249163 n).toNat) (A026519 n)

end

end A026568.P4354744445143632155

/-! ## A026568.P7097471999128739458

`A082647(A069675(n+1)*A269742(n+1))`
-/

namespace A026568.P7097471999128739458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082647 (A069675 (n + 1) * A269742 (n + 1)).toNat

end

end A026568.P7097471999128739458

/-!
# A026569: a(n) = T(n,n), T given by A026568. Also a(n) = number of integer strings s(0),...,s(n) counted by T, such that s(n)=0.

The programs for A026569, the canonical program `A026569.P2055647038359389164` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026569 has offset 0).

The definition of A026569 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A026569.P2055647038359389164

`∑{#}[floor(n/2), C(2*#, #)*C(n-#, #)]`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A026569

/-- `∑{#}[floor(n/2), C(2*#, #)*C(n-#, #)]` -/
def P2055647038359389164.Spec : Prop :=
  ∀ n, (P2055647038359389164.a n : ℤ) = A026569 n

theorem P2055647038359389164.correct : P2055647038359389164.Spec := by
  intro n
  simp only [A026569]

end A026569

/-! ## A026569.P4200716213221336540

`∑[A026585(n)]`
-/

namespace A026569.P4200716213221336540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026585 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026569.P4200716213221336540

namespace A026569

/-- `∑[A026585(n)]` -/
def P4200716213221336540.Spec : Prop :=
  ∀ n, P4200716213221336540.a n = A026569 n

end A026569

/-! ## A026569.P7616736161007165514

`∑{#}[floor(n/2), C(n-#, #)*A000984(#)]`
-/

namespace A026569.P7616736161007165514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℤ) * A000984 k

end

end A026569.P7616736161007165514

namespace A026569

/-- `∑{#}[floor(n/2), C(n-#, #)*A000984(#)]` -/
def P7616736161007165514.Spec : Prop :=
  ∀ n, P7616736161007165514.a n = A026569 n

end A026569

/-! ## A026569.P18242020272115858388

`2*A026580(n)-A026581(n)`
-/

namespace A026569.P18242020272115858388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026580 n - A026581 n

end

end A026569.P18242020272115858388

namespace A026569

/-- `2*A026580(n)-A026581(n)` -/
def P18242020272115858388.Spec : Prop :=
  ∀ n, P18242020272115858388.a n = A026569 n

end A026569

/-! ## A026569.P10424427242302508571

`2*A026598(n)-A026599(n)`
-/

namespace A026569.P10424427242302508571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026598 n - A026599 n

end

end A026569.P10424427242302508571

namespace A026569

/-- `2*A026598(n)-A026599(n)` -/
def P10424427242302508571.Spec : Prop :=
  ∀ n, P10424427242302508571.a n = A026569 n

end A026569

/-! ## A026569.P17197093179530028660

`A026568(∑[2*n]+1)`
-/

namespace A026569.P17197093179530028660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A026569.P17197093179530028660

namespace A026569

/-- `A026568(∑[2*n]+1)` -/
def P17197093179530028660.Spec : Prop :=
  ∀ n, P17197093179530028660.a n = A026569 n

end A026569

/-! ## A026569.P5277271195987835589

`∑[A026584(∑[2*n]+1)]`
-/

namespace A026569.P5277271195987835589
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026569.P5277271195987835589

namespace A026569

/-- `∑[A026584(∑[2*n]+1)]` -/
def P5277271195987835589.Spec : Prop :=
  ∀ n, P5277271195987835589.a n = A026569 n

end A026569

/-!
# A026570: a(n) = A026568(n,n-1), also a(n) = number of integer strings s(0),...,s(n) counted by A026568 such that s(n)=1.

The programs for A026570, the canonical program `A026570.P8370951993283767239` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026570 has offset 1).

The definition of A026570 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A026570.P10189740453978515575

`A026585(n+2)/2`
-/

namespace A026570.P10189740453978515575
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026585 (n + 2) : ℚ) / 2

end

end A026570.P10189740453978515575

namespace A026570

/-- `A026585(n+2)/2` -/
def P10189740453978515575.Spec : Prop :=
  ∀ n, P10189740453978515575.a n = (A026570 (n + 1) : ℚ)

end A026570

/-! ## A026570.P8370951993283767239

`(A026569(n+2)-A026569(n+1))/2`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A026570

/-- `(A026569(n+2)-A026569(n+1))/2` -/
def P8370951993283767239.Spec : Prop :=
  ∀ n, P8370951993283767239.a n = (A026570 (n + 1) : ℚ)

end A026570

/-! ## A026570.P10758957644687444984

`∑{#}[floor(n/2), C(n-#, #)*A001700(#)]`
-/

namespace A026570.P10758957644687444984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℤ) * A001700 k

end

end A026570.P10758957644687444984

namespace A026570

/-- `∑{#}[floor(n/2), C(n-#, #)*A001700(#)]` -/
def P10758957644687444984.Spec : Prop :=
  ∀ n, P10758957644687444984.a n = A026570 (n + 1)

end A026570

/-! ## A026570.P9130379906394904463

`2*A026569(n)-A090344(n)`
-/

namespace A026570.P9130379906394904463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026569 n - A090344 n

end

end A026570.P9130379906394904463

namespace A026570

/-- `2*A026569(n)-A090344(n)` -/
def P9130379906394904463.Spec : Prop :=
  ∀ n, P9130379906394904463.a n = A026570 (n + 1)

end A026570

/-! ## A026570.P9650689816426930400

`ceil(record[A026585(n)/2])`
-/

namespace A026570.P9650689816426930400
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026585 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌉

end

end A026570.P9650689816426930400

namespace A026570

/-- `ceil(record[A026585(n)/2])` -/
def P9650689816426930400.Spec : Prop :=
  ∀ n, P9650689816426930400.a n = A026570 (n + 1)

end A026570

/-! ## A026570.P16819527797296413574

`Δ[A026569(n+1)/2]`
-/

namespace A026570.P16819527797296413574
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026569 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026570.P16819527797296413574

namespace A026570

/-- `Δ[A026569(n+1)/2]` -/
def P16819527797296413574.Spec : Prop :=
  ∀ n, P16819527797296413574.a n = (A026570 (n + 1) : ℚ)

end A026570

/-! ## A026570.P870312484621871724

`Δ[A307557(n)]-a(n-1)` with `a(0)=1`
-/

namespace A026570.P870312484621871724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307557 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n - a (n - 1)

end

end A026570.P870312484621871724

namespace A026570

/-- `Δ[A307557(n)]-a(n-1)` -/
def P870312484621871724.Spec : Prop :=
  ∀ n, P870312484621871724.a n = A026570 (n + 1)

end A026570

/-! ## A026570.P9917559348162284158

`record[A026585(n)]/A040000(n)`
-/

namespace A026570.P9917559348162284158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026585 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A040000 n : ℚ)

end

end A026570.P9917559348162284158

namespace A026570

/-- `record[A026585(n)]/A040000(n)` -/
def P9917559348162284158.Spec : Prop :=
  ∀ n, P9917559348162284158.a n = (A026570 (n + 1) : ℚ)

end A026570

/-! ## A026570.P2954505320154813089

`A307557(n+1)-A026569(n+1)`
-/

namespace A026570.P2954505320154813089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307557 (n + 1) - A026569 (n + 1)

end

end A026570.P2954505320154813089

namespace A026570

/-- `A307557(n+1)-A026569(n+1)` -/
def P2954505320154813089.Spec : Prop :=
  ∀ n, P2954505320154813089.a n = A026570 (n + 1)

end A026570

/-! ## A026570.P12773188335652381598

`A026568(∑[2*(n+1)])`
-/

namespace A026570.P12773188335652381598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A026570.P12773188335652381598

namespace A026570

/-- `A026568(∑[2*(n+1)])` -/
def P12773188335652381598.Spec : Prop :=
  ∀ n, P12773188335652381598.a n = A026570 (n + 1)

end A026570

/-! ## A026570.P6229740135483228987

`A026584(∑[2*(n+1)])`
-/

namespace A026570.P6229740135483228987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A026570.P6229740135483228987

namespace A026570

/-- `A026584(∑[2*(n+1)])` -/
def P6229740135483228987.Spec : Prop :=
  ∀ n, P6229740135483228987.a n = A026570 (n + 1)

end A026570

/-!
# A026571: a(n) = T(n,n-2), T given by A026568. Also a(n) = number of integer strings s(0), ..., s(n) counted by T, such that s(n) = 2.

The programs for A026571, the canonical program `A026571.P16117733087887693773` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026571 has offset 2).

The definition of A026571 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 247 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A026571.P1973004923613905550

`∑[A026587(2+n)]`
-/

namespace A026571.P1973004923613905550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026587 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026571.P1973004923613905550

namespace A026571

/-- `∑[A026587(2+n)]` -/
def P1973004923613905550.Spec : Prop :=
  ∀ n, P1973004923613905550.a n = A026571 (n + 2)

end A026571

/-! ## A026571.P16167707742821057094

`A026587(n+2)+a(n-1)` with `a(0)=1`
-/

namespace A026571.P16167707742821057094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A026587 (n + 2) + a (n - 1)

end

end A026571.P16167707742821057094

namespace A026571

/-- `A026587(n+2)+a(n-1)` -/
def P16167707742821057094.Spec : Prop :=
  ∀ n, P16167707742821057094.a n = A026571 (n + 2)

end A026571

/-! ## A026571.P16117733087887693773

`A026569(n+2)-A090344(n+2)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A026571

/-- `A026569(n+2)-A090344(n+2)` -/
def P16117733087887693773.Spec : Prop :=
  ∀ n, P16117733087887693773.a n = A026571 (n + 2)

theorem P16117733087887693773.correct : P16117733087887693773.Spec := by
  intro n
  simp only [A026571, Nat.add_sub_cancel]

end A026571

/-! ## A026571.P17477890404338417066

`A026570(n+3)-A026569(n+2)`
-/

namespace A026571.P17477890404338417066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026570 (n + 3) - A026569 (n + 2)

end

end A026571.P17477890404338417066

namespace A026571

/-- `A026570(n+3)-A026569(n+2)` -/
def P17477890404338417066.Spec : Prop :=
  ∀ n, P17477890404338417066.a n = A026571 (n + 2)

end A026571

/-! ## A026571.P5760235068236697694

`Δ[Δ[A307557(n+1)]]-A307557(n+1)`
-/

namespace A026571.P5760235068236697694
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307557 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A307557 (n + 1)

end

end A026571.P5760235068236697694

namespace A026571

/-- `Δ[Δ[A307557(n+1)]]-A307557(n+1)` -/
def P5760235068236697694.Spec : Prop :=
  ∀ n, P5760235068236697694.a n = A026571 (n + 2)

end A026571

/-! ## A026571.P1442232352138814875

`A026568((n+3)²-n)`
-/

namespace A026571.P1442232352138814875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 ((n + 3) ^ 2 - n)

end

end A026571.P1442232352138814875

namespace A026571

/-- `A026568((n+3)²-n)` -/
def P1442232352138814875.Spec : Prop :=
  ∀ n, P1442232352138814875.a n = A026571 (n + 2)

end A026571

/-! ## A026571.P17054905716350562152

`∑[A026584((n+3)²-n)]`
-/

namespace A026571.P17054905716350562152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 ((n + 3) ^ 2 - n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026571.P17054905716350562152

namespace A026571

/-- `∑[A026584((n+3)²-n)]` -/
def P17054905716350562152.Spec : Prop :=
  ∀ n, P17054905716350562152.a n = A026571 (n + 2)

end A026571

/-! ## A026571.P10141567240699951397

`record[A026568(A265611(n)+1)]`
-/

namespace A026571.P10141567240699951397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 (A265611 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026571.P10141567240699951397

namespace A026571

/-- `record[A026568(A265611(n)+1)]` -/
def P10141567240699951397.Spec : Prop :=
  ∀ n, P10141567240699951397.a n = A026571 (n + 2)

end A026571

/-! ## A026571.P3541760295821881612

`A245825((n+1)²+(n+2)²)`
-/

namespace A026571.P3541760295821881612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245825 ((n + 1) ^ 2 + (n + 2) ^ 2)

end

end A026571.P3541760295821881612

namespace A026571

/-- `A245825((n+1)²+(n+2)²)` -/
def P3541760295821881612.Spec : Prop :=
  ∀ n, P3541760295821881612.a n = A026571 (n + 2)

end A026571

/-!
# A026572: a(n) = T(n,n-3), T given by A026568. Also a(n) = number of integer strings s(0),...,s(n) counted by T, such that s(n)=3.

The programs for A026572, there is no canonical definition to state claims against.
-/

/-! ## A026572.P17820325275403338110

`A026568((n+2)*(n+5))`
-/

namespace A026572.P17820325275403338110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 ((n + 2) * (n + 5))

end

end A026572.P17820325275403338110

/-! ## A026572.P12074817974198182183

`A026584((2+n)*(n+5))`
-/

namespace A026572.P12074817974198182183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 ((2 + n) * (n + 5))

end

end A026572.P12074817974198182183

/-! ## A026572.P4306168596641581976

`record[A026568(A265611(n))]`
-/

namespace A026572.P4306168596641581976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 (A265611 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026572.P4306168596641581976

/-! ## A026572.P10838729224787856275

`record[A026584(A265611(n+2))]`
-/

namespace A026572.P10838729224787856275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 (A265611 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026572.P10838729224787856275

/-! ## A026572.P18191030592162548081

`A245825(A005408((n+2)²))`
-/

namespace A026572.P18191030592162548081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245825 (A005408 ((n + 2) ^ 2)).toNat

end

end A026572.P18191030592162548081

/-!
# A026573: a(n)=T(n,n-4), T given by A026568. Also a(n) = number of integer strings s(0),...,s(n) counted by T, such that s(n)=4.

The programs for A026573, there is no canonical definition to state claims against.
-/

/-! ## A026573.P1802635312829112915

`∑[A026589(4+n)]`
-/

namespace A026573.P1802635312829112915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026589 (4 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026573.P1802635312829112915

/-! ## A026573.P15781738211139652371

`A026589(n+4)+a(n-1)` with `a(0)=1`
-/

namespace A026573.P15781738211139652371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A026589 (n + 4) + a (n - 1)

end

end A026573.P15781738211139652371

/-! ## A026573.P302614320336306306

`∑[A026584((5+n)²-n)]`
-/

namespace A026573.P302614320336306306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 ((5 + n) ^ 2 - n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026573.P302614320336306306

/-! ## A026573.P18257653181623384958

`∑[record[A026584(n²+5+n)]]`
-/

namespace A026573.P18257653181623384958
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 (n ^ 2 + 5 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026573.P18257653181623384958

/-! ## A026573.P8702899740096045872

`record[A026568(A027690(n))]`
-/

namespace A026573.P8702899740096045872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 (A027690 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026573.P8702899740096045872

/-! ## A026573.P920339735441368072

`A026568(A014209(n+3))`
-/

namespace A026573.P920339735441368072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 (A014209 (n + 3)).toNat

end

end A026573.P920339735441368072

/-!
# A026574: T(2n,n), T given by A026568.

The programs for A026574, there is no canonical definition to state claims against.
-/

/-! ## A026574.P544511921624904420

`A026579(2*n)`
-/

namespace A026574.P544511921624904420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026579 (2 * n)

end

end A026574.P544511921624904420

/-! ## A026574.P11117784601744597821

`A026568((2*n)²+n+1)`
-/

namespace A026574.P11117784601744597821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 ((2 * n) ^ 2 + (n + 1))

end

end A026574.P11117784601744597821

/-!
# A026575: T(2n,n-1), T given by A026568.

The programs for A026575, there is no canonical definition to state claims against.
-/

/-! ## A026575.P10590460349404837835

`A026568(∑[8*n+5])`
-/

namespace A026575.P10590460349404837835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A026575.P10590460349404837835

/-! ## A026575.P14157258050494250226

`record[A026568(Δ[A213779(n+1)])]`
-/

namespace A026575.P14157258050494250226
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213779 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026575.P14157258050494250226

/-!
# A026576: T(2n,n-2), T given by A026568.

The programs for A026576, there is no canonical definition to state claims against.
-/

/-! ## A026576.P10164752482908760227

`A026593(n+3)-A026574(n+2)`
-/

namespace A026576.P10164752482908760227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026593 (n + 3) - A026574 (n + 2)

end

end A026576.P10164752482908760227

/-! ## A026576.P6305760114192510022

`A026593(C(n+1, n)+2)%A026574(n+2)`
-/

namespace A026576.P6305760114192510022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A026593 (Nat.choose (n + 1) n + 2)) (A026574 (n + 2))

end

end A026576.P6305760114192510022

/-! ## A026576.P1395234774095488868

`A026593(floor(sqrt((n+1)²+1))+2)%A026574(n+2)`
-/

namespace A026576.P1395234774095488868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A026593 (Nat.sqrt ((n + 1) ^ 2 + 1) + 2)) (A026574 (n + 2))

end

end A026576.P1395234774095488868

/-! ## A026576.P7485990921771788891

`A026568(A016754(n+2)-n)`
-/

namespace A026576.P7485990921771788891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 (A016754 (n + 2) - (n : ℤ)).toNat

end

end A026576.P7485990921771788891

/-!
# A026577: T(2n-1,n-1), T given by A026568.

The programs for A026577, there is no canonical definition to state claims against.
-/

/-! ## A026577.P3256802685942104321

`A026579(Δ[n²])`
-/

namespace A026577.P3256802685942104321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026579 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A026577.P3256802685942104321

/-! ## A026577.P10656248070759664747

`record[A026579(A093178(n))]`
-/

namespace A026577.P10656248070759664747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026579 (A093178 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026577.P10656248070759664747

/-! ## A026577.P6987105894733079420

`A026568(A054552(n+1))`
-/

namespace A026577.P6987105894733079420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 (A054552 (n + 1)).toNat

end

end A026577.P6987105894733079420

/-!
# A026578: T(2n-1,n-2), T given by A026568.

The programs for A026578, there is no canonical definition to state claims against.
-/

/-! ## A026578.P16438107129680928103

`A026568(A001107(n+2))`
-/

namespace A026578.P16438107129680928103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 (A001107 (n + 2)).toNat

end

end A026578.P16438107129680928103

/-! ## A026578.P4678587925426504358

`record[A026568(A272266(n+1))]`
-/

namespace A026578.P4678587925426504358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 (A272266 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026578.P4678587925426504358

/-!
# A026579: T(n,[ n/2 ]), T given by A026568.

The programs for A026579, there is no canonical definition to state claims against.
-/

/-! ## A026579.P16616543603256147565

`A026568(A266883(n))`
-/

namespace A026579.P16616543603256147565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026568 (A266883 n).toNat

end

end A026579.P16616543603256147565

/-!
# A026580: T(n,0) + T(n,1) + ... + T(n,n), T given by A026568.

The programs for A026580, the canonical program `A026580.P3037100927506303577` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026580 has offset 0).

The definition of A026580 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 245 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A026580.P3037100927506303577

`(A026581(n)+A026569(n))/2`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A026580

/-- `(A026581(n)+A026569(n))/2` -/
def P3037100927506303577.Spec : Prop :=
  ∀ n, P3037100927506303577.a n = (A026580 n : ℚ)

end A026580

/-! ## A026580.P11116011049275377190

`(A026569(n)+A344236(n+1)+A344236(n))/2`
-/

namespace A026580.P11116011049275377190
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026569 n + (A344236 (n + 1) + A344236 n) : ℚ) / 2

end

end A026580.P11116011049275377190

namespace A026580

/-- `(A026569(n)+A344236(n+1)+A344236(n))/2` -/
def P11116011049275377190.Spec : Prop :=
  ∀ n, P11116011049275377190.a n = (A026580 n : ℚ)

end A026580

/-! ## A026580.P6082530708043096682

`(A026569(n)+Δ[A026599(n)/2])/2`
-/

namespace A026580.P6082530708043096682
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026599 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A026569 n : ℚ) + (f1 (n + 1) - f1 n)) / 2

end

end A026580.P6082530708043096682

namespace A026580

/-- `(A026569(n)+Δ[A026599(n)/2])/2` -/
def P6082530708043096682.Spec : Prop :=
  ∀ n, P6082530708043096682.a n = (A026580 n : ℚ)

end A026580

/-! ## A026580.P2332286398394952985

`(A026569(n)+A026597(n+1)/2)/2`
-/

namespace A026580.P2332286398394952985
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A026569 n : ℚ) + (A026597 (n + 1) : ℚ) / 2) / 2

end

end A026580.P2332286398394952985

namespace A026580

/-- `(A026569(n)+A026597(n+1)/2)/2` -/
def P2332286398394952985.Spec : Prop :=
  ∀ n, P2332286398394952985.a n = (A026580 n : ℚ)

end A026580

/-! ## A026580.P11654801437473752005

`(A026569(n)+abs(A122112(n+1)/2))/2`
-/

namespace A026580.P11654801437473752005
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A026569 n : ℚ) + |(A122112 (n + 1) : ℚ) / 2|) / 2

end

end A026580.P11654801437473752005

namespace A026580

/-- `(A026569(n)+abs(A122112(n+1)/2))/2` -/
def P11654801437473752005.Spec : Prop :=
  ∀ n, P11654801437473752005.a n = (A026580 n : ℚ)

end A026580

/-! ## A026580.P6175266731924590987

`(A026569(n)+(∑[A159612(n+1)]+1)/2)/2`
-/

namespace A026580.P6175266731924590987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159612 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A026569 n : ℚ) + ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 2) / 2

end

end A026580.P6175266731924590987

namespace A026580

/-- `(A026569(n)+(∑[A159612(n+1)]+1)/2)/2` -/
def P6175266731924590987.Spec : Prop :=
  ∀ n, P6175266731924590987.a n = (A026580 n : ℚ)

end A026580

/-! ## A026580.P18175060118620674856

`(A026569(n)+A027281(n)/(n+1))/2`
-/

namespace A026580.P18175060118620674856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A026569 n : ℚ) + (A027281 n : ℚ) / (n + 1 : ℚ)) / 2

end

end A026580.P18175060118620674856

namespace A026580

/-- `(A026569(n)+A027281(n)/(n+1))/2` -/
def P18175060118620674856.Spec : Prop :=
  ∀ n, P18175060118620674856.a n = (A026580 n : ℚ)

end A026580

/-!
# A026581: Expansion of (1 + 2*x) / (1 - x - 4*x^2).

The programs for A026581, the canonical program `A026581.P1232774146462448162` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026581 has offset 0).

The definition of A026581 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x)/(1-x-4x^2))` (program `A026581.P1232774146462448162`, by `A026581.P1232774146462448162.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A026581.P1232774146462448162

`ogf((1+2x)/(1-x-4x^2))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A026581

/-- `ogf((1+2x)/(1-x-4x^2))` -/
def P1232774146462448162.Spec : Prop :=
  ∀ n, P1232774146462448162.a n = A026581 n

theorem P1232774146462448162.correct : P1232774146462448162.Spec := by
  intro n
  simp only [A026581]

end A026581

/-! ## A026581.P8662498452128429561

`a(n-1)+4*a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A026581.P8662498452128429561
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + 4 * a (n - 2)

end

end A026581.P8662498452128429561

namespace A026581

/-- `a(n-1)+4*a(n-2)` -/
def P8662498452128429561.Spec : Prop :=
  ∀ n, (P8662498452128429561.a n : ℤ) = A026581 n

/-- Found by the tactic `generating_function`. -/
theorem P8662498452128429561.correct : P8662498452128429561.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026581, Nat.add_sub_cancel, A026581.P8662498452128429561.a, A026581.P1232774146462448162.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026581

/-! ## A026581.P2716532131376456062

`a(n-1)+lcm(4, a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A026581.P2716532131376456062
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + Nat.lcm 4 (a (n - 2))

end

end A026581.P2716532131376456062

namespace A026581

/-- `a(n-1)+lcm(4, a(n-2))` -/
def P2716532131376456062.Spec : Prop :=
  ∀ n, (P2716532131376456062.a n : ℤ) = A026581 n

end A026581

/-! ## A026581.P9425318523020733286

`4*a(n-2)-floor(-a(n-1))` with `a(0)=1, a(1)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A026581.P9425318523020733286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  4 * a (n - 2) - (-a (n - 1))

end

end A026581.P9425318523020733286

namespace A026581

/-- `4*a(n-2)-floor(-a(n-1))` -/
def P9425318523020733286.Spec : Prop :=
  ∀ n, P9425318523020733286.a n = A026581 n

/-- Found by the tactic `generating_function`. -/
theorem P9425318523020733286.correct : P9425318523020733286.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026581, Nat.add_sub_cancel, A026581.P9425318523020733286.a, A026581.P1232774146462448162.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026581

/-! ## A026581.P13601472336390332873

`a(n-1)+a(n-2)/(1/2)²` with `a(0)=1, a(1)=3`
-/

namespace A026581.P13601472336390332873
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + a (n - 2) / ((1 : ℚ) / 2) ^ 2

end

end A026581.P13601472336390332873

namespace A026581

/-- `a(n-1)+a(n-2)/(1/2)²` -/
def P13601472336390332873.Spec : Prop :=
  ∀ n, P13601472336390332873.a n = (A026581 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13601472336390332873.correct : P13601472336390332873.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026581, Nat.add_sub_cancel, A026581.P13601472336390332873.a, A026581.P1232774146462448162.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026581

/-! ## A026581.P7669335223942728993

`4-(4*(1-a(n-2))-a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A026581.P7669335223942728993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  4 - (4 * (1 - a (n - 2)) - a (n - 1))

end

end A026581.P7669335223942728993

namespace A026581

/-- `4-(4*(1-a(n-2))-a(n-1))` -/
def P7669335223942728993.Spec : Prop :=
  ∀ n, P7669335223942728993.a n = A026581 n

/-- Found by the tactic `generating_function`. -/
theorem P7669335223942728993.correct : P7669335223942728993.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026581, Nat.add_sub_cancel, A026581.P7669335223942728993.a, A026581.P1232774146462448162.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026581

/-! ## A026581.P6308758598004287170

`a(n-2)+a(n-2)+a(n-2)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A026581.P6308758598004287170
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + (a (n - 2) + (a (n - 2) + (a (n - 1) + a (n - 2))))

end

end A026581.P6308758598004287170

namespace A026581

/-- `a(n-2)+a(n-2)+a(n-2)+a(n-1)+a(n-2)` -/
def P6308758598004287170.Spec : Prop :=
  ∀ n, (P6308758598004287170.a n : ℤ) = A026581 n

/-- Found by the tactic `generating_function`. -/
theorem P6308758598004287170.correct : P6308758598004287170.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026581, Nat.add_sub_cancel, A026581.P6308758598004287170.a, A026581.P1232774146462448162.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026581

/-! ## A026581.P2047187151407661376

`A277236(n)-a(n-1)` with `a(0)=1`
-/

namespace A026581.P2047187151407661376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A277236 n - a (n - 1)

end

end A026581.P2047187151407661376

namespace A026581

/-- `A277236(n)-a(n-1)` -/
def P2047187151407661376.Spec : Prop :=
  ∀ n, P2047187151407661376.a n = A026581 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2047187151407661376.correct : P2047187151407661376.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026581] [A026581.P2047187151407661376.a, A026581.P1232774146462448162.a] [A277236, A277236.P16289241980516051603.a]

end A026581

/-! ## A026581.P15785467004622138913

`A259290(n-1)-a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A026581.P15785467004622138913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A259290 (n - 1) - a (n - 1)

end

end A026581.P15785467004622138913

namespace A026581

/-- `A259290(n-1)-a(n-1)` -/
def P15785467004622138913.Spec : Prop :=
  ∀ n, P15785467004622138913.a n = A026581 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15785467004622138913.correct : P15785467004622138913.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026581] [A026581.P15785467004622138913.a, A026581.P1232774146462448162.a] [A259290, A259290.P13449320422031342313.a]

end A026581

/-! ## A026581.P7461791080225520051

`A183774(n)-A026597(n)`
-/

namespace A026581.P7461791080225520051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183774 n - A026597 n

end

end A026581.P7461791080225520051

namespace A026581

/-- `A183774(n)-A026597(n)` -/
def P7461791080225520051.Spec : Prop :=
  ∀ n, P7461791080225520051.a n = A026581 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7461791080225520051.correct : P7461791080225520051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026581] [A026581.P7461791080225520051.a, A026581.P1232774146462448162.a] [A026597, A026597.P17476102495159940638.a, A183774, A183774.P2978237285844373184.a]

end A026581

/-! ## A026581.P14488939093988862076

`A344236(n+1)+A344236(n)`
-/

namespace A026581.P14488939093988862076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344236 (n + 1) + A344236 n

end

end A026581.P14488939093988862076

namespace A026581

/-- `A344236(n+1)+A344236(n)` -/
def P14488939093988862076.Spec : Prop :=
  ∀ n, P14488939093988862076.a n = A026581 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14488939093988862076.correct : P14488939093988862076.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026581] [A026581.P14488939093988862076.a, A026581.P1232774146462448162.a] [A344236, A344236.P15857822513074868389.a]

end A026581

/-! ## A026581.P10371129675131227947

`A344261(n+1)+A344261(n)`
-/

namespace A026581.P10371129675131227947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344261 (n + 1) + A344261 n

end

end A026581.P10371129675131227947

namespace A026581

/-- `A344261(n+1)+A344261(n)` -/
def P10371129675131227947.Spec : Prop :=
  ∀ n, P10371129675131227947.a n = A026581 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10371129675131227947.correct : P10371129675131227947.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026581] [A026581.P10371129675131227947.a, A026581.P1232774146462448162.a] [A344261, A344261.P11777513139487924325.a]

end A026581

/-! ## A026581.P1051664716974081113

`2*A026597(n)-A006131(n)`
-/

namespace A026581.P1051664716974081113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026597 n - A006131 n

end

end A026581.P1051664716974081113

namespace A026581

/-- `2*A026597(n)-A006131(n)` -/
def P1051664716974081113.Spec : Prop :=
  ∀ n, P1051664716974081113.a n = A026581 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1051664716974081113.correct : P1051664716974081113.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026581] [A026581.P1051664716974081113.a, A026581.P1232774146462448162.a] [A006131, A006131.P12045941891764013901.a, A026597, A026597.P17476102495159940638.a]

end A026581

/-! ## A026581.P16208966194562158112

`2*A026580(n)-A026569(n)`
-/

namespace A026581.P16208966194562158112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026580 n - A026569 n

end

end A026581.P16208966194562158112

namespace A026581

/-- `2*A026580(n)-A026569(n)` -/
def P16208966194562158112.Spec : Prop :=
  ∀ n, P16208966194562158112.a n = A026581 n

end A026581

/-! ## A026581.P17700447542628438820

`A026596(n+1)-A026585(n+1)/2`
-/

namespace A026581.P17700447542628438820
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026596 (n + 1) : ℚ) - (A026585 (n + 1) : ℚ) / 2

end

end A026581.P17700447542628438820

namespace A026581

/-- `A026596(n+1)-A026585(n+1)/2` -/
def P17700447542628438820.Spec : Prop :=
  ∀ n, P17700447542628438820.a n = (A026581 n : ℚ)

end A026581

/-! ## A026581.P7409931012112483591

`A006131(n+1)-A052923(n+1)/2`
-/

namespace A026581.P7409931012112483591
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006131 (n + 1) : ℚ) - (A052923 (n + 1) : ℚ) / 2

end

end A026581.P7409931012112483591

namespace A026581

/-- `A006131(n+1)-A052923(n+1)/2` -/
def P7409931012112483591.Spec : Prop :=
  ∀ n, P7409931012112483591.a n = (A026581 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7409931012112483591.correct : P7409931012112483591.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026581] [A026581.P7409931012112483591.a, A026581.P1232774146462448162.a] [A006131, A006131.P12045941891764013901.a, A052923, A052923.P17748193723170042354.a]

end A026581

/-! ## A026581.P9217645811393044662

`A006131(n)-(A052923(n)-A026597(n))`
-/

namespace A026581.P9217645811393044662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006131 n - (A052923 n - A026597 n)

end

end A026581.P9217645811393044662

namespace A026581

/-- `A006131(n)-(A052923(n)-A026597(n))` -/
def P9217645811393044662.Spec : Prop :=
  ∀ n, P9217645811393044662.a n = A026581 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9217645811393044662.correct : P9217645811393044662.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026581] [A026581.P9217645811393044662.a, A026581.P1232774146462448162.a] [A006131, A006131.P12045941891764013901.a, A026597, A026597.P17476102495159940638.a, A052923, A052923.P17748193723170042354.a]

end A026581

/-! ## A026581.P13243928682896290014

`Δ[A026599(n)/2]`
-/

namespace A026581.P13243928682896290014
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026599 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026581.P13243928682896290014

namespace A026581

/-- `Δ[A026599(n)/2]` -/
def P13243928682896290014.Spec : Prop :=
  ∀ n, P13243928682896290014.a n = (A026581 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13243928682896290014.correct : P13243928682896290014.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026581, Nat.add_sub_cancel, A026581.P13243928682896290014.f1, A026581.P13243928682896290014.a, A026581.P1232774146462448162.a, A026599, A026599.P2253976392170343130.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2] [1, -1, -4] [1, -2, -3, 4] [1, -3, -5, 15, 8, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A026581

/-! ## A026581.P17310408381020786351

`A026597(n+1)/2`
-/

namespace A026581.P17310408381020786351
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026597 (n + 1) : ℚ) / 2

end

end A026581.P17310408381020786351

namespace A026581

/-- `A026597(n+1)/2` -/
def P17310408381020786351.Spec : Prop :=
  ∀ n, P17310408381020786351.a n = (A026581 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17310408381020786351.correct : P17310408381020786351.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026581, Nat.add_sub_cancel, A026581.P17310408381020786351.a, A026581.P1232774146462448162.a, A026597, A026597.P17476102495159940638.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, 2] [1, -1, -4] [1] [1, -1, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, -1, -4] [1] [1, -1, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A026581

/-! ## A026581.P10446833427901621778

`A183774(n+1)-2*A183774(n)`
-/

namespace A026581.P10446833427901621778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183774 (n + 1) - 2 * A183774 n

end

end A026581.P10446833427901621778

namespace A026581

/-- `A183774(n+1)-2*A183774(n)` -/
def P10446833427901621778.Spec : Prop :=
  ∀ n, P10446833427901621778.a n = A026581 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10446833427901621778.correct : P10446833427901621778.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026581] [A026581.P10446833427901621778.a, A026581.P1232774146462448162.a] [A183774, A183774.P2978237285844373184.a]

end A026581

/-!
# A026582: a(n) = Sum{T(i,j)}, 0<=j<=i, 0<=i<=n, T given by A026568.

The programs for A026582, the canonical program `A026582.P11003582687647751237` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026582 has offset 0).

The definition of A026582 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 245 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A026582.P11003582687647751237

`∑[A026580(n)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A026582

/-- `∑[A026580(n)]` -/
def P11003582687647751237.Spec : Prop :=
  ∀ n, P11003582687647751237.a n = A026582 n

theorem P11003582687647751237.correct : P11003582687647751237.Spec := by
  intro n
  simp only [A026582]

end A026582

/-! ## A026582.P6592663914671834843

`∑[(A026581(n)+A026569(n))/2]`
-/

namespace A026582.P6592663914671834843
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026581 n + A026569 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026582.P6592663914671834843

namespace A026582

/-- `∑[(A026581(n)+A026569(n))/2]` -/
def P6592663914671834843.Spec : Prop :=
  ∀ n, P6592663914671834843.a n = (A026582 n : ℚ)

end A026582

/-! ## A026582.P1112758600448722643

`∑[(A026569(n)+A344236(n+1)+A344236(n))/2]`
-/

namespace A026582.P1112758600448722643
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026569 n + (A344236 (n + 1) + A344236 n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026582.P1112758600448722643

namespace A026582

/-- `∑[(A026569(n)+A344236(n+1)+A344236(n))/2]` -/
def P1112758600448722643.Spec : Prop :=
  ∀ n, P1112758600448722643.a n = (A026582 n : ℚ)

end A026582

/-! ## A026582.P12946951849354700761

`∑[(A026569(n)+Δ[A026599(n)/2])/2]`
-/

namespace A026582.P12946951849354700761
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026599 n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A026569 n : ℚ) + (f2 (n + 1) - f2 n)) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026582.P12946951849354700761

namespace A026582

/-- `∑[(A026569(n)+Δ[A026599(n)/2])/2]` -/
def P12946951849354700761.Spec : Prop :=
  ∀ n, P12946951849354700761.a n = (A026582 n : ℚ)

end A026582

/-! ## A026582.P201722569050726666

`∑[(A026569(n)+A026597(n+1)/2)/2]`
-/

namespace A026582.P201722569050726666
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A026569 n : ℚ) + (A026597 (n + 1) : ℚ) / 2) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026582.P201722569050726666

namespace A026582

/-- `∑[(A026569(n)+A026597(n+1)/2)/2]` -/
def P201722569050726666.Spec : Prop :=
  ∀ n, P201722569050726666.a n = (A026582 n : ℚ)

end A026582

/-! ## A026582.P10776684625127819809

`∑[(A026569(n)+abs(A122112(n+1)/2))/2]`
-/

namespace A026582.P10776684625127819809
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A026569 n : ℚ) + |(A122112 (n + 1) : ℚ) / 2|) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026582.P10776684625127819809

namespace A026582

/-- `∑[(A026569(n)+abs(A122112(n+1)/2))/2]` -/
def P10776684625127819809.Spec : Prop :=
  ∀ n, P10776684625127819809.a n = (A026582 n : ℚ)

end A026582

/-! ## A026582.P3421511248774341255

`∑[(A026569(n)+(∑[A159612(n+1)]+1)/2)/2]`
-/

namespace A026582.P3421511248774341255
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159612 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A026569 n : ℚ) + ((∑ j ∈ Finset.range (n + 1), f2 j + 1 : ℤ) : ℚ) / 2) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026582.P3421511248774341255

namespace A026582

/-- `∑[(A026569(n)+(∑[A159612(n+1)]+1)/2)/2]` -/
def P3421511248774341255.Spec : Prop :=
  ∀ n, P3421511248774341255.a n = (A026582 n : ℚ)

end A026582

/-! ## A026582.P17976943660473492953

`∑[(A026569(n)+A027281(n)/(n+1))/2]`
-/

namespace A026582.P17976943660473492953
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A026569 n : ℚ) + (A027281 n : ℚ) / (n + 1 : ℚ)) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026582.P17976943660473492953

namespace A026582

/-- `∑[(A026569(n)+A027281(n)/(n+1))/2]` -/
def P17976943660473492953.Spec : Prop :=
  ∀ n, P17976943660473492953.a n = (A026582 n : ℚ)

end A026582

/-!
# A026583: a(n) = Sum{T(i,j)}, 0<=j<=i, 0<=i<=2n, T given by A026568.

The programs for A026583, the canonical program `A026583.P12607411497828744481` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026583 has offset 0).

The definition of A026583 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 245 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A026583.P12607411497828744481

`ogf((1+2x)/(1-2x-3x^2+4x^3))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A026583

/-- `ogf((1+2x)/(1-2x-3x^2+4x^3))` -/
def P12607411497828744481.Spec : Prop :=
  ∀ n, P12607411497828744481.a n = A026583 n

theorem P12607411497828744481.correct : P12607411497828744481.Spec := by
  intro n
  simp only [A026583]

end A026583

/-! ## A026583.P91830966357328547

`∑[4*a(n-2)+a(n-1)]` with `a(0)=1, a(1)=3`
-/

namespace A026583.P91830966357328547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  4 * f1 (n - 2) + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026583.P91830966357328547

namespace A026583

/-- `∑[4*a(n-2)+a(n-1)]` -/
def P91830966357328547.Spec : Prop :=
  ∀ n, (P91830966357328547.a n : ℤ) = A026583 n

/-- Found by the tactic `keepers_merged`. -/
theorem P91830966357328547.correct : P91830966357328547.Spec := by
  sequence_tactic Tactics.keepers_merged [A026583] [A026583.P91830966357328547.f1, A026583.P91830966357328547.a, A026583.P12607411497828744481.a] []

end A026583

/-! ## A026583.P2027162694052137209

`∑[a(n-1)+lcm(4, a(n-2))]` with `a(0)=1, a(1)=3`
-/

namespace A026583.P2027162694052137209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 1) + Nat.lcm 4 (f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026583.P2027162694052137209

namespace A026583

/-- `∑[a(n-1)+lcm(4, a(n-2))]` -/
def P2027162694052137209.Spec : Prop :=
  ∀ n, (P2027162694052137209.a n : ℤ) = A026583 n

end A026583

/-! ## A026583.P9726470529374929689

`3+4*a(n-2)+a(n-1)` with `a(0)=1, a(1)=4`
-/

namespace A026583.P9726470529374929689
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  3 + (4 * a (n - 2) + a (n - 1))

end

end A026583.P9726470529374929689

namespace A026583

/-- `3+4*a(n-2)+a(n-1)` -/
def P9726470529374929689.Spec : Prop :=
  ∀ n, (P9726470529374929689.a n : ℤ) = A026583 n

/-- Found by the tactic `generating_function`. -/
theorem P9726470529374929689.correct : P9726470529374929689.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026583, Nat.add_sub_cancel, A026583.P9726470529374929689.a, A026583.P12607411497828744481.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026583

/-! ## A026583.P1131535284551891083

`∑[4*a(n-2)-floor(-a(n-1))]` with `a(0)=1, a(1)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A026583.P1131535284551891083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  4 * f1 (n - 2) - (-f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026583.P1131535284551891083

namespace A026583

/-- `∑[4*a(n-2)-floor(-a(n-1))]` -/
def P1131535284551891083.Spec : Prop :=
  ∀ n, P1131535284551891083.a n = A026583 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1131535284551891083.correct : P1131535284551891083.Spec := by
  sequence_tactic Tactics.keepers_merged [A026583] [A026583.P1131535284551891083.f1, A026583.P1131535284551891083.a, A026583.P12607411497828744481.a] []

end A026583

/-! ## A026583.P15265185559993944547

`∑[a(n-1)+a(n-2)/(1/2)²]` with `a(0)=1, a(1)=3`
-/

namespace A026583.P15265185559993944547
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 1) + f1 (n - 2) / ((1 : ℚ) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026583.P15265185559993944547

namespace A026583

/-- `∑[a(n-1)+a(n-2)/(1/2)²]` -/
def P15265185559993944547.Spec : Prop :=
  ∀ n, P15265185559993944547.a n = (A026583 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15265185559993944547.correct : P15265185559993944547.Spec := by
  sequence_tactic Tactics.offset_window_closers [A026583] [A026583.P15265185559993944547.f1, A026583.P15265185559993944547.a, A026583.P12607411497828744481.a] []

end A026583

/-! ## A026583.P10585685542192449523

`∑[4-(4*(1-a(n-2))-a(n-1))]` with `a(0)=1, a(1)=3`
-/

namespace A026583.P10585685542192449523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  4 - (4 * (1 - f1 (n - 2)) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026583.P10585685542192449523

namespace A026583

/-- `∑[4-(4*(1-a(n-2))-a(n-1))]` -/
def P10585685542192449523.Spec : Prop :=
  ∀ n, P10585685542192449523.a n = A026583 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10585685542192449523.correct : P10585685542192449523.Spec := by
  sequence_tactic Tactics.keepers_merged [A026583] [A026583.P10585685542192449523.f1, A026583.P10585685542192449523.a, A026583.P12607411497828744481.a] []

end A026583

/-! ## A026583.P17132451892664835831

`3-(a(n-2)-5*a(n-2)-a(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A026583.P17132451892664835831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  3 - (a (n - 2) - 5 * a (n - 2) - a (n - 1))

end

end A026583.P17132451892664835831

namespace A026583

/-- `3-(a(n-2)-5*a(n-2)-a(n-1))` -/
def P17132451892664835831.Spec : Prop :=
  ∀ n, P17132451892664835831.a n = A026583 n

/-- Found by the tactic `generating_function`. -/
theorem P17132451892664835831.correct : P17132451892664835831.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026583, Nat.add_sub_cancel, A026583.P17132451892664835831.a, A026583.P12607411497828744481.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026583

/-! ## A026583.P1786580560778322029

`∑[A026581(n)]`
-/

namespace A026583.P1786580560778322029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026583.P1786580560778322029

namespace A026583

/-- `∑[A026581(n)]` -/
def P1786580560778322029.Spec : Prop :=
  ∀ n, P1786580560778322029.a n = A026583 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1786580560778322029.correct : P1786580560778322029.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026583, Nat.add_sub_cancel, A026583.P1786580560778322029.f1, A026583.P1786580560778322029.a, A026583.P12607411497828744481.a, A026581, A026581.P1232774146462448162.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2] [1, -2, -3, 4] [1] [1, -2, -3, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2] [1, -1, -4] [1] [1, -1, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A026583

/-! ## A026583.P14276396109865976268

`A277236(n)+a(n-2)` with `a(0)=1, a(1)=4`
-/

namespace A026583.P14276396109865976268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  A277236 n + a (n - 2)

end

end A026583.P14276396109865976268

namespace A026583

/-- `A277236(n)+a(n-2)` -/
def P14276396109865976268.Spec : Prop :=
  ∀ n, P14276396109865976268.a n = A026583 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14276396109865976268.correct : P14276396109865976268.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026583] [A026583.P14276396109865976268.a, A026583.P12607411497828744481.a] [A277236, A277236.P16289241980516051603.a]

end A026583

/-! ## A026583.P5704759439937941463

`∑[A344236(n+1)+A344236(n)]`
-/

namespace A026583.P5704759439937941463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344236 (n + 1) + A344236 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026583.P5704759439937941463

namespace A026583

/-- `∑[A344236(n+1)+A344236(n)]` -/
def P5704759439937941463.Spec : Prop :=
  ∀ n, P5704759439937941463.a n = A026583 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5704759439937941463.correct : P5704759439937941463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026583] [A026583.P5704759439937941463.f1, A026583.P5704759439937941463.a, A026583.P12607411497828744481.a] [A344236, A344236.P15857822513074868389.a]

end A026583

/-! ## A026583.P8531663627581549255

`∑[A344261(n+1)+A344261(n)]`
-/

namespace A026583.P8531663627581549255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344261 (n + 1) + A344261 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026583.P8531663627581549255

namespace A026583

/-- `∑[A344261(n+1)+A344261(n)]` -/
def P8531663627581549255.Spec : Prop :=
  ∀ n, P8531663627581549255.a n = A026583 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8531663627581549255.correct : P8531663627581549255.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026583] [A026583.P8531663627581549255.f1, A026583.P8531663627581549255.a, A026583.P12607411497828744481.a] [A344261, A344261.P11777513139487924325.a]

end A026583

/-! ## A026583.P2800439886860983152

`∑[2*A026597(n)-A006131(n)]`
-/

namespace A026583.P2800439886860983152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026597 n - A006131 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026583.P2800439886860983152

namespace A026583

/-- `∑[2*A026597(n)-A006131(n)]` -/
def P2800439886860983152.Spec : Prop :=
  ∀ n, P2800439886860983152.a n = A026583 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2800439886860983152.correct : P2800439886860983152.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026583] [A026583.P2800439886860983152.f1, A026583.P2800439886860983152.a, A026583.P12607411497828744481.a] [A006131, A006131.P12045941891764013901.a, A026597, A026597.P17476102495159940638.a]

end A026583

/-! ## A026583.P12247802283796255279

`∑[Δ[A026599(n)]/2]`
-/

namespace A026583.P12247802283796255279
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026599 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026583.P12247802283796255279

namespace A026583

/-- `∑[Δ[A026599(n)]/2]` -/
def P12247802283796255279.Spec : Prop :=
  ∀ n, P12247802283796255279.a n = (A026583 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12247802283796255279.correct : P12247802283796255279.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026583] [A026583.P12247802283796255279.f2, A026583.P12247802283796255279.f1, A026583.P12247802283796255279.a, A026583.P12607411497828744481.a] [A026599, A026599.P2253976392170343130.a]

end A026583

/-! ## A026583.P5972487565033569532

`floor(A026599(n+1)/2)`
-/

namespace A026583.P5972487565033569532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A026599 (n + 1) : ℚ) / 2⌋

end

end A026583.P5972487565033569532

namespace A026583

/-- `floor(A026599(n+1)/2)` -/
def P5972487565033569532.Spec : Prop :=
  ∀ n, P5972487565033569532.a n = A026583 n

end A026583

/-! ## A026583.P11095971002694036271

`∑[A026597(n+1)/2]`
-/

namespace A026583.P11095971002694036271
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026597 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026583.P11095971002694036271

namespace A026583

/-- `∑[A026597(n+1)/2]` -/
def P11095971002694036271.Spec : Prop :=
  ∀ n, P11095971002694036271.a n = (A026583 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11095971002694036271.correct : P11095971002694036271.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026583, Nat.add_sub_cancel, A026583.P11095971002694036271.f1, A026583.P11095971002694036271.a, A026583.P12607411497828744481.a, A026597, A026597.P17476102495159940638.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2] [1, -2, -3, 4] [1] [1, -2, -3, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1] [1, -1, -4] [1] [1, -1, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A026583

/-! ## A026583.P9505548599758122543

`∑[abs(A122112(n+1)/2)]`
-/

namespace A026583.P9505548599758122543
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A122112 (n + 1) : ℚ) / 2|

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026583.P9505548599758122543

namespace A026583

/-- `∑[abs(A122112(n+1)/2)]` -/
def P9505548599758122543.Spec : Prop :=
  ∀ n, P9505548599758122543.a n = (A026583 n : ℚ)

end A026583

/-! ## A026583.P9147457197768208825

`∑[3*A006131(n)]-A102446(n)`
-/

namespace A026583.P9147457197768208825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A006131 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A102446 n

end

end A026583.P9147457197768208825

namespace A026583

/-- `∑[3*A006131(n)]-A102446(n)` -/
def P9147457197768208825.Spec : Prop :=
  ∀ n, P9147457197768208825.a n = A026583 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9147457197768208825.correct : P9147457197768208825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026583] [A026583.P9147457197768208825.f1, A026583.P9147457197768208825.a, A026583.P12607411497828744481.a] [A006131, A006131.P12045941891764013901.a, A102446, A102446.P4663528213397980581.a]

end A026583

/-! ## A026583.P15810508169412712507

`∑[A027281(n)/(n+1)]`
-/

namespace A026583.P15810508169412712507
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027281 n : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026583.P15810508169412712507

namespace A026583

/-- `∑[A027281(n)/(n+1)]` -/
def P15810508169412712507.Spec : Prop :=
  ∀ n, P15810508169412712507.a n = (A026583 n : ℚ)

end A026583

/-! ## A026583.P12384805455747377972

`∑[A208764(∑[n+1])]`
-/

namespace A026583.P12384805455747377972
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208764 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026583.P12384805455747377972

namespace A026583

/-- `∑[A208764(∑[n+1])]` -/
def P12384805455747377972.Spec : Prop :=
  ∀ n, P12384805455747377972.a n = A026583 n

end A026583

/-!
# A026584: Irregular triangular array T read by rows: T(i,0) = T(i,2i) = 1 for i >= 0; T(i,1) = T(i,2i-1) = floor(i/2) for i >= 1; and for i >= 2 and j = 2..2i-2, T(i,j) = T(i-1,j-2) + T(i-1,j-1) + T(i-1,j) if i+j is odd, and T(i,j) = T(i-1,j-2) + T(i-1,j) if i+j is even.

The programs for A026584, there is no canonical definition to state claims against.
-/

/-! ## A026584.P245418479496298946

`A134023(6^A026536(n))`
-/

namespace A026584.P245418479496298946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134023 (SequenceMachineLib.roundAway ((6 : ℚ) ^ (A026536 n : ℤ))).toNat

end

end A026584.P245418479496298946

/-! ## A026584.P15633392137550277454

`A000120(A035603(A026536(n)))`
-/

namespace A026584.P15633392137550277454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A035603 (A026536 n).toNat).toNat

end

end A026584.P15633392137550277454

/-! ## A026584.P15716282349476771994

`A001222(A000108(2*A026536(n)))`
-/

namespace A026584.P15716282349476771994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A000108 (2 * A026536 n).toNat).toNat

end

end A026584.P15716282349476771994

/-! ## A026584.P6653477272660745259

`A352514(A329816(n))+A071542(A026536(n))`
-/

namespace A026584.P6653477272660745259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352514 (A329816 n).toNat + A071542 (A026536 n).toNat

end

end A026584.P6653477272660745259

/-! ## A026584.P5499955369411638061

`A037828(15^A026536(n))`
-/

namespace A026584.P5499955369411638061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037828 (SequenceMachineLib.roundAway ((15 : ℚ) ^ (A026536 n : ℤ))).toNat

end

end A026584.P5499955369411638061

/-!
# A026585: a(n) = T(n,n), T given by A026584. Also a(n) is the number of integer strings s(0), ..., s(n) counted by T, such that s(n)=0.

The programs for A026585, the canonical program `A026585.P12290631387767027037` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026585 has offset 0).

The definition of A026585 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 245 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A026585.P12290631387767027037

`2*A026596(n)-A026597(n)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A026585

/-- `2*A026596(n)-A026597(n)` -/
def P12290631387767027037.Spec : Prop :=
  ∀ n, P12290631387767027037.a n = A026585 n

theorem P12290631387767027037.correct : P12290631387767027037.Spec := by
  intro n
  simp only [A026585]

end A026585

/-! ## A026585.P17931329369292058130

`A026584(∑[2*n]+1)`
-/

namespace A026585.P17931329369292058130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A026585.P17931329369292058130

namespace A026585

/-- `A026584(∑[2*n]+1)` -/
def P17931329369292058130.Spec : Prop :=
  ∀ n, P17931329369292058130.a n = A026585 n

end A026585

/-!
# A026586: Number of labeled essential directed acyclic graphs (DAGs).

The programs for A026586, there is no canonical definition to state claims against.
-/

/-! ## A026586.P13180458796527463122

`A028310(A190838(2*(n+2))%A246865(n))`
-/

namespace A026586.P13180458796527463122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (Int.tmod (A190838 (2 * (n + 2))) (A246865 n)).toNat

end

end A026586.P13180458796527463122

/-! ## A026586.P4532251026486454645

`A340976(A307228(n))+A004773(A208207(n))`
-/

namespace A026586.P4532251026486454645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340976 (A307228 n).toNat + A004773 (A208207 n).toNat

end

end A026586.P4532251026486454645

/-!
# A026587: a(n) = T(n, n-2), T given by A026584. Also a(n) = number of integer strings s(0),...,s(n) counted by T, such that s(n)=2.

The programs for A026587, the canonical program `A026587.P8296758226810974478` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026587 has offset 2).

The definition of A026587 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 245 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A026587.P8296758226810974478

`Δ[Δ[A307557(n+1)]-A307557(n+1)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A026587

/-- `Δ[Δ[A307557(n+1)]-A307557(n+1)]` -/
def P8296758226810974478.Spec : Prop :=
  ∀ n, P8296758226810974478.a n = A026587 (n + 2)

theorem P8296758226810974478.correct : P8296758226810974478.Spec := by
  intro n
  simp only [A026587, Nat.add_sub_cancel]

end A026587

/-! ## A026587.P13723716308857575011

`A026584((n+3)²-n)`
-/

namespace A026587.P13723716308857575011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 ((n + 3) ^ 2 - n)

end

end A026587.P13723716308857575011

namespace A026587

/-- `A026584((n+3)²-n)` -/
def P13723716308857575011.Spec : Prop :=
  ∀ n, P13723716308857575011.a n = A026587 (n + 2)

end A026587

/-! ## A026587.P13756758493923441016

`Δ[A245825(∑[A008574(n)])]`
-/

namespace A026587.P13756758493923441016
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245825 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026587.P13756758493923441016

namespace A026587

/-- `Δ[A245825(∑[A008574(n)])]` -/
def P13756758493923441016.Spec : Prop :=
  ∀ n, P13756758493923441016.a n = A026587 (n + 2)

end A026587

/-!
# A026589: a(n) = T(n,n-4), T given by A026584. Also a(n) = number of integer strings s(0),...,s(n) counted by T, such that s(n)=4.

The programs for A026589, there is no canonical definition to state claims against.
-/

/-! ## A026589.P2042054881255774426

`Δ[A026572(n+4)-A026571(n+3)]`
-/

namespace A026589.P2042054881255774426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026572 (n + 4) - A026571 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A026589.P2042054881255774426

/-! ## A026589.P13495477609863608464

`Δ[A026572(n+4)]-A026587(n+4)`
-/

namespace A026589.P13495477609863608464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026572 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A026587 (n + 4)

end

end A026589.P13495477609863608464

/-! ## A026589.P14664986405229293594

`record[A026584(n²+5+n)]`
-/

namespace A026589.P14664986405229293594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 (n ^ 2 + 5 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026589.P14664986405229293594

/-! ## A026589.P11753137697047891921

`A026584((n+4)²+1+n)`
-/

namespace A026589.P11753137697047891921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 ((n + 4) ^ 2 + 1 + n)

end

end A026589.P11753137697047891921

/-! ## A026589.P17450076923849537084

`A245825(A099776(n+2)+1)`
-/

namespace A026589.P17450076923849537084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245825 (A099776 (n + 2) + 1).toNat

end

end A026589.P17450076923849537084

/-!
# A026590: a(n) = T(2*n, n), where T is given by A026584.

The programs for A026590, there is no canonical definition to state claims against.
-/

/-! ## A026590.P2676167317234460590

`A026595(2*n)`
-/

namespace A026590.P2676167317234460590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026595 (2 * n)

end

end A026590.P2676167317234460590

/-! ## A026590.P11479394347652481618

`A026584(A033951(n))`
-/

namespace A026590.P11479394347652481618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 (A033951 n).toNat

end

end A026590.P11479394347652481618

/-! ## A026590.P5663701859001882717

`filter[A026595(n+2), A297086(#)]`
-/

namespace A026590.P5663701859001882717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026595 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A297086 (f1 j).toNat = 1) n)

end

end A026590.P5663701859001882717

/-!
# A026591: a(n) = T(2*n, n-1), where T is given by A026584.

The programs for A026591, there is no canonical definition to state claims against.
-/

/-! ## A026591.P18199224382840785380

`A026584(∑[8*n+5])`
-/

namespace A026591.P18199224382840785380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A026591.P18199224382840785380

/-! ## A026591.P2296802723388921621

`A000027(A026584(∑[a(n-1)+8]))` with `a(0)=5`
-/

namespace A026591.P2296802723388921621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5] fun n f1 =>
  f1 (n - 1) + 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A026584 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A026591.P2296802723388921621

/-!
# A026592: a(n) = T(2*n, n-2), where T is given by A026584.

The programs for A026592, there is no canonical definition to state claims against.
-/

/-! ## A026592.P609030951664792359

`A026584((2*n+5)²-n)`
-/

namespace A026592.P609030951664792359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 ((2 * n + 5) ^ 2 - n)

end

end A026592.P609030951664792359

/-! ## A026592.P13125233082347856546

`record[A026584(A059100(n)-A057979(n))]`
-/

namespace A026592.P13125233082347856546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 (A059100 n - A057979 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026592.P13125233082347856546

/-!
# A026593: a(n) = T(2*n-1, n-1), where T is given by A026584.

The programs for A026593, there is no canonical definition to state claims against.
-/

/-! ## A026593.P4367000393390161462

`A026595(Δ[n²])`
-/

namespace A026593.P4367000393390161462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026595 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A026593.P4367000393390161462

/-! ## A026593.P2510238911317572138

`A026584(A054552(n+1))`
-/

namespace A026593.P2510238911317572138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 (A054552 (n + 1)).toNat

end

end A026593.P2510238911317572138

/-! ## A026593.P11677661302531908961

`filter[A026595(n+2), A051067(#)]`
-/

namespace A026593.P11677661302531908961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026595 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A051067 (f1 j).toNat = 1) n)

end

end A026593.P11677661302531908961

/-!
# A026594: a(n) = T(2*n-1, n-2), where T is given by A026584.

The programs for A026594, there is no canonical definition to state claims against.
-/

/-! ## A026594.P7998793397701495831

`A026584((2*n+3)²+n+1)`
-/

namespace A026594.P7998793397701495831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 ((2 * n + 3) ^ 2 + (n + 1))

end

end A026594.P7998793397701495831

/-! ## A026594.P6488265958285437106

`record[A026584(A057979(n)+n²)]`
-/

namespace A026594.P6488265958285437106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 (A057979 n + (n ^ 2 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A026594.P6488265958285437106

/-!
# A026595: a(n) = T(n, floor(n/2)), where T is given by A026584.

The programs for A026595, there is no canonical definition to state claims against.
-/

/-! ## A026595.P12431830274099408662

`A026584(A266883(n))`
-/

namespace A026595.P12431830274099408662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026584 (A266883 n).toNat

end

end A026595.P12431830274099408662

/-!
# A026596: Row sums of A026584.

The programs for A026596, the canonical program `A026596.P14612794978039827362` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026596 has offset 0).

The definition of A026596 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 246 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A026596.P14612794978039827362

`abs(Δ[A026598(abs(1-n))])`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A026596

/-- `abs(Δ[A026598(abs(1-n))])` -/
def P14612794978039827362.Spec : Prop :=
  ∀ n, P14612794978039827362.a n = A026596 n

theorem P14612794978039827362.correct : P14612794978039827362.Spec := by
  intro n
  simp only [A026596]

end A026596

/-! ## A026596.P15158392917957011214

`(A026597(n)+A026585(n))/2`
-/

namespace A026596.P15158392917957011214
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026597 n + A026585 n : ℚ) / 2

end

end A026596.P15158392917957011214

namespace A026596

/-- `(A026597(n)+A026585(n))/2` -/
def P15158392917957011214.Spec : Prop :=
  ∀ n, P15158392917957011214.a n = (A026596 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15158392917957011214.correct : P15158392917957011214.Spec := by
  intro n
  simp only [A026596, Nat.add_sub_cancel, A026596.P15158392917957011214.a, A026596.P14612794978039827362.f1, A026596.P14612794978039827362.a, A026585, A026585.P12290631387767027037.a, A026597, A026597.P17476102495159940638.a, A026598, A026598.P5435309951989373761.a, A026569, A026569.P2055647038359389164.f1, A026569.P2055647038359389164.a, A026599, A026599.P2253976392170343130.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A026596

/-! ## A026596.P4024271383268603549

`(A026585(n)+A102446(n)-A052923(n))/2`
-/

namespace A026596.P4024271383268603549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026585 n + (A102446 n - A052923 n) : ℚ) / 2

end

end A026596.P4024271383268603549

namespace A026596

/-- `(A026585(n)+A102446(n)-A052923(n))/2` -/
def P4024271383268603549.Spec : Prop :=
  ∀ n, P4024271383268603549.a n = (A026596 n : ℚ)

end A026596

/-! ## A026596.P1336372533200169016

`(A026585(n)+gcd(A000038(n), A122112(n)))/2`
-/

namespace A026596.P1336372533200169016
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026585 n + (Int.gcd (A000038 n) (A122112 n) : ℤ) : ℚ) / 2

end

end A026596.P1336372533200169016

namespace A026596

/-- `(A026585(n)+gcd(A000038(n), A122112(n)))/2` -/
def P1336372533200169016.Spec : Prop :=
  ∀ n, P1336372533200169016.a n = (A026596 n : ℚ)

end A026596

/-! ## A026596.P10026583343386364948

`(A026585(n)+2*A006131(n)-A052923(n))/2`
-/

namespace A026596.P10026583343386364948
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026585 n + (2 * A006131 n - A052923 n) : ℚ) / 2

end

end A026596.P10026583343386364948

namespace A026596

/-- `(A026585(n)+2*A006131(n)-A052923(n))/2` -/
def P10026583343386364948.Spec : Prop :=
  ∀ n, P10026583343386364948.a n = (A026596 n : ℚ)

end A026596

/-!
# A026597: Expansion of (1+x)/(1-x-4*x^2).

The programs for A026597, the canonical program `A026597.P17476102495159940638` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026597 has offset 0).

The definition of A026597 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x)/(1-x-4x^2))` (program `A026597.P17476102495159940638`, by `A026597.P17476102495159940638.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A026597.P17476102495159940638

`ogf((1+x)/(1-x-4x^2))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A026597

/-- `ogf((1+x)/(1-x-4x^2))` -/
def P17476102495159940638.Spec : Prop :=
  ∀ n, P17476102495159940638.a n = A026597 n

theorem P17476102495159940638.correct : P17476102495159940638.Spec := by
  intro n
  simp only [A026597]

end A026597

/-! ## A026597.P14979581568017879328

`∑{#}[n, C(floor((2*n-#)/2), n-#)*4^floor(#/2)]`
-/

namespace A026597.P14979581568017879328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose ⌊((2 * n : ℤ) - (k : ℤ) : ℚ) / 2⌋.toNat ((n : ℤ) - (k : ℤ)).toNat : ℚ) * (4 : ℚ) ^ (⌊(k : ℚ) / 2⌋ : ℤ)

end

end A026597.P14979581568017879328

namespace A026597

/-- `∑{#}[n, C(floor((2*n-#)/2), n-#)*4^floor(#/2)]` -/
def P14979581568017879328.Spec : Prop :=
  ∀ n, P14979581568017879328.a n = (A026597 n : ℚ)

end A026597

/-! ## A026597.P839319794246758021

`4*a(n-2)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A026597.P839319794246758021
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * a (n - 2) + a (n - 1)

end

end A026597.P839319794246758021

namespace A026597

/-- `4*a(n-2)+a(n-1)` -/
def P839319794246758021.Spec : Prop :=
  ∀ n, (P839319794246758021.a n : ℤ) = A026597 n

/-- Found by the tactic `generating_function`. -/
theorem P839319794246758021.correct : P839319794246758021.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026597, Nat.add_sub_cancel, A026597.P839319794246758021.a, A026597.P17476102495159940638.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026597

/-! ## A026597.P8753506918293869589

`4*a(n-2)-floor(-a(n-1))` with `a(0)=1, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A026597.P8753506918293869589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * a (n - 2) - (-a (n - 1))

end

end A026597.P8753506918293869589

namespace A026597

/-- `4*a(n-2)-floor(-a(n-1))` -/
def P8753506918293869589.Spec : Prop :=
  ∀ n, P8753506918293869589.a n = A026597 n

/-- Found by the tactic `generating_function`. -/
theorem P8753506918293869589.correct : P8753506918293869589.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026597, Nat.add_sub_cancel, A026597.P8753506918293869589.a, A026597.P17476102495159940638.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026597

/-! ## A026597.P1613655979366618942

`abs(Δ[4*a(n-2)-a(n-1)])` with `a(0)=0, a(1)=1`
-/

namespace A026597.P1613655979366618942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  4 * f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A026597.P1613655979366618942

namespace A026597

/-- `abs(Δ[4*a(n-2)-a(n-1)])` -/
def P1613655979366618942.Spec : Prop :=
  ∀ n, P1613655979366618942.a n = A026597 n

end A026597

/-! ## A026597.P7676188663134199135

`a(n-1)+a(n-2)/(1/2)²` with `a(0)=1, a(1)=2`
-/

namespace A026597.P7676188663134199135
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + a (n - 2) / ((1 : ℚ) / 2) ^ 2

end

end A026597.P7676188663134199135

namespace A026597

/-- `a(n-1)+a(n-2)/(1/2)²` -/
def P7676188663134199135.Spec : Prop :=
  ∀ n, P7676188663134199135.a n = (A026597 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7676188663134199135.correct : P7676188663134199135.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026597, Nat.add_sub_cancel, A026597.P7676188663134199135.a, A026597.P17476102495159940638.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026597

/-! ## A026597.P3783070472520827114

`4-(4*(1-a(n-2))-a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A026597.P3783070472520827114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 - (4 * (1 - a (n - 2)) - a (n - 1))

end

end A026597.P3783070472520827114

namespace A026597

/-- `4-(4*(1-a(n-2))-a(n-1))` -/
def P3783070472520827114.Spec : Prop :=
  ∀ n, P3783070472520827114.a n = A026597 n

/-- Found by the tactic `generating_function`. -/
theorem P3783070472520827114.correct : P3783070472520827114.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026597, Nat.add_sub_cancel, A026597.P3783070472520827114.a, A026597.P17476102495159940638.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026597

/-! ## A026597.P7294805735746202454

`a(n-2)+a(n-2)+a(n-2)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A026597.P7294805735746202454
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + (a (n - 2) + (a (n - 2) + (a (n - 1) + a (n - 2))))

end

end A026597.P7294805735746202454

namespace A026597

/-- `a(n-2)+a(n-2)+a(n-2)+a(n-1)+a(n-2)` -/
def P7294805735746202454.Spec : Prop :=
  ∀ n, (P7294805735746202454.a n : ℤ) = A026597 n

/-- Found by the tactic `generating_function`. -/
theorem P7294805735746202454.correct : P7294805735746202454.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026597, Nat.add_sub_cancel, A026597.P7294805735746202454.a, A026597.P17476102495159940638.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026597

/-! ## A026597.P16008218418393958189

`abs(A122112(n))`
-/

namespace A026597.P16008218418393958189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A122112 n|

end

end A026597.P16008218418393958189

namespace A026597

/-- `abs(A122112(n))` -/
def P16008218418393958189.Spec : Prop :=
  ∀ n, P16008218418393958189.a n = A026597 n

end A026597

/-! ## A026597.P5627147177381047379

`A159612(n)+a(n-1)` with `a(0)=1`
-/

namespace A026597.P5627147177381047379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A159612 n + a (n - 1)

end

end A026597.P5627147177381047379

namespace A026597

/-- `A159612(n)+a(n-1)` -/
def P5627147177381047379.Spec : Prop :=
  ∀ n, P5627147177381047379.a n = A026597 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5627147177381047379.correct : P5627147177381047379.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026597] [A026597.P5627147177381047379.a, A026597.P17476102495159940638.a] [A159612, A159612.P7866160520777280370.a]

end A026597

/-! ## A026597.P8424486087329624243

`A277236(n)-(a(n-1)+a(n-1))` with `a(0)=1`
-/

namespace A026597.P8424486087329624243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A277236 n - (a (n - 1) + a (n - 1))

end

end A026597.P8424486087329624243

namespace A026597

/-- `A277236(n)-(a(n-1)+a(n-1))` -/
def P8424486087329624243.Spec : Prop :=
  ∀ n, P8424486087329624243.a n = A026597 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8424486087329624243.correct : P8424486087329624243.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026597] [A026597.P8424486087329624243.a, A026597.P17476102495159940638.a] [A277236, A277236.P16289241980516051603.a]

end A026597

/-! ## A026597.P2748592398776511345

`A102446(n)-A052923(n)`
-/

namespace A026597.P2748592398776511345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102446 n - A052923 n

end

end A026597.P2748592398776511345

namespace A026597

/-- `A102446(n)-A052923(n)` -/
def P2748592398776511345.Spec : Prop :=
  ∀ n, P2748592398776511345.a n = A026597 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2748592398776511345.correct : P2748592398776511345.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026597] [A026597.P2748592398776511345.a, A026597.P17476102495159940638.a] [A052923, A052923.P17748193723170042354.a, A102446, A102446.P4663528213397980581.a]

end A026597

/-! ## A026597.P3293184526573858737

`A183774(n)-A026581(n)`
-/

namespace A026597.P3293184526573858737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183774 n - A026581 n

end

end A026597.P3293184526573858737

namespace A026597

/-- `A183774(n)-A026581(n)` -/
def P3293184526573858737.Spec : Prop :=
  ∀ n, P3293184526573858737.a n = A026597 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3293184526573858737.correct : P3293184526573858737.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026597] [A026597.P3293184526573858737.a, A026597.P17476102495159940638.a] [A026581, A026581.P1232774146462448162.a, A183774, A183774.P2978237285844373184.a]

end A026597

/-! ## A026597.P10071431707988502578

`A033999(n)*A122112(n)`
-/

namespace A026597.P10071431707988502578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A122112 n

end

end A026597.P10071431707988502578

namespace A026597

/-- `A033999(n)*A122112(n)` -/
def P10071431707988502578.Spec : Prop :=
  ∀ n, P10071431707988502578.a n = A026597 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10071431707988502578.correct : P10071431707988502578.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026597] [A026597.P10071431707988502578.a, A026597.P17476102495159940638.a] [A033999, A033999.P17703899380244199787.a, A122112, A122112.P11408427923262638353.a]

end A026597

/-! ## A026597.P13861831038193963136

`gcd(A000038(n), A122112(n))`
-/

namespace A026597.P13861831038193963136
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A122112 n)

end

end A026597.P13861831038193963136

namespace A026597

/-- `gcd(A000038(n), A122112(n))` -/
def P13861831038193963136.Spec : Prop :=
  ∀ n, (P13861831038193963136.a n : ℤ) = A026597 n

end A026597

/-! ## A026597.P12203044129130553846

`lcm(A000034(n), A122112(n))`
-/

namespace A026597.P12203044129130553846
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 n) (A122112 n)

end

end A026597.P12203044129130553846

namespace A026597

/-- `lcm(A000034(n), A122112(n))` -/
def P12203044129130553846.Spec : Prop :=
  ∀ n, (P12203044129130553846.a n : ℤ) = A026597 n

end A026597

/-! ## A026597.P12993126403552442076

`(A026581(n)+A006131(n))/2`
-/

namespace A026597.P12993126403552442076
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026581 n + A006131 n : ℚ) / 2

end

end A026597.P12993126403552442076

namespace A026597

/-- `(A026581(n)+A006131(n))/2` -/
def P12993126403552442076.Spec : Prop :=
  ∀ n, P12993126403552442076.a n = (A026597 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12993126403552442076.correct : P12993126403552442076.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026597] [A026597.P12993126403552442076.a, A026597.P17476102495159940638.a] [A006131, A006131.P12045941891764013901.a, A026581, A026581.P1232774146462448162.a]

end A026597

/-! ## A026597.P12202944287609184242

`2*A026596(n)-A026585(n)`
-/

namespace A026597.P12202944287609184242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026596 n - A026585 n

end

end A026597.P12202944287609184242

namespace A026597

/-- `2*A026596(n)-A026585(n)` -/
def P12202944287609184242.Spec : Prop :=
  ∀ n, P12202944287609184242.a n = A026597 n

/-- Found by the tactic `unfold_references`. -/
theorem P12202944287609184242.correct : P12202944287609184242.Spec := by
  intro n
  simp only [A026597, Nat.add_sub_cancel, A026597.P12202944287609184242.a, A026597.P17476102495159940638.a, A026585, A026585.P12290631387767027037.a, A026596, A026596.P14612794978039827362.f1, A026596.P14612794978039827362.a, A026598, A026598.P5435309951989373761.a, A026569, A026569.P2055647038359389164.f1, A026569.P2055647038359389164.a, A026599, A026599.P2253976392170343130.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A026597

/-! ## A026597.P16222555583155071082

`2*A006131(n)-A052923(n)`
-/

namespace A026597.P16222555583155071082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006131 n - A052923 n

end

end A026597.P16222555583155071082

namespace A026597

/-- `2*A006131(n)-A052923(n)` -/
def P16222555583155071082.Spec : Prop :=
  ∀ n, P16222555583155071082.a n = A026597 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16222555583155071082.correct : P16222555583155071082.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026597] [A026597.P16222555583155071082.a, A026597.P17476102495159940638.a] [A006131, A006131.P12045941891764013901.a, A052923, A052923.P17748193723170042354.a]

end A026597

/-! ## A026597.P14475142062577208086

`A122112(n)/A087960(2*n)`
-/

namespace A026597.P14475142062577208086
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122112 n : ℚ) / (A087960 (2 * n) : ℚ)

end

end A026597.P14475142062577208086

namespace A026597

/-- `A122112(n)/A087960(2*n)` -/
def P14475142062577208086.Spec : Prop :=
  ∀ n, P14475142062577208086.a n = (A026597 n : ℚ)

end A026597

/-!
# A026598: a(n) = Sum_{i=0..n} Sum_{j=0..i} T(i,j), T given by A026584.

The programs for A026598, the canonical program `A026598.P5435309951989373761` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026598 has offset 0).

The definition of A026598 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 245 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A026598.P9028317421532134622

`∑[A026596(n)]`
-/

namespace A026598.P9028317421532134622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026596 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026598.P9028317421532134622

namespace A026598

/-- `∑[A026596(n)]` -/
def P9028317421532134622.Spec : Prop :=
  ∀ n, P9028317421532134622.a n = A026598 n

end A026598

/-! ## A026598.P5435309951989373761

`(A026599(n)+A026569(n))/2`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A026598

/-- `(A026599(n)+A026569(n))/2` -/
def P5435309951989373761.Spec : Prop :=
  ∀ n, P5435309951989373761.a n = (A026598 n : ℚ)

end A026598

/-! ## A026598.P17710812482564420185

`(A026569(n)+∑[A026597(n)])/2`
-/

namespace A026598.P17710812482564420185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026597 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A026569 n + ∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A026598.P17710812482564420185

namespace A026598

/-- `(A026569(n)+∑[A026597(n)])/2` -/
def P17710812482564420185.Spec : Prop :=
  ∀ n, P17710812482564420185.a n = (A026598 n : ℚ)

end A026598

/-! ## A026598.P8649419170516320654

`∑[(A026597(n)+A026585(n))/2]`
-/

namespace A026598.P8649419170516320654
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026597 n + A026585 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026598.P8649419170516320654

namespace A026598

/-- `∑[(A026597(n)+A026585(n))/2]` -/
def P8649419170516320654.Spec : Prop :=
  ∀ n, P8649419170516320654.a n = (A026598 n : ℚ)

end A026598

/-! ## A026598.P1276181981673382053

`a(n-1)+A026596(n)%A001671(n)` with `a(0)=1, a(1)=2`
-/

namespace A026598.P1276181981673382053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + Int.tmod (A026596 n) (A001671 n)

end

end A026598.P1276181981673382053

namespace A026598

/-- `a(n-1)+A026596(n)%A001671(n)` -/
def P1276181981673382053.Spec : Prop :=
  ∀ n, P1276181981673382053.a n = A026598 n

end A026598

/-!
# A026599: a(n) = Sum_{j=0..2*i, i=0..n} A026584(i,j).

The programs for A026599, the canonical program `A026599.P2253976392170343130` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A026599 has offset 0).

The definition of A026599 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A026599.P13102124775087964537

`ogf((1+x)/(1-2x-3x^2+4x^3))`
-/

namespace A026599.P13102124775087964537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -2, -3, 4] n

end

end A026599.P13102124775087964537

namespace A026599

/-- `ogf((1+x)/(1-2x-3x^2+4x^3))` -/
def P13102124775087964537.Spec : Prop :=
  ∀ n, P13102124775087964537.a n = A026599 n

/-- Found by the tactic `generating_function`. -/
theorem P13102124775087964537.correct : P13102124775087964537.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A026599, Nat.add_sub_cancel, A026599.P13102124775087964537.a, A026599.P2253976392170343130.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A026599

/-! ## A026599.P2253976392170343130

`2*a(n-1)+3*a(n-2)-4*a(n-3)` with `a(0)=1, a(1)=3, a(2)=9`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A026599

/-- `2*a(n-1)+3*a(n-2)-4*a(n-3)` -/
def P2253976392170343130.Spec : Prop :=
  ∀ n, P2253976392170343130.a n = A026599 n

theorem P2253976392170343130.correct : P2253976392170343130.Spec := by
  intro n
  simp only [A026599]

end A026599

/-! ## A026599.P6054832608736052155

`∑[4*a(n-2)+a(n-1)]` with `a(0)=1, a(1)=2`
-/

namespace A026599.P6054832608736052155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  4 * f1 (n - 2) + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026599.P6054832608736052155

namespace A026599

/-- `∑[4*a(n-2)+a(n-1)]` -/
def P6054832608736052155.Spec : Prop :=
  ∀ n, (P6054832608736052155.a n : ℤ) = A026599 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6054832608736052155.correct : P6054832608736052155.Spec := by
  sequence_tactic Tactics.keepers_merged [A026599] [A026599.P6054832608736052155.f1, A026599.P6054832608736052155.a, A026599.P2253976392170343130.a] []

end A026599

/-! ## A026599.P11837044960126876516

`2+4*a(n-2)+a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A026599.P11837044960126876516
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 + 4 * a (n - 2) + a (n - 1)

end

end A026599.P11837044960126876516

namespace A026599

/-- `2+4*a(n-2)+a(n-1)` -/
def P11837044960126876516.Spec : Prop :=
  ∀ n, (P11837044960126876516.a n : ℤ) = A026599 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11837044960126876516.correct : P11837044960126876516.Spec := by
  sequence_tactic Tactics.keepers_merged [A026599] [A026599.P11837044960126876516.a, A026599.P2253976392170343130.a] []

end A026599

/-! ## A026599.P11790468734870087993

`lcm(4, a(n-2))+a(n-1)+2` with `a(0)=1, a(1)=3`
-/

namespace A026599.P11790468734870087993
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  Nat.lcm 4 (a (n - 2)) + (a (n - 1) + 2)

end

end A026599.P11790468734870087993

namespace A026599

/-- `lcm(4, a(n-2))+a(n-1)+2` -/
def P11790468734870087993.Spec : Prop :=
  ∀ n, (P11790468734870087993.a n : ℤ) = A026599 n

end A026599

/-! ## A026599.P10669012149089127894

`∑[abs(Δ[4*a(n-2)-a(n-1)])]` with `a(0)=0, a(1)=1`
-/

namespace A026599.P10669012149089127894
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  4 * f2 (n - 2) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026599.P10669012149089127894

namespace A026599

/-- `∑[abs(Δ[4*a(n-2)-a(n-1)])]` -/
def P10669012149089127894.Spec : Prop :=
  ∀ n, P10669012149089127894.a n = A026599 n

end A026599

/-! ## A026599.P16660675397019760548

`or(3, 4*a(n-2))-(1-a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A026599.P16660675397019760548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  Int.lor 3 (4 * a (n - 2)) - (1 - a (n - 1))

end

end A026599.P16660675397019760548

namespace A026599

/-- `or(3, 4*a(n-2))-(1-a(n-1))` -/
def P16660675397019760548.Spec : Prop :=
  ∀ n, P16660675397019760548.a n = A026599 n

end A026599

/-! ## A026599.P9455053779052130257

`xor(3, 4*a(n-2))-(1-a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A026599.P9455053779052130257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  Int.xor 3 (4 * a (n - 2)) - (1 - a (n - 1))

end

end A026599.P9455053779052130257

namespace A026599

/-- `xor(3, 4*a(n-2))-(1-a(n-1))` -/
def P9455053779052130257.Spec : Prop :=
  ∀ n, P9455053779052130257.a n = A026599 n

end A026599

/-! ## A026599.P959569136676598126

`∑[5*a(n-2)-(a(n-2)-a(n-1))]` with `a(0)=1, a(1)=2`
-/

namespace A026599.P959569136676598126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  5 * f1 (n - 2) - (f1 (n - 2) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026599.P959569136676598126

namespace A026599

/-- `∑[5*a(n-2)-(a(n-2)-a(n-1))]` -/
def P959569136676598126.Spec : Prop :=
  ∀ n, P959569136676598126.a n = A026599 n

/-- Found by the tactic `keepers_merged`. -/
theorem P959569136676598126.correct : P959569136676598126.Spec := by
  sequence_tactic Tactics.keepers_merged [A026599] [A026599.P959569136676598126.f1, A026599.P959569136676598126.a, A026599.P2253976392170343130.a] []

end A026599

/-! ## A026599.P9492325116659157722

`∑[A026597(n)]`
-/

namespace A026599.P9492325116659157722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026597 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026599.P9492325116659157722

namespace A026599

/-- `∑[A026597(n)]` -/
def P9492325116659157722.Spec : Prop :=
  ∀ n, P9492325116659157722.a n = A026599 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9492325116659157722.correct : P9492325116659157722.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026599] [A026599.P9492325116659157722.f1, A026599.P9492325116659157722.a, A026599.P2253976392170343130.a] [A026597, A026597.P17476102495159940638.a]

end A026599

/-! ## A026599.P12432024189323406231

`∑[abs(A122112(n))]`
-/

namespace A026599.P12432024189323406231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A122112 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026599.P12432024189323406231

namespace A026599

/-- `∑[abs(A122112(n))]` -/
def P12432024189323406231.Spec : Prop :=
  ∀ n, P12432024189323406231.a n = A026599 n

end A026599

/-! ## A026599.P2829388826854833946

`∑[A102446(n)]-A006131(n)`
-/

namespace A026599.P2829388826854833946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102446 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A006131 n

end

end A026599.P2829388826854833946

namespace A026599

/-- `∑[A102446(n)]-A006131(n)` -/
def P2829388826854833946.Spec : Prop :=
  ∀ n, P2829388826854833946.a n = A026599 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2829388826854833946.correct : P2829388826854833946.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026599] [A026599.P2829388826854833946.f1, A026599.P2829388826854833946.a, A026599.P2253976392170343130.a] [A006131, A006131.P12045941891764013901.a, A102446, A102446.P4663528213397980581.a]

end A026599

/-! ## A026599.P16771896559206921409

`floor(A026581(n+1)/2)`
-/

namespace A026599.P16771896559206921409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A026581 (n + 1) : ℚ) / 2⌋

end

end A026599.P16771896559206921409

namespace A026599

/-- `floor(A026581(n+1)/2)` -/
def P16771896559206921409.Spec : Prop :=
  ∀ n, P16771896559206921409.a n = A026599 n

end A026599

/-! ## A026599.P9751728611071354340

`∑[A159612(n+2)/4]`
-/

namespace A026599.P9751728611071354340
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A159612 (n + 2) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026599.P9751728611071354340

namespace A026599

/-- `∑[A159612(n+2)/4]` -/
def P9751728611071354340.Spec : Prop :=
  ∀ n, P9751728611071354340.a n = (A026599 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9751728611071354340.correct : P9751728611071354340.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A026599] [A026599.P9751728611071354340.f1, A026599.P9751728611071354340.a, A026599.P2253976392170343130.a] [A159612, A159612.P7866160520777280370.a]

end A026599

/-! ## A026599.P16147129470168253746

`∑[A027286(n)/(n+1)]`
-/

namespace A026599.P16147129470168253746
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027286 n : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026599.P16147129470168253746

namespace A026599

/-- `∑[A027286(n)/(n+1)]` -/
def P16147129470168253746.Spec : Prop :=
  ∀ n, P16147129470168253746.a n = (A026599 n : ℚ)

end A026599

/-! ## A026599.P2159137242322051785

`∑[A208763(∑[n+1])]`
-/

namespace A026599.P2159137242322051785
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208763 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026599.P2159137242322051785

namespace A026599

/-- `∑[A208763(∑[n+1])]` -/
def P2159137242322051785.Spec : Prop :=
  ∀ n, P2159137242322051785.a n = A026599 n

end A026599

/-! ## A026599.P14451134746339301202

`∑[A208765(∑[n+1])]`
-/

namespace A026599.P14451134746339301202
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208765 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026599.P14451134746339301202

namespace A026599

/-- `∑[A208765(∑[n+1])]` -/
def P14451134746339301202.Spec : Prop :=
  ∀ n, P14451134746339301202.a n = A026599 n

end A026599

/-! ## A026599.P13133095931582990378

`∑[A208915(∑[n+1])]`
-/

namespace A026599.P13133095931582990378
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208915 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026599.P13133095931582990378

namespace A026599

/-- `∑[A208915(∑[n+1])]` -/
def P13133095931582990378.Spec : Prop :=
  ∀ n, P13133095931582990378.a n = A026599 n

end A026599

/-! ## A026599.P15447410264902817425

`∑[A208919(∑[n+1])]`
-/

namespace A026599.P15447410264902817425
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208919 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A026599.P15447410264902817425

namespace A026599

/-- `∑[A208919(∑[n+1])]` -/
def P15447410264902817425.Spec : Prop :=
  ∀ n, P15447410264902817425.a n = A026599 n

end A026599

