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
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C004
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C002
import Seq.B005.C001
import Seq.B006.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C005
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C010
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A211501: Number of -3..3 arrays x(i) of n+1 elements i=1..n+1 with x(i)+x(j), x(i+1)+x(j+1), -(x(i)+x(j+1)), and -(x(i+1)+x(j)) having one, two or three distinct values for every i<=n and j<=n.

The programs for A211501, there is no canonical definition to state claims against.
-/

/-! ## A211501.P6076150912364983478

`A211690(n+1)+A211445(n+1)-A211470(n+1)`
-/

namespace A211501.P6076150912364983478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211690 (n + 1) + A211445 (n + 1) - A211470 (n + 1)

end

end A211501.P6076150912364983478

/-!
# A211505: Number of solid standard Young tableaux of shape [[(3)^n],[3]].

The programs for A211505, there is no canonical definition to state claims against.
-/

/-! ## A211505.P5820694241405471837

`A214722(A167614(n+2))`
-/

namespace A211505.P5820694241405471837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214722 (A167614 (n + 2)).toNat

end

end A211505.P5820694241405471837

/-!
# A211508: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w^2=n-x*y.

The programs for A211508, there is no canonical definition to state claims against.
-/

/-! ## A211508.P1068369242667363043

`A394787(n)+A394786(n)`
-/

namespace A211508.P1068369242667363043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394787 n + A394786 n

end

end A211508.P1068369242667363043

/-! ## A211508.P15683053051120319319

`A393715(n)+A393714(n)`
-/

namespace A211508.P15683053051120319319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393715 n + A393714 n

end

end A211508.P15683053051120319319

/-! ## A211508.P17089827979710226597

`A393714(n)+A127238(n)*A291204(A181771(3*n+4))`
-/

namespace A211508.P17089827979710226597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393714 n + A127238 n * A291204 (A181771 (3 * n + 4)).toNat

end

end A211508.P17089827979710226597

/-!
# A211511: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w^2=2x*y.

The programs for A211511, there is no canonical definition to state claims against.
-/

/-! ## A211511.P11708287720820109011

`(A211423(n)-A016813(n))/4`
-/

namespace A211511.P11708287720820109011
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211423 n - A016813 n : ℚ) / 4

end

end A211511.P11708287720820109011

/-! ## A211511.P5598188572515845712

`A008624(A211423(n)-A008586(n))`
-/

namespace A211511.P5598188572515845712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (A211423 n - A008586 n).toNat

end

end A211511.P5598188572515845712

/-! ## A211511.P15481869346693595474

`A025480(A211423(n)-A008574(n))`
-/

namespace A211511.P15481869346693595474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A211423 n - A008574 n).toNat

end

end A211511.P15481869346693595474

/-! ## A211511.P8035859943359039263

`A110655(A211423(n)-A016813(n))`
-/

namespace A211511.P8035859943359039263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A211423 n - A016813 n).toNat

end

end A211511.P8035859943359039263

/-! ## A211511.P11127300230620644471

`A002265(A211423(n))-n`
-/

namespace A211511.P11127300230620644471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A211423 n).toNat - (n : ℤ)

end

end A211511.P11127300230620644471

/-! ## A211511.P6412874061478780149

`A110655(A211423(n)-1)-n`
-/

namespace A211511.P6412874061478780149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A211423 n - 1).toNat - (n : ℤ)

end

end A211511.P6412874061478780149

/-! ## A211511.P6059179803774294399

`A025480(A211423(n))-A025480(2*n)`
-/

namespace A211511.P6059179803774294399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A211423 n).toNat - A025480 (2 * n)

end

end A211511.P6059179803774294399

/-!
# A211512: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w^2=3x*y.

The programs for A211512, there is no canonical definition to state claims against.
-/

/-! ## A211512.P8580575262381462142

`(A211424(n)-A016813(n))/4`
-/

namespace A211512.P8580575262381462142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211424 n - A016813 n : ℚ) / 4

end

end A211512.P8580575262381462142

/-! ## A211512.P2233883381145132963

`floor((A211424(n)-A008586(n))/4)`
-/

namespace A211512.P2233883381145132963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A211424 n - A008586 n : ℚ) / 4⌋

end

end A211512.P2233883381145132963

/-! ## A211512.P15535900370294677023

`A008624(A211424(n)-A008586(n))`
-/

namespace A211512.P15535900370294677023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (A211424 n - A008586 n).toNat

end

end A211512.P15535900370294677023

/-! ## A211512.P5954769397548213443

`A002265(A211424(n))-n`
-/

namespace A211512.P5954769397548213443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A211424 n).toNat - (n : ℤ)

end

end A211512.P5954769397548213443

/-! ## A211512.P18345947820544440404

`A008621(A211424(n))-A000027(n+1)`
-/

namespace A211512.P18345947820544440404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A211424 n).toNat - A000027 (n + 1)

end

end A211512.P18345947820544440404

/-! ## A211512.P8909336052732967445

`(A004526(A211424(n))-A005843(n))/2`
-/

namespace A211512.P8909336052732967445
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004526 (A211424 n).toNat - A005843 n : ℚ) / 2

end

end A211512.P8909336052732967445

/-! ## A211512.P4009140156540273483

`A004526(A004526(A211424(n))-A005843(n))`
-/

namespace A211512.P4009140156540273483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A004526 (A211424 n).toNat - A005843 n).toNat

end

end A211512.P4009140156540273483

/-!
# A211513: Number of ordered triples (w,x,y) with all terms in {1,...,n} and 2*w^2=x*y.

The programs for A211513, there is no canonical definition to state claims against.
-/

/-! ## A211513.P12220238812071127971

`∑[2*A379830(n)]`
-/

namespace A211513.P12220238812071127971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A379830 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211513.P12220238812071127971

/-! ## A211513.P10594430186669307550

`A005843(∑[A379830(n)])`
-/

namespace A211513.P10594430186669307550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379830 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A211513.P10594430186669307550

/-! ## A211513.P12136089545890290835

`floor((A211426(n)-4*n)/4)`
-/

namespace A211513.P12136089545890290835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A211426 n - (4 * n : ℤ) : ℚ) / 4⌋

end

end A211513.P12136089545890290835

/-! ## A211513.P2403284335007308268

`A008624(A211426(n)-4*n)`
-/

namespace A211513.P2403284335007308268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (A211426 n - (4 * n : ℤ)).toNat

end

end A211513.P2403284335007308268

/-! ## A211513.P490680010380196559

`(A211426(n)-A016813(n))/4`
-/

namespace A211513.P490680010380196559
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211426 n - A016813 n : ℚ) / 4

end

end A211513.P490680010380196559

/-! ## A211513.P14365022786098937229

`A025480(A211426(n)-A008574(n))`
-/

namespace A211513.P14365022786098937229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A211426 n - A008574 n).toNat

end

end A211513.P14365022786098937229

/-! ## A211513.P16055358791627722798

`A110655(A211426(n)-A016813(n))`
-/

namespace A211513.P16055358791627722798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A211426 n - A016813 n).toNat

end

end A211513.P16055358791627722798

/-! ## A211513.P11904909476005207151

`A002265(A211426(n))-n`
-/

namespace A211513.P11904909476005207151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A211426 n).toNat - (n : ℤ)

end

end A211513.P11904909476005207151

/-! ## A211513.P12056530439107956033

`A110655(A211426(n)-1)-n`
-/

namespace A211513.P12056530439107956033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A211426 n - 1).toNat - (n : ℤ)

end

end A211513.P12056530439107956033

/-! ## A211513.P5074426610397966316

`A110655(A211426(n))+A001478(n+1)`
-/

namespace A211513.P5074426610397966316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A211426 n).toNat + A001478 (n + 1)

end

end A211513.P5074426610397966316

/-! ## A211513.P9961262217665914130

`A025480(A211426(n))-A004526(2*n)`
-/

namespace A211513.P9961262217665914130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A211426 n).toNat - A004526 (2 * n)

end

end A211513.P9961262217665914130

/-! ## A211513.P3964873054780319014

`A025480(A211426(n))-A025480(2*n)`
-/

namespace A211513.P3964873054780319014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A211426 n).toNat - A025480 (2 * n)

end

end A211513.P3964873054780319014

/-! ## A211513.P14987879865966132334

`A008621(A211426(n))-A004526(2*(n+1))`
-/

namespace A211513.P14987879865966132334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A211426 n).toNat - A004526 (2 * (n + 1))

end

end A211513.P14987879865966132334

/-!
# A211514: Number of ordered triples (w,x,y) with all terms in {1,...,n} and 3*w^2=x*y.

The programs for A211514, there is no canonical definition to state claims against.
-/

/-! ## A211514.P16551480398641508292

`(A211427(n)-A016813(n))/4`
-/

namespace A211514.P16551480398641508292
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211427 n - A016813 n : ℚ) / 4

end

end A211514.P16551480398641508292

/-! ## A211514.P17154887966139138637

`floor((A211427(n)-A008586(n))/4)`
-/

namespace A211514.P17154887966139138637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A211427 n - A008586 n : ℚ) / 4⌋

end

end A211514.P17154887966139138637

/-! ## A211514.P5997737931336542919

`A008624(A211427(n)-A008586(n))`
-/

namespace A211514.P5997737931336542919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (A211427 n - A008586 n).toNat

end

end A211514.P5997737931336542919

/-! ## A211514.P6414956675219871634

`A131508(A211427(n)-A008574(n))`
-/

namespace A211514.P6414956675219871634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131508 (A211427 n - A008574 n).toNat

end

end A211514.P6414956675219871634

/-! ## A211514.P3113149804511221479

`A004524(A211427(n)-A008574(n))/2`
-/

namespace A211514.P3113149804511221479
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004524 (A211427 n - A008574 n).toNat : ℚ) / 2

end

end A211514.P3113149804511221479

/-! ## A211514.P17359345203292144192

`A004526(A211427(n)-A008586(n))/2`
-/

namespace A211514.P17359345203292144192
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004526 (A211427 n - A008586 n).toNat : ℚ) / 2

end

end A211514.P17359345203292144192

/-! ## A211514.P16601249732645920419

`A002265(A211427(n))-n`
-/

namespace A211514.P16601249732645920419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A211427 n).toNat - (n : ℤ)

end

end A211514.P16601249732645920419

/-! ## A211514.P17475184355379525378

`A131508(A211427(n)+1)-n`
-/

namespace A211514.P17475184355379525378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131508 (A211427 n + 1).toNat - (n : ℤ)

end

end A211514.P17475184355379525378

/-!
# A211515: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w^3=x*y.

The programs for A211515, there is no canonical definition to state claims against.
-/

/-! ## A211515.P18004463302883466736

`A002265(A211429(n))-n`
-/

namespace A211515.P18004463302883466736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A211429 n).toNat - (n : ℤ)

end

end A211515.P18004463302883466736

/-! ## A211515.P8516102722587353049

`A110655(A211429(n)-1)-n`
-/

namespace A211515.P8516102722587353049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A211429 n - 1).toNat - (n : ℤ)

end

end A211515.P8516102722587353049

/-! ## A211515.P14453431388043579929

`(A211429(n)-A016813(n))/4`
-/

namespace A211515.P14453431388043579929
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211429 n - A016813 n : ℚ) / 4

end

end A211515.P14453431388043579929

/-! ## A211515.P17955172578031630949

`A110655(A211429(n)-A016813(n))`
-/

namespace A211515.P17955172578031630949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A211429 n - A016813 n).toNat

end

end A211515.P17955172578031630949

/-! ## A211515.P10181613114358987129

`A002265(A211429(n)%A016813(n))`
-/

namespace A211515.P10181613114358987129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (Int.tmod (A211429 n) (A016813 n)).toNat

end

end A211515.P10181613114358987129

/-! ## A211515.P4923256552413083823

`(A002265(A211429(n))+A000290(n))%(n+1)`
-/

namespace A211515.P4923256552413083823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002265 (A211429 n).toNat + A000290 n) (n + 1 : ℤ)

end

end A211515.P4923256552413083823

/-!
# A211516: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w^2=x+y.

The programs for A211516, the canonical program `A211516.P14176206433691756358` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211516 has offset 0).

The definition of A211516 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 971 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211516.P9058281972575481532

`A339183(n)+∑[2*A320278(n)]`
-/

namespace A211516.P9058281972575481532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A320278 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339183 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211516.P9058281972575481532

namespace A211516

/-- `A339183(n)+∑[2*A320278(n)]` -/
def P9058281972575481532.Spec : Prop :=
  ∀ n, P9058281972575481532.a n = A211516 n

end A211516

/-! ## A211516.P14176206433691756358

`A022554(2*n)-2*A022554(n)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A211516

/-- `A022554(2*n)-2*A022554(n)` -/
def P14176206433691756358.Spec : Prop :=
  ∀ n, P14176206433691756358.a n = A211516 n

theorem P14176206433691756358.correct : P14176206433691756358.Spec := by
  intro n
  simp only [A211516]

end A211516

/-! ## A211516.P12476028954000463368

`A339183(n)+A005843(∑[A320278(n)])`
-/

namespace A211516.P12476028954000463368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320278 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339183 n + A005843 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A211516.P12476028954000463368

namespace A211516

/-- `A339183(n)+A005843(∑[A320278(n)])` -/
def P12476028954000463368.Spec : Prop :=
  ∀ n, P12476028954000463368.a n = A211516 n

end A211516

/-! ## A211516.P1762009755834127860

`A022554(2*n)-A005843(A022554(n))`
-/

namespace A211516.P1762009755834127860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022554 (2 * n) - A005843 (A022554 n).toNat

end

end A211516.P1762009755834127860

namespace A211516

/-- `A022554(2*n)-A005843(A022554(n))` -/
def P1762009755834127860.Spec : Prop :=
  ∀ n, P1762009755834127860.a n = A211516 n

end A211516

/-! ## A211516.P18391287161067213390

`A327672(Δ[n²])-A004273(A327672(n+1))`
-/

namespace A211516.P18391287161067213390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327672 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - A004273 (A327672 (n + 1)).toNat

end

end A211516.P18391287161067213390

namespace A211516

/-- `A327672(Δ[n²])-A004273(A327672(n+1))` -/
def P18391287161067213390.Spec : Prop :=
  ∀ n, P18391287161067213390.a n = A211516 n

end A211516

/-! ## A211516.P8115676719221247913

`A065475(A327672(2*n+1))%A327672(n+1)`
-/

namespace A211516.P8115676719221247913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065475 (A327672 (2 * n + 1)).toNat) (A327672 (n + 1))

end

end A211516.P8115676719221247913

namespace A211516

/-- `A065475(A327672(2*n+1))%A327672(n+1)` -/
def P8115676719221247913.Spec : Prop :=
  ∀ n, P8115676719221247913.a n = A211516 n

end A211516

/-!
# A211517: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w^3=(x+y)^2.

The programs for A211517, the canonical program `A211517.P17636450596556737059` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211517 has offset 0).

The definition of A211517 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1007 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211517.P17636450596556737059

`A031876(2*n)-A005843(A031876(n))`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A211517

/-- `A031876(2*n)-A005843(A031876(n))` -/
def P17636450596556737059.Spec : Prop :=
  ∀ n, P17636450596556737059.a n = A211517 n

theorem P17636450596556737059.correct : P17636450596556737059.Spec := by
  intro n
  simp only [A211517]

end A211517

/-! ## A211517.P11533603814217195838

`A031876(A004277(n))-A004277(A031876(n))`
-/

namespace A211517.P11533603814217195838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031876 (A004277 n).toNat - A004277 (A031876 n).toNat

end

end A211517.P11533603814217195838

namespace A211517

/-- `A031876(A004277(n))-A004277(A031876(n))` -/
def P11533603814217195838.Spec : Prop :=
  ∀ n, P11533603814217195838.a n = A211517 n

end A211517

/-!
# A211519: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w=2x-3y.

The programs for A211519, the canonical program `A211519.P10520210630129682767` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211519 has offset 1).

The definition of A211519 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211519.P10520210630129682767

`floor(n²/4)+floor((n-1)/3)+1`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211519

/-- `floor(n²/4)+floor((n-1)/3)+1` -/
def P10520210630129682767.Spec : Prop :=
  ∀ n, P10520210630129682767.a n = A211519 (n + 1)

theorem P10520210630129682767.correct : P10520210630129682767.Spec := by
  intro n
  simp only [A211519, Nat.add_sub_cancel]

end A211519

/-! ## A211519.P5047601095141397978

`ogf((x+x^2+x^4)/(1-x-x^2+x^4+x^5-x^6))`
-/

namespace A211519.P5047601095141397978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 0, 1] [1, -1, -1, 0, 1, 1, -1] n

end

end A211519.P5047601095141397978

namespace A211519

/-- `ogf((x+x^2+x^4)/(1-x-x^2+x^4+x^5-x^6))` -/
def P5047601095141397978.Spec : Prop :=
  ∀ n, P5047601095141397978.a n = A211519 (n + 1)

end A211519

/-! ## A211519.P12580636629521048476

`a(n-1)+a(n-2)-a(n-4)-a(n-5)+a(n-6)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=6, a(5)=8`
-/

namespace A211519.P12580636629521048476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2, 3, 6, 8] fun n a =>
  a (n - 1) + a (n - 2) - a (n - 4) - a (n - 5) + a (n - 6)

end

end A211519.P12580636629521048476

namespace A211519

/-- `a(n-1)+a(n-2)-a(n-4)-a(n-5)+a(n-6)` -/
def P12580636629521048476.Spec : Prop :=
  ∀ n, P12580636629521048476.a n = A211519 (n + 1)

end A211519

/-! ## A211519.P16057039335242127220

`∑[floor(n/2)+∑[n]%3]`
-/

namespace A211519.P16057039335242127220
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ + (((∑ j ∈ Finset.range (n + 1), f2 j) % 3 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211519.P16057039335242127220

namespace A211519

/-- `∑[floor(n/2)+∑[n]%3]` -/
def P16057039335242127220.Spec : Prop :=
  ∀ n, P16057039335242127220.a n = A211519 (n + 1)

end A211519

/-! ## A211519.P6669163147533290189

`∑[a(n-3)+gcd(2, n)]` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A211519.P6669163147533290189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n f1 =>
  f1 (n - 3) + Nat.gcd 2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211519.P6669163147533290189

namespace A211519

/-- `∑[a(n-3)+gcd(2, n)]` -/
def P6669163147533290189.Spec : Prop :=
  ∀ n, (P6669163147533290189.a n : ℤ) = A211519 (n + 1)

end A211519

/-! ## A211519.P2683398879840875167

`floor(∑[a(n-2)+3]/3)` with `a(0)=2, a(1)=1, a(2)=4`
-/

namespace A211519.P2683398879840875167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 4] fun n f1 =>
  f1 (n - 2) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 3⌋

end

end A211519.P2683398879840875167

namespace A211519

/-- `floor(∑[a(n-2)+3]/3)` -/
def P2683398879840875167.Spec : Prop :=
  ∀ n, P2683398879840875167.a n = A211519 (n + 1)

end A211519

/-! ## A211519.P13834581828069500854

`floor((∑[8/12+and(n, -2)]+1)/2)`
-/

namespace A211519.P13834581828069500854
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 : ℚ) / 12 + (Int.land (n : ℤ) (-2) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(∑ j ∈ Finset.range (n + 1), f1 j + 1) / 2⌋

end

end A211519.P13834581828069500854

namespace A211519

/-- `floor((∑[8/12+and(n, -2)]+1)/2)` -/
def P13834581828069500854.Spec : Prop :=
  ∀ n, P13834581828069500854.a n = A211519 (n + 1)

end A211519

/-! ## A211519.P14789232188609794119

`ceil((∑[floor(n/2)+or(1, n)]-1)/3)`
-/

namespace A211519.P14789232188609794119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ + (Nat.lor 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j - 1 : ℤ) : ℚ) / 3⌉

end

end A211519.P14789232188609794119

namespace A211519

/-- `ceil((∑[floor(n/2)+or(1, n)]-1)/3)` -/
def P14789232188609794119.Spec : Prop :=
  ∀ n, P14789232188609794119.a n = A211519 (n + 1)

end A211519

/-! ## A211519.P13512541729911563862

`∑[floor((gcd(n+2, n-1)+n-1)/2)]`
-/

namespace A211519.P13512541729911563862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((Int.gcd (n + 2 : ℤ) ((n : ℤ) - 1) : ℤ) + ((n : ℤ) - 1) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211519.P13512541729911563862

namespace A211519

/-- `∑[floor((gcd(n+2, n-1)+n-1)/2)]` -/
def P13512541729911563862.Spec : Prop :=
  ∀ n, P13512541729911563862.a n = A211519 (n + 1)

end A211519

/-! ## A211519.P16778364920346851483

`∑[floor(a(n-2))]+a(n-3)-1` with `a(0)=0, a(1)=1, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A211519.P16778364920346851483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + a (n - 3) - 1

end

end A211519.P16778364920346851483

namespace A211519

/-- `∑[floor(a(n-2))]+a(n-3)-1` -/
def P16778364920346851483.Spec : Prop :=
  ∀ n, P16778364920346851483.a n = A211519 (n + 1)

end A211519

/-!
# A211520: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w + 4y = 2x.

The programs for A211520, the canonical program `A211520.P18064536734075436141` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211520 has offset 0).

The definition of A211520 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211520.P13732034895256079328

`ogf((x^3+x^4+x^6)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`
-/

namespace A211520.P13732034895256079328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 1, 1, 0, 1] [1, -1, -1, 1, -1, 1, 1, -1] n

end

end A211520.P13732034895256079328

namespace A211520

/-- `ogf((x^3+x^4+x^6)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))` -/
def P13732034895256079328.Spec : Prop :=
  ∀ n, P13732034895256079328.a n = A211520 n

end A211520

/-! ## A211520.P18064536734075436141

`floor((n-1)²/4)-floor((n-1)/4)*floor((n+1)/4)`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211520

/-- `floor((n-1)²/4)-floor((n-1)/4)*floor((n+1)/4)` -/
def P18064536734075436141.Spec : Prop :=
  ∀ n, P18064536734075436141.a n = A211520 n

theorem P18064536734075436141.correct : P18064536734075436141.Spec := by
  intro n
  simp only [A211520]

end A211520

/-! ## A211520.P10859812553774075586

`∑{#}[floor(n/2)-1, floor((n-(#+1))/2)]`
-/

namespace A211520.P10859812553774075586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ⌊((n : ℤ) - (k + 1 : ℤ) : ℚ) / 2⌋

end

end A211520.P10859812553774075586

namespace A211520

/-- `∑{#}[floor(n/2)-1, floor((n-(#+1))/2)]` -/
def P10859812553774075586.Spec : Prop :=
  ∀ n, P10859812553774075586.a n = A211520 n

end A211520

/-! ## A211520.P6195433602817024525

`round((comp[∑[n%2]*3]-2)²/12)`
-/

namespace A211520.P6195433602817024525
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - 2) ^ 2 : ℚ) / 12)

end

end A211520.P6195433602817024525

namespace A211520

/-- `round((comp[∑[n%2]*3]-2)²/12)` -/
def P6195433602817024525.Spec : Prop :=
  ∀ n, P6195433602817024525.a n = A211520 n

end A211520

/-! ## A211520.P12211487512789916539

`A069905(comp[3*n+4])`
-/

namespace A211520.P12211487512789916539
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069905 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A211520.P12211487512789916539

namespace A211520

/-- `A069905(comp[3*n+4])` -/
def P12211487512789916539.Spec : Prop :=
  ∀ n, P12211487512789916539.a n = A211520 n

end A211520

/-! ## A211520.P12177896055509608128

`A211540(comp[3*n])`
-/

namespace A211520.P12177896055509608128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211540 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A211520.P12177896055509608128

namespace A211520

/-- `A211540(comp[3*n])` -/
def P12177896055509608128.Spec : Prop :=
  ∀ n, P12177896055509608128.a n = A211520 n

end A211520

/-! ## A211520.P7535305455773066773

`A008743(A047241(n+1))`
-/

namespace A211520.P7535305455773066773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008743 (A047241 (n + 1)).toNat

end

end A211520.P7535305455773066773

namespace A211520

/-- `A008743(A047241(n+1))` -/
def P7535305455773066773.Spec : Prop :=
  ∀ n, P7535305455773066773.a n = A211520 n

end A211520

/-! ## A211520.P16115068315297902380

`A005044(A229489(n+1))`
-/

namespace A211520.P16115068315297902380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 (A229489 (n + 1)).toNat

end

end A211520.P16115068315297902380

namespace A211520

/-- `A005044(A229489(n+1))` -/
def P16115068315297902380.Spec : Prop :=
  ∀ n, P16115068315297902380.a n = A211520 n

end A211520

/-!
# A211521: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w + 2x = 4y.

The programs for A211521, the canonical program `A211521.P17709845765463481430` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211521 has offset 0).

The definition of A211521 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211521.P17709845765463481430

`ogf((x^2+x^3+x^4+x^6)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211521

/-- `ogf((x^2+x^3+x^4+x^6)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))` -/
def P17709845765463481430.Spec : Prop :=
  ∀ n, P17709845765463481430.a n = A211521 n

theorem P17709845765463481430.correct : P17709845765463481430.Spec := by
  intro n
  simp only [A211521]

end A211521

/-! ## A211521.P12439722993882468422

`ceil(n/2*floor(n/2))`
-/

namespace A211521.P12439722993882468422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2 * (⌊(n : ℚ) / 2⌋ : ℚ)⌉

end

end A211521.P12439722993882468422

namespace A211521

/-- `ceil(n/2*floor(n/2))` -/
def P12439722993882468422.Spec : Prop :=
  ∀ n, P12439722993882468422.a n = A211521 n

end A211521

/-! ## A211521.P771990623832581769

`round((n-1)*or(1, n)/4)`
-/

namespace A211521.P771990623832581769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n : ℤ) - 1 : ℚ) * ((Nat.lor 1 n : ℚ) / 4))

end

end A211521.P771990623832581769

namespace A211521

/-- `round((n-1)*or(1, n)/4)` -/
def P771990623832581769.Spec : Prop :=
  ∀ n, P771990623832581769.a n = A211521 n

end A211521

/-! ## A211521.P12951559393699909815

`round((n-n%2)*n/4)`
-/

namespace A211521.P12951559393699909815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n : ℤ) - ((n % 2 : ℕ) : ℤ) : ℚ) * ((n : ℚ) / 4))

end

end A211521.P12951559393699909815

namespace A211521

/-- `round((n-n%2)*n/4)` -/
def P12951559393699909815.Spec : Prop :=
  ∀ n, P12951559393699909815.a n = A211521 n

end A211521

/-! ## A211521.P8786751530548035151

`floor((2+n*and(n, -2))/4)`
-/

namespace A211521.P8786751530548035151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 + (n : ℤ) * Int.land (n : ℤ) (-2) : ℚ) / 4⌋

end

end A211521.P8786751530548035151

namespace A211521

/-- `floor((2+n*and(n, -2))/4)` -/
def P8786751530548035151.Spec : Prop :=
  ∀ n, P8786751530548035151.a n = A211521 n

end A211521

/-! ## A211521.P10509478170700105489

`floor((∑[n]+1-gcd(n, ∑[n]))/2)`
-/

namespace A211521.P10509478170700105489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (1 - (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j) : ℤ)) : ℚ) / 2⌋

end

end A211521.P10509478170700105489

namespace A211521

/-- `floor((∑[n]+1-gcd(n, ∑[n]))/2)` -/
def P10509478170700105489.Spec : Prop :=
  ∀ n, P10509478170700105489.a n = A211521 n

end A211521

/-! ## A211521.P18178226526894390554

`(or(1, 1+n*floor(n/2))-1)/2`
-/

namespace A211521.P18178226526894390554
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor 1 (1 + (n : ℤ) * ⌊(n : ℚ) / 2⌋) - 1 : ℚ) / 2

end

end A211521.P18178226526894390554

namespace A211521

/-- `(or(1, 1+n*floor(n/2))-1)/2` -/
def P18178226526894390554.Spec : Prop :=
  ∀ n, P18178226526894390554.a n = (A211521 n : ℚ)

end A211521

/-! ## A211521.P13415692383637430294

`floor((∑[lcm(n+1, n-1)]+n)/(n+2))`
-/

namespace A211521.P13415692383637430294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j + n : ℕ) : ℚ) / (n + 2 : ℚ)⌋

end

end A211521.P13415692383637430294

namespace A211521

/-- `floor((∑[lcm(n+1, n-1)]+n)/(n+2))` -/
def P13415692383637430294.Spec : Prop :=
  ∀ n, P13415692383637430294.a n = A211521 n

end A211521

/-! ## A211521.P5829733838496416615

`a(n-2)-gcd(3-n, a(n-1))+n` with `a(0)=0, a(1)=0`
-/

namespace A211521.P5829733838496416615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  a (n - 2) - (Int.gcd (3 - (n : ℤ)) (a (n - 1)) : ℤ) + (n : ℤ)

end

end A211521.P5829733838496416615

namespace A211521

/-- `a(n-2)-gcd(3-n, a(n-1))+n` -/
def P5829733838496416615.Spec : Prop :=
  ∀ n, P5829733838496416615.a n = A211521 n

end A211521

/-! ## A211521.P13091021434874247085

`round(n*A004526(n)/2)`
-/

namespace A211521.P13091021434874247085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n : ℤ) * A004526 n : ℚ) / 2)

end

end A211521.P13091021434874247085

namespace A211521

/-- `round(n*A004526(n)/2)` -/
def P13091021434874247085.Spec : Prop :=
  ∀ n, P13091021434874247085.a n = A211521 n

end A211521

/-! ## A211521.P6270105585431438532

`A082643(n-1)-a(n-1)` with `a(0)=0`
-/

namespace A211521.P6270105585431438532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A082643 (n - 1) - a (n - 1)

end

end A211521.P6270105585431438532

namespace A211521

/-- `A082643(n-1)-a(n-1)` -/
def P6270105585431438532.Spec : Prop :=
  ∀ n, P6270105585431438532.a n = A211521 n

end A211521

/-! ## A211521.P13574303537677257204

`floor(((n-1)*A109613(n)+2)/4)`
-/

namespace A211521.P13574303537677257204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((n : ℤ) - 1) * A109613 n + 2 : ℚ) / 4⌋

end

end A211521.P13574303537677257204

namespace A211521

/-- `floor(((n-1)*A109613(n)+2)/4)` -/
def P13574303537677257204.Spec : Prop :=
  ∀ n, P13574303537677257204.a n = A211521 n

end A211521

/-! ## A211521.P14522895840604155327

`floor((n*A028242(or(1, n))+1)/2)`
-/

namespace A211521.P14522895840604155327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) * A028242 (Nat.lor 1 n) + 1 : ℚ) / 2⌋

end

end A211521.P14522895840604155327

namespace A211521

/-- `floor((n*A028242(or(1, n))+1)/2)` -/
def P14522895840604155327.Spec : Prop :=
  ∀ n, P14522895840604155327.a n = A211521 n

end A211521

/-! ## A211521.P17653495144704785351

`round((n+3-(A049636(n)-n))*n/2)`
-/

namespace A211521.P17653495144704785351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n + 3 : ℤ) - (A049636 n - (n : ℤ)) : ℚ) * ((n : ℚ) / 2))

end

end A211521.P17653495144704785351

namespace A211521

/-- `round((n+3-(A049636(n)-n))*n/2)` -/
def P17653495144704785351.Spec : Prop :=
  ∀ n, P17653495144704785351.a n = A211521 n

end A211521

/-! ## A211521.P11512875725403027540

`A211541(n)+A069905(n)`
-/

namespace A211521.P11512875725403027540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211541 n + A069905 n

end

end A211521.P11512875725403027540

namespace A211521

/-- `A211541(n)+A069905(n)` -/
def P11512875725403027540.Spec : Prop :=
  ∀ n, P11512875725403027540.a n = A211521 n

end A211521

/-! ## A211521.P5019287324470608111

`A104563(n)-A302406(n)`
-/

namespace A211521.P5019287324470608111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104563 n - A302406 n

end

end A211521.P5019287324470608111

namespace A211521

/-- `A104563(n)-A302406(n)` -/
def P5019287324470608111.Spec : Prop :=
  ∀ n, P5019287324470608111.a n = A211521 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5019287324470608111.correct : P5019287324470608111.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211521, Nat.add_sub_cancel, A211521.P5019287324470608111.a, A211521.P17709845765463481430.a, A104563, A104563.P2588928169929013683.a, A302406, A302406.P3731408639943378739.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1, 1, 1, 0, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 1, 0, 0, 2] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A211521

/-! ## A211521.P4742397630099859785

`∑[A004526(n)²]-A011894(n)`
-/

namespace A211521.P4742397630099859785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A011894 n

end

end A211521.P4742397630099859785

namespace A211521

/-- `∑[A004526(n)²]-A011894(n)` -/
def P4742397630099859785.Spec : Prop :=
  ∀ n, P4742397630099859785.a n = A211521 n

end A211521

/-! ## A211521.P15147238376035946966

`A198442(n+1)-A226107(n+1)`
-/

namespace A211521.P15147238376035946966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198442 (n + 1) - A226107 (n + 1)

end

end A211521.P15147238376035946966

namespace A211521

/-- `A198442(n+1)-A226107(n+1)` -/
def P15147238376035946966.Spec : Prop :=
  ∀ n, P15147238376035946966.a n = A211521 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15147238376035946966.correct : P15147238376035946966.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211521, Nat.add_sub_cancel, A211521.P15147238376035946966.a, A211521.P17709845765463481430.a, A198442, A198442.P1653336753655397072.a, A226107, A226107.P16233036213944861701.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1, 1, 1, 0, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A211521

/-! ## A211521.P8518957610696245138

`A002620(n)-A004526(A057979(n))`
-/

namespace A211521.P8518957610696245138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 n - A004526 (A057979 n).toNat

end

end A211521.P8518957610696245138

namespace A211521

/-- `A002620(n)-A004526(A057979(n))` -/
def P8518957610696245138.Spec : Prop :=
  ∀ n, P8518957610696245138.a n = A211521 n

end A211521

/-! ## A211521.P14246987011827536894

`A004526(A152271(n))+A004526(n)²`
-/

namespace A211521.P14246987011827536894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A152271 n).toNat + A004526 n ^ 2

end

end A211521.P14246987011827536894

namespace A211521

/-- `A004526(A152271(n))+A004526(n)²` -/
def P14246987011827536894.Spec : Prop :=
  ∀ n, P14246987011827536894.a n = A211521 n

end A211521

/-!
# A211522: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w + 5y = 2x.

The programs for A211522, the canonical program `A211522.P17876702119879133638` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211522 has offset 0).

The definition of A211522 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211522.P17876702119879133638

`ogf((x^3+x^4+x^7)/(1-x-x^2+x^3-x^5+x^6+x^7-x^8))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211522

/-- `ogf((x^3+x^4+x^7)/(1-x-x^2+x^3-x^5+x^6+x^7-x^8))` -/
def P17876702119879133638.Spec : Prop :=
  ∀ n, P17876702119879133638.a n = A211522 n

theorem P17876702119879133638.correct : P17876702119879133638.Spec := by
  intro n
  simp only [A211522]

end A211522

/-! ## A211522.P12411914960919401341

`∑[ceil(3*n/2)%comp[6*n]]`
-/

namespace A211522.P12411914960919401341
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈3 * ((n : ℚ) / 2)⌉ (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211522.P12411914960919401341

namespace A211522

/-- `∑[ceil(3*n/2)%comp[6*n]]` -/
def P12411914960919401341.Spec : Prop :=
  ∀ n, P12411914960919401341.a n = A211522 n

end A211522

/-! ## A211522.P11132737349790925254

`floor(∑[a(n-2)+3]/5)` with `a(0)=2, a(1)=1, a(2)=0`
-/

namespace A211522.P11132737349790925254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 0] fun n f1 =>
  f1 (n - 2) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 5⌋

end

end A211522.P11132737349790925254

namespace A211522

/-- `floor(∑[a(n-2)+3]/5)` -/
def P11132737349790925254.Spec : Prop :=
  ∀ n, P11132737349790925254.a n = A211522 n

end A211522

/-! ## A211522.P4607572752664309027

`∑[A286716(abs(1-n))]`
-/

namespace A211522.P4607572752664309027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286716 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211522.P4607572752664309027

namespace A211522

/-- `∑[A286716(abs(1-n))]` -/
def P4607572752664309027.Spec : Prop :=
  ∀ n, P4607572752664309027.a n = A211522 n

end A211522

/-! ## A211522.P15011332339939772792

`∑[n-A110532(n)]-n`
-/

namespace A211522.P15011332339939772792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A110532 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A211522.P15011332339939772792

namespace A211522

/-- `∑[n-A110532(n)]-n` -/
def P15011332339939772792.Spec : Prop :=
  ∀ n, P15011332339939772792.a n = A211522 n

end A211522

/-! ## A211522.P7044954570886232145

`A286716(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A211522.P7044954570886232145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A286716 (n - 1) + a (n - 1)

end

end A211522.P7044954570886232145

namespace A211522

/-- `A286716(n-1)+a(n-1)` -/
def P7044954570886232145.Spec : Prop :=
  ∀ n, P7044954570886232145.a n = A211522 n

end A211522

/-! ## A211522.P4855696743995265751

`∑[floor(A065033(n)-(n+1)/5)]`
-/

namespace A211522.P4855696743995265751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A065033 n : ℚ) - (n + 1 : ℚ) / 5⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211522.P4855696743995265751

namespace A211522

/-- `∑[floor(A065033(n)-(n+1)/5)]` -/
def P4855696743995265751.Spec : Prop :=
  ∀ n, P4855696743995265751.a n = A211522 n

end A211522

/-! ## A211522.P3046630789002673183

`A211543(n)+A069905(n)`
-/

namespace A211522.P3046630789002673183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211543 n + A069905 n

end

end A211522.P3046630789002673183

namespace A211522

/-- `A211543(n)+A069905(n)` -/
def P3046630789002673183.Spec : Prop :=
  ∀ n, P3046630789002673183.a n = A211522 n

end A211522

/-! ## A211522.P6514542095425086325

`∑[A286716(n)]-A286716(n)`
-/

namespace A211522.P6514542095425086325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286716 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A286716 n

end

end A211522.P6514542095425086325

namespace A211522

/-- `∑[A286716(n)]-A286716(n)` -/
def P6514542095425086325.Spec : Prop :=
  ∀ n, P6514542095425086325.a n = A211522 n

end A211522

/-! ## A211522.P11980839506741770353

`∑[A065033(n)-A065033(A130497(n))]`
-/

namespace A211522.P11980839506741770353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 n - A065033 (A130497 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211522.P11980839506741770353

namespace A211522

/-- `∑[A065033(n)-A065033(A130497(n))]` -/
def P11980839506741770353.Spec : Prop :=
  ∀ n, P11980839506741770353.a n = A211522 n

end A211522

/-! ## A211522.P4200526300284917991

`A211521(n)+A211543(n)-A211541(n)`
-/

namespace A211522.P4200526300284917991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211521 n + (A211543 n - A211541 n)

end

end A211522.P4200526300284917991

namespace A211522

/-- `A211521(n)+A211543(n)-A211541(n)` -/
def P4200526300284917991.Spec : Prop :=
  ∀ n, P4200526300284917991.a n = A211522 n

end A211522

/-! ## A211522.P7702438269835009184

`∑[A004526(n)-A002266(n)]-A004526(n)`
-/

namespace A211522.P7702438269835009184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n - A002266 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A004526 n

end

end A211522.P7702438269835009184

namespace A211522

/-- `∑[A004526(n)-A002266(n)]-A004526(n)` -/
def P7702438269835009184.Spec : Prop :=
  ∀ n, P7702438269835009184.a n = A211522 n

end A211522

/-! ## A211522.P17911321730423221517

`A002266(n+1)+A077043(n)-A332410(n)`
-/

namespace A211522.P17911321730423221517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (n + 1) + (A077043 n - A332410 n)

end

end A211522.P17911321730423221517

namespace A211522

/-- `A002266(n+1)+A077043(n)-A332410(n)` -/
def P17911321730423221517.Spec : Prop :=
  ∀ n, P17911321730423221517.a n = A211522 n

end A211522

/-! ## A211522.P14056102340457120003

`∑[A002266(A267182(n)+n)]`
-/

namespace A211522.P14056102340457120003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (A267182 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211522.P14056102340457120003

namespace A211522

/-- `∑[A002266(A267182(n)+n)]` -/
def P14056102340457120003.Spec : Prop :=
  ∀ n, P14056102340457120003.a n = A211522 n

end A211522

/-! ## A211522.P13026033695437452240

`∑[A002266(A267182(3*n))]`
-/

namespace A211522.P13026033695437452240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (A267182 (3 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211522.P13026033695437452240

namespace A211522

/-- `∑[A002266(A267182(3*n))]` -/
def P13026033695437452240.Spec : Prop :=
  ∀ n, P13026033695437452240.a n = A211522 n

end A211522

/-! ## A211522.P9295181236476403085

`∑[A008616(3*(n+1))]-n`
-/

namespace A211522.P9295181236476403085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A211522.P9295181236476403085

namespace A211522

/-- `∑[A008616(3*(n+1))]-n` -/
def P9295181236476403085.Spec : Prop :=
  ∀ n, P9295181236476403085.a n = A211522 n

end A211522

/-! ## A211522.P7015165134317949159

`A025795(3*(n+1))-(n+1)`
-/

namespace A211522.P7015165134317949159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025795 (3 * (n + 1)) - (n + 1 : ℤ)

end

end A211522.P7015165134317949159

namespace A211522

/-- `A025795(3*(n+1))-(n+1)` -/
def P7015165134317949159.Spec : Prop :=
  ∀ n, P7015165134317949159.a n = A211522 n

end A211522

/-! ## A211522.P4064718609026112478

`A008682(A091361(n+1))`
-/

namespace A211522.P4064718609026112478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008682 (A091361 (n + 1)).toNat

end

end A211522.P4064718609026112478

namespace A211522

/-- `A008682(A091361(n+1))` -/
def P4064718609026112478.Spec : Prop :=
  ∀ n, P4064718609026112478.a n = A211522 n

end A211522

/-! ## A211522.P8230217124462334649

`A002266(A077043(n)+1)-A002266(n)`
-/

namespace A211522.P8230217124462334649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (A077043 n + 1).toNat - A002266 n

end

end A211522.P8230217124462334649

namespace A211522

/-- `A002266(A077043(n)+1)-A002266(n)` -/
def P8230217124462334649.Spec : Prop :=
  ∀ n, P8230217124462334649.a n = A211522 n

end A211522

/-!
# A211523: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w+2x=5y.

The programs for A211523, the canonical program `A211523.P11786509047202782690` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211523 has offset 0).

The definition of A211523 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211523.P12278803018443057443

`ogf((x^2+x^4-x^5+x^6)/(1-2x+x^2-x^5+2x^6-x^7))`
-/

namespace A211523.P12278803018443057443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 0, 1, -1, 1] [1, -2, 1, 0, 0, -1, 2, -1] n

end

end A211523.P12278803018443057443

namespace A211523

/-- `ogf((x^2+x^4-x^5+x^6)/(1-2x+x^2-x^5+2x^6-x^7))` -/
def P12278803018443057443.Spec : Prop :=
  ∀ n, P12278803018443057443.a n = A211523 n

/-- Found by the tactic `generating_function`. -/
theorem P12278803018443057443.correct : P12278803018443057443.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211523, Nat.add_sub_cancel, A211523.P12278803018443057443.a, A211523.P11786509047202782690.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A211523

/-! ## A211523.P11786509047202782690

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=2, a(4)=4, a(5)=5, a(6)=7`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211523

/-- `2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` -/
def P11786509047202782690.Spec : Prop :=
  ∀ n, P11786509047202782690.a n = A211523 n

theorem P11786509047202782690.correct : P11786509047202782690.Spec := by
  intro n
  simp only [A211523]

end A211523

/-! ## A211523.P7069575501723658310

`n²-∑[comp[or(2, or(4, n)-1)]]`
-/

namespace A211523.P7069575501723658310
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 ((Nat.lor 4 n : ℤ) - 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A211523.P7069575501723658310

namespace A211523

/-- `n²-∑[comp[or(2, or(4, n)-1)]]` -/
def P7069575501723658310.Spec : Prop :=
  ∀ n, P7069575501723658310.a n = A211523 n

end A211523

/-! ## A211523.P774012766421234575

`∑[a(n-5)+2]` with `a(0)=0, a(1)=0, a(2)=1, a(3)=1, a(4)=2, a(5)=1`
-/

namespace A211523.P774012766421234575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1, 1, 2, 1] fun n f1 =>
  f1 (n - 5) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211523.P774012766421234575

namespace A211523

/-- `∑[a(n-5)+2]` -/
def P774012766421234575.Spec : Prop :=
  ∀ n, (P774012766421234575.a n : ℤ) = A211523 n

end A211523

/-! ## A211523.P16716739196913365416

`Δ[floor((∑[(1-n)²+1]-2)/5)]`
-/

namespace A211523.P16716739196913365416
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2 + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f2 j - 2 : ℤ) : ℚ) / 5⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A211523.P16716739196913365416

namespace A211523

/-- `Δ[floor((∑[(1-n)²+1]-2)/5)]` -/
def P16716739196913365416.Spec : Prop :=
  ∀ n, P16716739196913365416.a n = A211523 n

end A211523

/-! ## A211523.P1455492969005373420

`n²-∑[A047614(n+1)]`
-/

namespace A211523.P1455492969005373420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047614 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211523.P1455492969005373420

namespace A211523

/-- `n²-∑[A047614(n+1)]` -/
def P1455492969005373420.Spec : Prop :=
  ∀ n, P1455492969005373420.a n = A211523 n

end A211523

/-! ## A211523.P5871597699105050360

`∑[n-A047518(n+1)%(n+1)]`
-/

namespace A211523.P5871597699105050360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.tmod (A047518 (n + 1)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211523.P5871597699105050360

namespace A211523

/-- `∑[n-A047518(n+1)%(n+1)]` -/
def P5871597699105050360.Spec : Prop :=
  ∀ n, P5871597699105050360.a n = A211523 n

end A211523

/-! ## A211523.P8811259048941874081

`A011858(n+1)-A002266(n)`
-/

namespace A211523.P8811259048941874081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011858 (n + 1) - A002266 n

end

end A211523.P8811259048941874081

namespace A211523

/-- `A011858(n+1)-A002266(n)` -/
def P8811259048941874081.Spec : Prop :=
  ∀ n, P8811259048941874081.a n = A211523 n

end A211523

/-! ## A211523.P13157659395704676508

`A184013(n+1)-A047309(n+1)`
-/

namespace A211523.P13157659395704676508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184013 (n + 1) - A047309 (n + 1)

end

end A211523.P13157659395704676508

namespace A211523

/-- `A184013(n+1)-A047309(n+1)` -/
def P13157659395704676508.Spec : Prop :=
  ∀ n, P13157659395704676508.a n = A211523 n

end A211523

/-! ## A211523.P10450588355685635873

`A011858(n+1)-A002264(A057355(n))`
-/

namespace A211523.P10450588355685635873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011858 (n + 1) - A002264 (A057355 n).toNat

end

end A211523.P10450588355685635873

namespace A211523

/-- `A011858(n+1)-A002264(A057355(n))` -/
def P10450588355685635873.Spec : Prop :=
  ∀ n, P10450588355685635873.a n = A211523 n

end A211523

/-! ## A211523.P17528734945291590505

`A118015(n)+A011558(n-A011558(n))`
-/

namespace A211523.P17528734945291590505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118015 n + A011558 ((n : ℤ) - A011558 n).toNat

end

end A211523.P17528734945291590505

namespace A211523

/-- `A118015(n)+A011558(n-A011558(n))` -/
def P17528734945291590505.Spec : Prop :=
  ∀ n, P17528734945291590505.a n = A211523 n

end A211523

/-! ## A211523.P1061011296327586036

`A033437(n)-A002266(n)-A011858(n)`
-/

namespace A211523.P1061011296327586036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033437 n - A002266 n - A011858 n

end

end A211523.P1061011296327586036

namespace A211523

/-- `A033437(n)-A002266(n)-A011858(n)` -/
def P1061011296327586036.Spec : Prop :=
  ∀ n, P1061011296327586036.a n = A211523 n

end A211523

/-! ## A211523.P18156533806419895453

`A008738(n)+and(1, A008738(A170825(n+1)))`
-/

namespace A211523.P18156533806419895453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008738 n + Int.land 1 (A008738 (A170825 (n + 1)).toNat)

end

end A211523.P18156533806419895453

namespace A211523

/-- `A008738(n)+and(1, A008738(A170825(n+1)))` -/
def P18156533806419895453.Spec : Prop :=
  ∀ n, P18156533806419895453.a n = A211523 n

end A211523

/-! ## A211523.P14278564681229145531

`∑[A106250(n+1)]-n`
-/

namespace A211523.P14278564681229145531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106250 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A211523.P14278564681229145531

namespace A211523

/-- `∑[A106250(n+1)]-n` -/
def P14278564681229145531.Spec : Prop :=
  ∀ n, P14278564681229145531.a n = A211523 n

end A211523

/-! ## A211523.P15746735496816095818

`A118015(n+1)-A057354(n)`
-/

namespace A211523.P15746735496816095818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118015 (n + 1) - A057354 n

end

end A211523.P15746735496816095818

namespace A211523

/-- `A118015(n+1)-A057354(n)` -/
def P15746735496816095818.Spec : Prop :=
  ∀ n, P15746735496816095818.a n = A211523 n

end A211523

/-! ## A211523.P14835002483446947200

`∑[A057354(n+1)]-A002266(n)`
-/

namespace A211523.P14835002483446947200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057354 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A002266 n

end

end A211523.P14835002483446947200

namespace A211523

/-- `∑[A057354(n+1)]-A002266(n)` -/
def P14835002483446947200.Spec : Prop :=
  ∀ n, P14835002483446947200.a n = A211523 n

end A211523

/-! ## A211523.P471860187980440216

`∑[A057354(n+1)]-A002264(A057355(n))`
-/

namespace A211523.P471860187980440216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057354 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A002264 (A057355 n).toNat

end

end A211523.P471860187980440216

namespace A211523

/-- `∑[A057354(n+1)]-A002264(A057355(n))` -/
def P471860187980440216.Spec : Prop :=
  ∀ n, P471860187980440216.a n = A211523 n

end A211523

/-! ## A211523.P11519417572850131307

`A002266(n+1)+A008738(n)-A002266(n)`
-/

namespace A211523.P11519417572850131307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (n + 1) + (A008738 n - A002266 n)

end

end A211523.P11519417572850131307

namespace A211523

/-- `A002266(n+1)+A008738(n)-A002266(n)` -/
def P11519417572850131307.Spec : Prop :=
  ∀ n, P11519417572850131307.a n = A211523 n

end A211523

/-! ## A211523.P307813009592487297

`(n+2)²-∑[A047432(n+3)]`
-/

namespace A211523.P307813009592487297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047432 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211523.P307813009592487297

namespace A211523

/-- `(n+2)²-∑[A047432(n+3)]` -/
def P307813009592487297.Spec : Prop :=
  ∀ n, P307813009592487297.a n = A211523 n

end A211523

/-! ## A211523.P7126063321846336727

`A118015(n+1)-A002266(2*n)`
-/

namespace A211523.P7126063321846336727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118015 (n + 1) - A002266 (2 * n)

end

end A211523.P7126063321846336727

namespace A211523

/-- `A118015(n+1)-A002266(2*n)` -/
def P7126063321846336727.Spec : Prop :=
  ∀ n, P7126063321846336727.a n = A211523 n

end A211523

/-!
# A211524: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w=3x+5y.

The programs for A211524, the canonical program `A211524.P1530355277372798372` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211524 has offset 0).

The definition of A211524 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211524.P1530355277372798372

`ogf(x^8/(1-x-x^3+x^4-x^5+x^6+x^8-x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211524

/-- `ogf(x^8/(1-x-x^3+x^4-x^5+x^6+x^8-x^9))` -/
def P1530355277372798372.Spec : Prop :=
  ∀ n, P1530355277372798372.a n = A211524 n

theorem P1530355277372798372.correct : P1530355277372798372.Spec := by
  intro n
  simp only [A211524]

end A211524

/-! ## A211524.P13440639811965487133

`floor(∑[n-4]/15)+1`
-/

namespace A211524.P13440639811965487133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 15⌋ + 1

end

end A211524.P13440639811965487133

namespace A211524

/-- `floor(∑[n-4]/15)+1` -/
def P13440639811965487133.Spec : Prop :=
  ∀ n, P13440639811965487133.a n = A211524 n

end A211524

/-! ## A211524.P2522003869748871337

`ceil((C(n, 2)/3-1-n)/5)`
-/

namespace A211524.P2522003869748871337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((Nat.choose n 2 : ℚ) / 3 - 1 - (n : ℚ)) / 5⌉

end

end A211524.P2522003869748871337

namespace A211524

/-- `ceil((C(n, 2)/3-1-n)/5)` -/
def P2522003869748871337.Spec : Prop :=
  ∀ n, P2522003869748871337.a n = A211524 n

end A211524

/-! ## A211524.P17544042599145093807

`floor((C(abs(n-4), 2)+1+n)/15)`
-/

namespace A211524.P17544042599145093807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose |(n : ℤ) - 4|.toNat 2 + 1 + n : ℚ) / 15⌋

end

end A211524.P17544042599145093807

namespace A211524

/-- `floor((C(abs(n-4), 2)+1+n)/15)` -/
def P17544042599145093807.Spec : Prop :=
  ∀ n, P17544042599145093807.a n = A211524 n

end A211524

/-! ## A211524.P13843715598802276593

`round(A268292(n)/5)`
-/

namespace A211524.P13843715598802276593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A268292 n : ℚ) / 5)

end

end A211524.P13843715598802276593

namespace A211524

/-- `round(A268292(n)/5)` -/
def P13843715598802276593.Spec : Prop :=
  ∀ n, P13843715598802276593.a n = A211524 n

end A211524

/-! ## A211524.P818050563243833204

`ceil((∑[A008620(n)-1]-n)/5)`
-/

namespace A211524.P818050563243833204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ) : ℤ) : ℚ) / 5⌉

end

end A211524.P818050563243833204

namespace A211524

/-- `ceil((∑[A008620(n)-1]-n)/5)` -/
def P818050563243833204.Spec : Prop :=
  ∀ n, P818050563243833204.a n = A211524 n

end A211524

/-! ## A211524.P11340590643771645775

`A008613(abs(A060747(n)))`
-/

namespace A211524.P11340590643771645775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008613 |A060747 n|.toNat

end

end A211524.P11340590643771645775

namespace A211524

/-- `A008613(abs(A060747(n)))` -/
def P11340590643771645775.Spec : Prop :=
  ∀ n, P11340590643771645775.a n = A211524 n

end A211524

/-! ## A211524.P15061248697888780026

`∑[A008651(record[A029579(n)])]`
-/

namespace A211524.P15061248697888780026
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211524.P15061248697888780026

namespace A211524

/-- `∑[A008651(record[A029579(n)])]` -/
def P15061248697888780026.Spec : Prop :=
  ∀ n, P15061248697888780026.a n = A211524 n

end A211524

/-! ## A211524.P11679607769480581122

`∑[A008651(record[A141310(n)])]`
-/

namespace A211524.P11679607769480581122
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211524.P11679607769480581122

namespace A211524

/-- `∑[A008651(record[A141310(n)])]` -/
def P11679607769480581122.Spec : Prop :=
  ∀ n, P11679607769480581122.a n = A211524 n

end A211524

/-! ## A211524.P10602015118597746450

`∑[A008651(A004280(n+1))]`
-/

namespace A211524.P10602015118597746450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (A004280 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211524.P10602015118597746450

namespace A211524

/-- `∑[A008651(A004280(n+1))]` -/
def P10602015118597746450.Spec : Prop :=
  ∀ n, P10602015118597746450.a n = A211524 n

end A211524

/-! ## A211524.P536860463560077289

`∑[A008651(or(1, A004273(n)))]`
-/

namespace A211524.P536860463560077289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (Int.lor 1 (A004273 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211524.P536860463560077289

namespace A211524

/-- `∑[A008651(or(1, A004273(n)))]` -/
def P536860463560077289.Spec : Prop :=
  ∀ n, P536860463560077289.a n = A211524 n

end A211524

/-! ## A211524.P12645473648188367359

`∑[A002264(A004273(n))-A057355(n)]`
-/

namespace A211524.P12645473648188367359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A004273 n).toNat - A057355 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211524.P12645473648188367359

namespace A211524

/-- `∑[A002264(A004273(n))-A057355(n)]` -/
def P12645473648188367359.Spec : Prop :=
  ∀ n, P12645473648188367359.a n = A211524 n

end A211524

/-! ## A211524.P17387839450980949295

`Δ[A008667(2*n)-A002620(n)]`
-/

namespace A211524.P17387839450980949295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008667 (2 * n) - A002620 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A211524.P17387839450980949295

namespace A211524

/-- `Δ[A008667(2*n)-A002620(n)]` -/
def P17387839450980949295.Spec : Prop :=
  ∀ n, P17387839450980949295.a n = A211524 n

end A211524

/-! ## A211524.P3263367416691795756

`fp[log2(A357489(n+1))]`
-/

namespace A211524.P3263367416691795756
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A357489 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A211524.P3263367416691795756

namespace A211524

/-- `fp[log2(A357489(n+1))]` -/
def P3263367416691795756.Spec : Prop :=
  ∀ n, (P3263367416691795756.a n : ℤ) = A211524 n

end A211524

/-!
# A211525: Number of -1..1 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two or four distinct values for every i,j,k<=n.

The programs for A211525, the canonical program `A211525.P18373832557662633230` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211525 has offset 1).

The definition of A211525 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211525.P18373832557662633230

`ogf((8-2x-20x^2)/(1-2x-2x^2+4x^3))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211525

/-- `ogf((8-2x-20x^2)/(1-2x-2x^2+4x^3))` -/
def P18373832557662633230.Spec : Prop :=
  ∀ n, P18373832557662633230.a n = A211525 (n + 1)

theorem P18373832557662633230.correct : P18373832557662633230.Spec := by
  intro n
  simp only [A211525, Nat.add_sub_cancel]

end A211525

/-! ## A211525.P14452181800823034062

`2*a(n-1)+2*a(n-2)-4*a(n-3)` with `a(0)=8, a(1)=14, a(2)=24`
-/

namespace A211525.P14452181800823034062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8, 14, 24] fun n a =>
  2 * a (n - 1) + 2 * a (n - 2) - 4 * a (n - 3)

end

end A211525.P14452181800823034062

namespace A211525

/-- `2*a(n-1)+2*a(n-2)-4*a(n-3)` -/
def P14452181800823034062.Spec : Prop :=
  ∀ n, P14452181800823034062.a n = A211525 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14452181800823034062.correct : P14452181800823034062.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211525, Nat.add_sub_cancel, A211525.P14452181800823034062.a, A211525.P18373832557662633230.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A211525

/-! ## A211525.P18252905196461837894

`A290075(n+6)`
-/

namespace A211525.P18252905196461837894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290075 (n + 6)

end

end A211525.P18252905196461837894

namespace A211525

/-- `A290075(n+6)` -/
def P18252905196461837894.Spec : Prop :=
  ∀ n, P18252905196461837894.a n = A211525 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P18252905196461837894.correct : P18252905196461837894.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211525, Nat.add_sub_cancel, A211525.P18252905196461837894.a, A211525.P18373832557662633230.a, A290075, A290075.P3657318124371409779.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [8, -2, -20] [1, -2, -2, 4] [1] [1, -2, -2, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -1, -2, 1, -1] [1, -2, -2, 4] [1] [1, -2, -2, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A211525

/-! ## A211525.P7925280670823011171

`A183978(3+n)-1`
-/

namespace A211525.P7925280670823011171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183978 (3 + n) - 1

end

end A211525.P7925280670823011171

namespace A211525

/-- `A183978(3+n)-1` -/
def P7925280670823011171.Spec : Prop :=
  ∀ n, P7925280670823011171.a n = A211525 (n + 1)

end A211525

/-! ## A211525.P8905256310920951880

`A183979(n+3)-3`
-/

namespace A211525.P8905256310920951880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183979 (n + 3) - 3

end

end A211525.P8905256310920951880

namespace A211525

/-- `A183979(n+3)-3` -/
def P8905256310920951880.Spec : Prop :=
  ∀ n, P8905256310920951880.a n = A211525 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8905256310920951880.correct : P8905256310920951880.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211525, Nat.add_sub_cancel, A211525.P8905256310920951880.a, A211525.P18373832557662633230.a, A183979, A183979.P17565347613664339405.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [8, -2, -20] [1, -2, -2, 4] [1, -3, 0, 6, -4] [1, -5, 4, 16, -28, -4, 32, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [6, -10, -13, 20] [1, -3, 0, 6, -4] [1, -2, -2, 4] [1, -5, 4, 16, -28, -4, 32, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A211525

/-! ## A211525.P11098921001241273351

`A184041(n+1)-7`
-/

namespace A211525.P11098921001241273351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184041 (n + 1) - 7

end

end A211525.P11098921001241273351

namespace A211525

/-- `A184041(n+1)-7` -/
def P11098921001241273351.Spec : Prop :=
  ∀ n, P11098921001241273351.a n = A211525 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P11098921001241273351.correct : P11098921001241273351.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211525, Nat.add_sub_cancel, A211525.P11098921001241273351.a, A211525.P18373832557662633230.a, A184041, A184041.P17735541530291851470.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [8, -2, -20] [1, -2, -2, 4] [1, -3, 0, 6, -4] [1, -5, 4, 16, -28, -4, 32, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [15, -24, -32, 48] [1, -3, 0, 6, -4] [1, -2, -2, 4] [1, -5, 4, 16, -28, -4, 32, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A211525

/-! ## A211525.P1968937701370363729

`A183980(n+3)-6`
-/

namespace A211525.P1968937701370363729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183980 (n + 3) - 6

end

end A211525.P1968937701370363729

namespace A211525

/-- `A183980(n+3)-6` -/
def P1968937701370363729.Spec : Prop :=
  ∀ n, P1968937701370363729.a n = A211525 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P1968937701370363729.correct : P1968937701370363729.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211525, Nat.add_sub_cancel, A211525.P1968937701370363729.a, A211525.P18373832557662633230.a, A183980, A183980.P14975836854263813635.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [8, -2, -20] [1, -2, -2, 4] [1, -3, 0, 6, -4] [1, -5, 4, 16, -28, -4, 32, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [9, -16, -19, 32] [1, -3, 0, 6, -4] [1, -2, -2, 4] [1, -5, 4, 16, -28, -4, 32, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A211525

/-! ## A211525.P2732002785816302986

`A184043(n+1)-37`
-/

namespace A211525.P2732002785816302986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184043 (n + 1) - 37

end

end A211525.P2732002785816302986

namespace A211525

/-- `A184043(n+1)-37` -/
def P2732002785816302986.Spec : Prop :=
  ∀ n, P2732002785816302986.a n = A211525 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P2732002785816302986.correct : P2732002785816302986.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211525, Nat.add_sub_cancel, A211525.P2732002785816302986.a, A211525.P18373832557662633230.a, A184043, A184043.P5040930155159834337.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [8, -2, -20] [1, -2, -2, 4] [1, -3, 0, 6, -4] [1, -5, 4, 16, -28, -4, 32, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [45, -84, -92, 168] [1, -3, 0, 6, -4] [1, -2, -2, 4] [1, -5, 4, 16, -28, -4, 32, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A211525

/-! ## A211525.P3996106568978989951

`A184044(n+1)-73`
-/

namespace A211525.P3996106568978989951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184044 (n + 1) - 73

end

end A211525.P3996106568978989951

namespace A211525

/-- `A184044(n+1)-73` -/
def P3996106568978989951.Spec : Prop :=
  ∀ n, P3996106568978989951.a n = A211525 (n + 1)

end A211525

/-! ## A211525.P17767952888274013531

`∑[A005418(n+3)]+5`
-/

namespace A211525.P17767952888274013531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005418 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 5

end

end A211525.P17767952888274013531

namespace A211525

/-- `∑[A005418(n+3)]+5` -/
def P17767952888274013531.Spec : Prop :=
  ∀ n, P17767952888274013531.a n = A211525 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17767952888274013531.correct : P17767952888274013531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211525] [A211525.P17767952888274013531.f1, A211525.P17767952888274013531.a, A211525.P18373832557662633230.a] [A005418, A005418.P8346751238457652040.a]

end A211525

/-! ## A211525.P10755447635451819892

`2*(A159230(n+2)+2)`
-/

namespace A211525.P10755447635451819892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A159230 (n + 2) + 2)

end

end A211525.P10755447635451819892

namespace A211525

/-- `2*(A159230(n+2)+2)` -/
def P10755447635451819892.Spec : Prop :=
  ∀ n, P10755447635451819892.a n = A211525 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10755447635451819892.correct : P10755447635451819892.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211525] [A211525.P10755447635451819892.a, A211525.P18373832557662633230.a] [A159230, A159230.P18005695147735434891.a]

end A211525

/-! ## A211525.P10351583962821349660

`2*(A257418(n+2)-1)`
-/

namespace A211525.P10351583962821349660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A257418 (n + 2) - 1)

end

end A211525.P10351583962821349660

namespace A211525

/-- `2*(A257418(n+2)-1)` -/
def P10351583962821349660.Spec : Prop :=
  ∀ n, P10351583962821349660.a n = A211525 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P10351583962821349660.correct : P10351583962821349660.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211525, Nat.add_sub_cancel, A211525.P10351583962821349660.a, A211525.P18373832557662633230.a, A257418, A257418.P9202250464617158013.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [8, -2, -20] [1, -2, -2, 4] [1, -3, 0, 6, -4] [1, -5, 4, 16, -28, -4, 32, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A211525

/-! ## A211525.P3067203071024137711

`2*(A342761(n+1)-3)`
-/

namespace A211525.P3067203071024137711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A342761 (n + 1) - 3)

end

end A211525.P3067203071024137711

namespace A211525

/-- `2*(A342761(n+1)-3)` -/
def P3067203071024137711.Spec : Prop :=
  ∀ n, P3067203071024137711.a n = A211525 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P3067203071024137711.correct : P3067203071024137711.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211525, Nat.add_sub_cancel, A211525.P3067203071024137711.a, A211525.P18373832557662633230.a, A342761, A342761.P1141833072292304467.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [8, -2, -20] [1, -2, -2, 4] [1, -3, 0, 6, -4] [1, -5, 4, 16, -28, -4, 32, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [4, -5, -11, 9, 6] [1, -3, 0, 6, -4] [1, -2, -2, 4] [1, -5, 4, 16, -28, -4, 32, -16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A211525

/-! ## A211525.P17435987327156749632

`A090989(n+1)+2^(n+2)`
-/

namespace A211525.P17435987327156749632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090989 (n + 1) + (2 ^ (n + 2) : ℤ)

end

end A211525.P17435987327156749632

namespace A211525

/-- `A090989(n+1)+2^(n+2)` -/
def P17435987327156749632.Spec : Prop :=
  ∀ n, P17435987327156749632.a n = A211525 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17435987327156749632.correct : P17435987327156749632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211525] [A211525.P17435987327156749632.a, A211525.P18373832557662633230.a] [A090989, A090989.P6882462002057921049.a]

end A211525

/-! ## A211525.P11932124672409358716

`A063759(n+2)+2^(n+2)`
-/

namespace A211525.P11932124672409358716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063759 (n + 2) + (2 ^ (n + 2) : ℤ)

end

end A211525.P11932124672409358716

namespace A211525

/-- `A063759(n+2)+2^(n+2)` -/
def P11932124672409358716.Spec : Prop :=
  ∀ n, P11932124672409358716.a n = A211525 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11932124672409358716.correct : P11932124672409358716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211525] [A211525.P11932124672409358716.a, A211525.P18373832557662633230.a] [A063759, A063759.P13169766541335737416.a]

end A211525

/-! ## A211525.P6709515725132914287

`A163978(n+2)+2^(n+2)`
-/

namespace A211525.P6709515725132914287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163978 (n + 2) + (2 ^ (n + 2) : ℤ)

end

end A211525.P6709515725132914287

namespace A211525

/-- `A163978(n+2)+2^(n+2)` -/
def P6709515725132914287.Spec : Prop :=
  ∀ n, P6709515725132914287.a n = A211525 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6709515725132914287.correct : P6709515725132914287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211525] [A211525.P6709515725132914287.a, A211525.P18373832557662633230.a] [A163978, A163978.P8137718997564958741.a]

end A211525

/-! ## A211525.P9633418246284702026

`A164090(n+3)+2^(n+2)`
-/

namespace A211525.P9633418246284702026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164090 (n + 3) + (2 ^ (n + 2) : ℤ)

end

end A211525.P9633418246284702026

namespace A211525

/-- `A164090(n+3)+2^(n+2)` -/
def P9633418246284702026.Spec : Prop :=
  ∀ n, P9633418246284702026.a n = A211525 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9633418246284702026.correct : P9633418246284702026.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211525] [A211525.P9633418246284702026.a, A211525.P18373832557662633230.a] [A164090, A164090.P6257059095248151761.a]

end A211525

/-! ## A211525.P192211489096858842

`A259215(n+1)-A295731(n)`
-/

namespace A211525.P192211489096858842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259215 (n + 1) - A295731 n

end

end A211525.P192211489096858842

namespace A211525

/-- `A259215(n+1)-A295731(n)` -/
def P192211489096858842.Spec : Prop :=
  ∀ n, P192211489096858842.a n = A211525 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P192211489096858842.correct : P192211489096858842.Spec := by
  sequence_tactic Tactics.window7_closers_references [A211525] [A211525.P192211489096858842.a, A211525.P18373832557662633230.a] [A259215, A259215.P9321424594600372249.a, A295731, A295731.P5536216358514769439.a, A000045, A000045.P11838749114346432762.a]

end A211525

/-! ## A211525.P14463971515237700168

`A052548(n+2)+A027383(n+1)`
-/

namespace A211525.P14463971515237700168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052548 (n + 2) + A027383 (n + 1)

end

end A211525.P14463971515237700168

namespace A211525

/-- `A052548(n+2)+A027383(n+1)` -/
def P14463971515237700168.Spec : Prop :=
  ∀ n, P14463971515237700168.a n = A211525 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14463971515237700168.correct : P14463971515237700168.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211525] [A211525.P14463971515237700168.a, A211525.P18373832557662633230.a] [A027383, A027383.P10469167402787846246.a, A052548, A052548.P18180923888402085992.a]

end A211525

/-! ## A211525.P10422723402267230531

`A151821(n+2)+A090989(n+1)`
-/

namespace A211525.P10422723402267230531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151821 (n + 2) + A090989 (n + 1)

end

end A211525.P10422723402267230531

namespace A211525

/-- `A151821(n+2)+A090989(n+1)` -/
def P10422723402267230531.Spec : Prop :=
  ∀ n, P10422723402267230531.a n = A211525 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10422723402267230531.correct : P10422723402267230531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211525] [A211525.P10422723402267230531.a, A211525.P18373832557662633230.a] [A090989, A090989.P6882462002057921049.a, A151821, A151821.P6425832466505603123.a]

end A211525

/-!
# A211526: Number of -1..1 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two, four or five distinct values for every i,j,k<=n.

The programs for A211526, the canonical program `A211526.P11396501206578348479` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211526 has offset 1).

The definition of A211526 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211526.P9308477800383191523

`ogf((8-6x-22x^2+12x^3)/(1-3x+6x^3-4x^4))`
-/

namespace A211526.P9308477800383191523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -6, -22, 12] [1, -3, 0, 6, -4] n

end

end A211526.P9308477800383191523

namespace A211526

/-- `ogf((8-6x-22x^2+12x^3)/(1-3x+6x^3-4x^4))` -/
def P9308477800383191523.Spec : Prop :=
  ∀ n, P9308477800383191523.a n = A211526 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P9308477800383191523.correct : P9308477800383191523.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211526, Nat.add_sub_cancel, A211526.P9308477800383191523.a, A211526.P11396501206578348479.a, A061776, A061776.P6419063357440924845.a, A095121, A095121.P4101196610852856255.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [8, -6, -22, 12] [1, -3, 0, 6, -4] [1] [1, -3, 0, 6, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, 2] [1, -3, 2] [1, 0, -2] [1, -3, 0, 6, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A211526

/-! ## A211526.P10573824098725659473

`3*a(n-1)-6*a(n-3)+4*a(n-4)` with `a(0)=8, a(1)=18, a(2)=32, a(3)=60`
-/

namespace A211526.P10573824098725659473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8, 18, 32, 60] fun n a =>
  3 * a (n - 1) - 6 * a (n - 3) + 4 * a (n - 4)

end

end A211526.P10573824098725659473

namespace A211526

/-- `3*a(n-1)-6*a(n-3)+4*a(n-4)` -/
def P10573824098725659473.Spec : Prop :=
  ∀ n, P10573824098725659473.a n = A211526 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10573824098725659473.correct : P10573824098725659473.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211526] [A211526.P10573824098725659473.a, A211526.P11396501206578348479.a] [A061776, A061776.P6419063357440924845.a, A095121, A095121.P4101196610852856255.a]

end A211526

/-! ## A211526.P11396501206578348479

`A095121(n+1)+A061776(n+2)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A211526

/-- `A095121(n+1)+A061776(n+2)` -/
def P11396501206578348479.Spec : Prop :=
  ∀ n, P11396501206578348479.a n = A211526 (n + 1)

theorem P11396501206578348479.correct : P11396501206578348479.Spec := by
  intro n
  simp only [A211526, Nat.add_sub_cancel]

end A211526

/-! ## A211526.P9473528686883126864

`A354789(n+1)+A000225(n+2)`
-/

namespace A211526.P9473528686883126864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354789 (n + 1) + A000225 (n + 2)

end

end A211526.P9473528686883126864

namespace A211526

/-- `A354789(n+1)+A000225(n+2)` -/
def P9473528686883126864.Spec : Prop :=
  ∀ n, P9473528686883126864.a n = A211526 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9473528686883126864.correct : P9473528686883126864.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211526] [A211526.P9473528686883126864.a, A211526.P11396501206578348479.a] [A000225, A000225.P6535533121115206393.a, A061776, A061776.P6419063357440924845.a, A095121, A095121.P4101196610852856255.a, A354789, A354789.P13328340304334553162.a]

end A211526

/-! ## A211526.P7092257750156674737

`A061776(n+2)+A000918(n+2)`
-/

namespace A211526.P7092257750156674737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061776 (n + 2) + A000918 (n + 2)

end

end A211526.P7092257750156674737

namespace A211526

/-- `A061776(n+2)+A000918(n+2)` -/
def P7092257750156674737.Spec : Prop :=
  ∀ n, P7092257750156674737.a n = A211526 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7092257750156674737.correct : P7092257750156674737.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211526] [A211526.P7092257750156674737.a, A211526.P11396501206578348479.a] [A000918, A000918.P14329454465793069288.a, A061776, A061776.P6419063357440924845.a, A095121, A095121.P4101196610852856255.a]

end A211526

/-! ## A211526.P10035372316453246441

`∑[A000079(n+1)]+6*A052955(n)`
-/

namespace A211526.P10035372316453246441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6 * A052955 n

end

end A211526.P10035372316453246441

namespace A211526

/-- `∑[A000079(n+1)]+6*A052955(n)` -/
def P10035372316453246441.Spec : Prop :=
  ∀ n, P10035372316453246441.a n = A211526 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10035372316453246441.correct : P10035372316453246441.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211526] [A211526.P10035372316453246441.f1, A211526.P10035372316453246441.a, A211526.P11396501206578348479.a] [A000079, A000079.P10855139691139572931.a, A052955, A052955.P5313474801376957548.a, A061776, A061776.P6419063357440924845.a, A095121, A095121.P4101196610852856255.a]

end A211526

/-! ## A211526.P7590337559568753881

`A061776(n+2)+A027383(2*n+1)`
-/

namespace A211526.P7590337559568753881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061776 (n + 2) + A027383 (2 * n + 1)

end

end A211526.P7590337559568753881

namespace A211526

/-- `A061776(n+2)+A027383(2*n+1)` -/
def P7590337559568753881.Spec : Prop :=
  ∀ n, P7590337559568753881.a n = A211526 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7590337559568753881.correct : P7590337559568753881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211526] [A211526.P7590337559568753881.a, A211526.P11396501206578348479.a] [A027383, A027383.P10469167402787846246.a, A061776, A061776.P6419063357440924845.a, A095121, A095121.P4101196610852856255.a]

end A211526

/-! ## A211526.P2661387134836084338

`A066880(2*n+1)+A061776(n+2)`
-/

namespace A211526.P2661387134836084338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066880 (2 * n + 1) + A061776 (n + 2)

end

end A211526.P2661387134836084338

namespace A211526

/-- `A066880(2*n+1)+A061776(n+2)` -/
def P2661387134836084338.Spec : Prop :=
  ∀ n, P2661387134836084338.a n = A211526 (n + 1)

end A211526

/-! ## A211526.P13673979367742175285

`A075427(2*n+1)+A061776(n+2)`
-/

namespace A211526.P13673979367742175285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075427 (2 * n + 1) + A061776 (n + 2)

end

end A211526.P13673979367742175285

namespace A211526

/-- `A075427(2*n+1)+A061776(n+2)` -/
def P13673979367742175285.Spec : Prop :=
  ∀ n, P13673979367742175285.a n = A211526 (n + 1)

end A211526

/-!
# A211527: Number of -1..1 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two, three, four or five distinct values for every i,j,k<=n.

The programs for A211527, the canonical program `A211527.P14449706588243464582` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211527 has offset 1).

The definition of A211527 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 327 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211527.P14449706588243464582

`ogf((8-22x-16x^2+80x^3-18x^4-84x^5+46x^6+20x^7-12x^8)/(1-5x+4x^2+16x^3-27x^4-8x^5+35x^6-10x^7-10x^8+4x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211527

/-- `ogf((8-22x-16x^2+80x^3-18x^4-84x^5+46x^6+20x^7-12x^8)/(1-5x+4x^2+16x^3-27x^4-8x^5+35x^6-10x^7-10x^8+4x^9))` -/
def P14449706588243464582.Spec : Prop :=
  ∀ n, P14449706588243464582.a n = A211527 (n + 1)

theorem P14449706588243464582.correct : P14449706588243464582.Spec := by
  intro n
  simp only [A211527, Nat.add_sub_cancel]

end A211527

/-! ## A211527.P10546713522974548174

`A297183(n+4)-A040000(A001924(3*n+2))`
-/

namespace A211527.P10546713522974548174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297183 (n + 4) - A040000 (A001924 (3 * n + 2)).toNat

end

end A211527.P10546713522974548174

namespace A211527

/-- `A297183(n+4)-A040000(A001924(3*n+2))` -/
def P10546713522974548174.Spec : Prop :=
  ∀ n, P10546713522974548174.a n = A211527 (n + 1)

end A211527

/-!
# A211528: Number of -1..1 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two, four or six distinct values for every i,j,k<=n.

The programs for A211528, the canonical program `A211528.P14625012457903362307` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211528 has offset 1).

The definition of A211528 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211528.P17795079150215114017

`ogf((8-14x-22x^2+36x^3+10x^4-12x^5)/(1-4x+2x^2+9x^3-10x^4-2x^5+4x^6))`
-/

namespace A211528.P17795079150215114017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -14, -22, 36, 10, -12] [1, -4, 2, 9, -10, -2, 4] n

end

end A211528.P17795079150215114017

namespace A211528

/-- `ogf((8-14x-22x^2+36x^3+10x^4-12x^5)/(1-4x+2x^2+9x^3-10x^4-2x^5+4x^6))` -/
def P17795079150215114017.Spec : Prop :=
  ∀ n, P17795079150215114017.a n = A211528 (n + 1)

end A211528

/-! ## A211528.P14625012457903362307

`A211525(n+1)+2*A006327(n+4)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A211528

/-- `A211525(n+1)+2*A006327(n+4)` -/
def P14625012457903362307.Spec : Prop :=
  ∀ n, P14625012457903362307.a n = A211528 (n + 1)

theorem P14625012457903362307.correct : P14625012457903362307.Spec := by
  intro n
  simp only [A211528, Nat.add_sub_cancel]

end A211528

/-! ## A211528.P7905528322344531088

`A211525(n+1)+A211529(n+1)-A211526(n+1)`
-/

namespace A211528.P7905528322344531088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211525 (n + 1) + (A211529 (n + 1) - A211526 (n + 1))

end

end A211528.P7905528322344531088

namespace A211528

/-- `A211525(n+1)+A211529(n+1)-A211526(n+1)` -/
def P7905528322344531088.Spec : Prop :=
  ∀ n, P7905528322344531088.a n = A211528 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7905528322344531088.correct : P7905528322344531088.Spec := by
  intro n
  simp only [A211528, Nat.add_sub_cancel, A211528.P7905528322344531088.a, A211528.P14625012457903362307.a, A006327, A006327.P16731944309453537489.a, A211525, A211525.P18373832557662633230.a, A211526, A211526.P11396501206578348479.a, A211529, A211529.P292426756212088253.a, A000045, A000045.P11838749114346432762.a, A061776, A061776.P6419063357440924845.a, A095121, A095121.P4101196610852856255.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A211528

/-! ## A211528.P14287140968487094803

`A211525(n+1)+A211568(n+1)-A211567(n+1)`
-/

namespace A211528.P14287140968487094803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211525 (n + 1) + (A211568 (n + 1) - A211567 (n + 1))

end

end A211528.P14287140968487094803

namespace A211528

/-- `A211525(n+1)+A211568(n+1)-A211567(n+1)` -/
def P14287140968487094803.Spec : Prop :=
  ∀ n, P14287140968487094803.a n = A211528 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14287140968487094803.correct : P14287140968487094803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211528] [A211528.P14287140968487094803.a, A211528.P14625012457903362307.a] [A006327, A006327.P16731944309453537489.a, A211525, A211525.P18373832557662633230.a, A211567, A211567.P6793695605798828179.a, A211568, A211568.P2404391428240630472.a, A000045, A000045.P11838749114346432762.a]

end A211528

/-! ## A211528.P7818766036251139903

`A211525(n+1)+A211575(n+1)-A211574(n+1)`
-/

namespace A211528.P7818766036251139903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211525 (n + 1) + (A211575 (n + 1) - A211574 (n + 1))

end

end A211528.P7818766036251139903

namespace A211528

/-- `A211525(n+1)+A211575(n+1)-A211574(n+1)` -/
def P7818766036251139903.Spec : Prop :=
  ∀ n, P7818766036251139903.a n = A211528 (n + 1)

end A211528

/-! ## A211528.P9041896763229680972

`A211525(n+1)+A211589(n+1)-A211588(n+1)`
-/

namespace A211528.P9041896763229680972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211525 (n + 1) + (A211589 (n + 1) - A211588 (n + 1))

end

end A211528.P9041896763229680972

namespace A211528

/-- `A211525(n+1)+A211589(n+1)-A211588(n+1)` -/
def P9041896763229680972.Spec : Prop :=
  ∀ n, P9041896763229680972.a n = A211528 (n + 1)

end A211528

/-!
# A211529: Number of -1..1 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two, four, five or six distinct values for every i,j,k<=n.

The programs for A211529, the canonical program `A211529.P292426756212088253` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211529 has offset 1).

The definition of A211529 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211529.P3379871905863007439

`ogf((8-10x-30x^2+28x^3+22x^4-4x^5)/(1-4x+2x^2+9x^3-10x^4-2x^5+4x^6))`
-/

namespace A211529.P3379871905863007439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -10, -30, 28, 22, -4] [1, -4, 2, 9, -10, -2, 4] n

end

end A211529.P3379871905863007439

namespace A211529

/-- `ogf((8-10x-30x^2+28x^3+22x^4-4x^5)/(1-4x+2x^2+9x^3-10x^4-2x^5+4x^6))` -/
def P3379871905863007439.Spec : Prop :=
  ∀ n, P3379871905863007439.a n = A211529 (n + 1)

end A211529

/-! ## A211529.P292426756212088253

`A211526(n+1)+2*A006327(n+4)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A211529

/-- `A211526(n+1)+2*A006327(n+4)` -/
def P292426756212088253.Spec : Prop :=
  ∀ n, P292426756212088253.a n = A211529 (n + 1)

theorem P292426756212088253.correct : P292426756212088253.Spec := by
  intro n
  simp only [A211529, Nat.add_sub_cancel]

end A211529

/-! ## A211529.P99239376552801081

`A211526(n+1)+A211528(n+1)-A211525(n+1)`
-/

namespace A211529.P99239376552801081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211526 (n + 1) + (A211528 (n + 1) - A211525 (n + 1))

end

end A211529.P99239376552801081

namespace A211529

/-- `A211526(n+1)+A211528(n+1)-A211525(n+1)` -/
def P99239376552801081.Spec : Prop :=
  ∀ n, P99239376552801081.a n = A211529 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P99239376552801081.correct : P99239376552801081.Spec := by
  intro n
  simp only [A211529, Nat.add_sub_cancel, A211529.P99239376552801081.a, A211529.P292426756212088253.a, A006327, A006327.P16731944309453537489.a, A211525, A211525.P18373832557662633230.a, A211526, A211526.P11396501206578348479.a, A211528, A211528.P14625012457903362307.a, A000045, A000045.P11838749114346432762.a, A061776, A061776.P6419063357440924845.a, A095121, A095121.P4101196610852856255.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A211529

/-! ## A211529.P4037292103592768589

`A211526(n+1)+A211568(n+1)-A211567(n+1)`
-/

namespace A211529.P4037292103592768589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211526 (n + 1) + (A211568 (n + 1) - A211567 (n + 1))

end

end A211529.P4037292103592768589

namespace A211529

/-- `A211526(n+1)+A211568(n+1)-A211567(n+1)` -/
def P4037292103592768589.Spec : Prop :=
  ∀ n, P4037292103592768589.a n = A211529 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4037292103592768589.correct : P4037292103592768589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211529] [A211529.P4037292103592768589.a, A211529.P292426756212088253.a] [A006327, A006327.P16731944309453537489.a, A211526, A211526.P11396501206578348479.a, A211567, A211567.P6793695605798828179.a, A211568, A211568.P2404391428240630472.a, A000045, A000045.P11838749114346432762.a, A061776, A061776.P6419063357440924845.a, A095121, A095121.P4101196610852856255.a]

end A211529

/-! ## A211529.P4542333454539872217

`A211526(n+1)+A211575(n+1)-A211574(n+1)`
-/

namespace A211529.P4542333454539872217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211526 (n + 1) + (A211575 (n + 1) - A211574 (n + 1))

end

end A211529.P4542333454539872217

namespace A211529

/-- `A211526(n+1)+A211575(n+1)-A211574(n+1)` -/
def P4542333454539872217.Spec : Prop :=
  ∀ n, P4542333454539872217.a n = A211529 (n + 1)

end A211529

/-! ## A211529.P4471104864840619986

`A211526(n+1)+A211589(n+1)-A211588(n+1)`
-/

namespace A211529.P4471104864840619986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211526 (n + 1) + (A211589 (n + 1) - A211588 (n + 1))

end

end A211529.P4471104864840619986

namespace A211529

/-- `A211526(n+1)+A211589(n+1)-A211588(n+1)` -/
def P4471104864840619986.Spec : Prop :=
  ∀ n, P4471104864840619986.a n = A211529 (n + 1)

end A211529

/-!
# A211530: Number of -1..1 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two, three, four, five or six distinct values for every i,j,k<=n.

The programs for A211530, the canonical program `A211530.P7512518524859659812` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211530 has offset 1).

The definition of A211530 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 327 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211530.P7512518524859659812

`ogf((8-10x-32x^2+28x^3+38x^4-18x^5-6x^6+4x^7)/(1-4x+16x^3-11x^4-19x^5+16x^6+6x^7-4x^8))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211530

/-- `ogf((8-10x-32x^2+28x^3+38x^4-18x^5-6x^6+4x^7)/(1-4x+16x^3-11x^4-19x^5+16x^6+6x^7-4x^8))` -/
def P7512518524859659812.Spec : Prop :=
  ∀ n, P7512518524859659812.a n = A211530 (n + 1)

theorem P7512518524859659812.correct : P7512518524859659812.Spec := by
  intro n
  simp only [A211530, Nat.add_sub_cancel]

end A211530

/-!
# A211531: Number of -1..1 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having one, two, three, four, five or six distinct values for every i,j,k<=n.

The programs for A211531, the canonical program `A211531.P11329524034808822807` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211531 has offset 1).

The definition of A211531 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 257 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211531.P11329524034808822807

`ogf((9-18x-31x^2+48x^3+45x^4-27x^5-23x^6+x^7+2x^8)/(1-5x+3x^2+17x^3-17x^4-22x^5+18x^6+14x^7-3x^8-2x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211531

/-- `ogf((9-18x-31x^2+48x^3+45x^4-27x^5-23x^6+x^7+2x^8)/(1-5x+3x^2+17x^3-17x^4-22x^5+18x^6+14x^7-3x^8-2x^9))` -/
def P11329524034808822807.Spec : Prop :=
  ∀ n, P11329524034808822807.a n = A211531 (n + 1)

theorem P11329524034808822807.correct : P11329524034808822807.Spec := by
  intro n
  simp only [A211531, Nat.add_sub_cancel]

end A211531

/-!
# A211532: Number of -1..1 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two, four, five, six or seven distinct values for every i,j,k<=n.

The programs for A211532, the canonical program `A211532.P5329358464109001340` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211532 has offset 1).

The definition of A211532 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 327 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211532.P5329358464109001340

`ogf((8-2x-36x^2+6x^3+46x^4-2x^5-12x^6)/(1-3x-2x^2+11x^3-x^4-12x^5+2x^6+4x^7))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211532

/-- `ogf((8-2x-36x^2+6x^3+46x^4-2x^5-12x^6)/(1-3x-2x^2+11x^3-x^4-12x^5+2x^6+4x^7))` -/
def P5329358464109001340.Spec : Prop :=
  ∀ n, P5329358464109001340.a n = A211532 (n + 1)

theorem P5329358464109001340.correct : P5329358464109001340.Spec := by
  intro n
  simp only [A211532, Nat.add_sub_cancel]

end A211532

/-! ## A211532.P12671297353698467628

`A259969(n+3)-A046523(A006155(n))`
-/

namespace A211532.P12671297353698467628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259969 (n + 3) - A046523 (A006155 n).toNat

end

end A211532.P12671297353698467628

namespace A211532

/-- `A259969(n+3)-A046523(A006155(n))` -/
def P12671297353698467628.Spec : Prop :=
  ∀ n, P12671297353698467628.a n = A211532 (n + 1)

end A211532

/-!
# A211533: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w=3x-5y.

The programs for A211533, the canonical program `A211533.P4781813923874727856` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211533 has offset 0).

The definition of A211533 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211533.P4781813923874727856

`ogf((x^2+2x^4+x^6+x^8)/(1-x-x^3+x^4-x^5+x^6+x^8-x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211533

/-- `ogf((x^2+2x^4+x^6+x^8)/(1-x-x^3+x^4-x^5+x^6+x^8-x^9))` -/
def P4781813923874727856.Spec : Prop :=
  ∀ n, P4781813923874727856.a n = A211533 n

theorem P4781813923874727856.correct : P4781813923874727856.Spec := by
  intro n
  simp only [A211533]

end A211533

/-! ## A211533.P6081768175336036254

`A001840(n)+Δ[A011858(n)]-n`
-/

namespace A211533.P6081768175336036254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011858 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001840 n + (f1 (n + 1) - f1 n - (n : ℤ))

end

end A211533.P6081768175336036254

namespace A211533

/-- `A001840(n)+Δ[A011858(n)]-n` -/
def P6081768175336036254.Spec : Prop :=
  ∀ n, P6081768175336036254.a n = A211533 n

end A211533

/-! ## A211533.P17442603005467426482

`A186355(n+1)-A047516(n+1)`
-/

namespace A211533.P17442603005467426482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186355 (n + 1) - A047516 (n + 1)

end

end A211533.P17442603005467426482

namespace A211533

/-- `A186355(n+1)-A047516(n+1)` -/
def P17442603005467426482.Spec : Prop :=
  ∀ n, P17442603005467426482.a n = A211533 n

end A211533

/-! ## A211533.P5744905239514303898

`A008676(n+1)+∑[A002264(n)]`
-/

namespace A211533.P5744905239514303898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008676 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211533.P5744905239514303898

namespace A211533

/-- `A008676(n+1)+∑[A002264(n)]` -/
def P5744905239514303898.Spec : Prop :=
  ∀ n, P5744905239514303898.a n = A211533 n

end A211533

/-! ## A211533.P2037225778009282121

`A057354(n+1)+A001840(n)-n`
-/

namespace A211533.P2037225778009282121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057354 (n + 1) + (A001840 n - (n : ℤ))

end

end A211533.P2037225778009282121

namespace A211533

/-- `A057354(n+1)+A001840(n)-n` -/
def P2037225778009282121.Spec : Prop :=
  ∀ n, P2037225778009282121.a n = A211533 n

end A211533

/-! ## A211533.P171730997940957778

`A011858(n+1)+A058937(n+2)-A011858(n)`
-/

namespace A211533.P171730997940957778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011858 (n + 1) + (A058937 (n + 2) - A011858 n)

end

end A211533.P171730997940957778

namespace A211533

/-- `A011858(n+1)+A058937(n+2)-A011858(n)` -/
def P171730997940957778.Spec : Prop :=
  ∀ n, P171730997940957778.a n = A211533 n

end A211533

/-! ## A211533.P8936472897060786123

`A211524(2*n)+A008672(n+1)-1`
-/

namespace A211533.P8936472897060786123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211524 (2 * n) + (A008672 (n + 1) - 1)

end

end A211533.P8936472897060786123

namespace A211533

/-- `A211524(2*n)+A008672(n+1)-1` -/
def P8936472897060786123.Spec : Prop :=
  ∀ n, P8936472897060786123.a n = A211533 n

end A211533

/-! ## A211533.P1414961743742435299

`(A208994(n+1)-A286717(2*n+1))/2`
-/

namespace A211533.P1414961743742435299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208994 (n + 1) - A286717 (2 * n + 1) : ℚ) / 2

end

end A211533.P1414961743742435299

namespace A211533

/-- `(A208994(n+1)-A286717(2*n+1))/2` -/
def P1414961743742435299.Spec : Prop :=
  ∀ n, P1414961743742435299.a n = (A211533 n : ℚ)

end A211533

/-! ## A211533.P8436148262732009934

`A011858(n+1)-A002264(A008732(n+1)-2)`
-/

namespace A211533.P8436148262732009934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011858 (n + 1) - A002264 (A008732 (n + 1) - 2).toNat

end

end A211533.P8436148262732009934

namespace A211533

/-- `A011858(n+1)-A002264(A008732(n+1)-2)` -/
def P8436148262732009934.Spec : Prop :=
  ∀ n, P8436148262732009934.a n = A211533 n

end A211533

/-! ## A211533.P11856593129905617597

`A011858(n+1)-A002264(A130520(n+6)-2)`
-/

namespace A211533.P11856593129905617597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011858 (n + 1) - A002264 (A130520 (n + 6) - 2).toNat

end

end A211533.P11856593129905617597

namespace A211533

/-- `A011858(n+1)-A002264(A130520(n+6)-2)` -/
def P11856593129905617597.Spec : Prop :=
  ∀ n, P11856593129905617597.a n = A211533 n

end A211533

/-! ## A211533.P15039985429585537545

`A004526(A032765(n)-A002266(n))-A002264(n)`
-/

namespace A211533.P15039985429585537545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A032765 n - A002266 n).toNat - A002264 n

end

end A211533.P15039985429585537545

namespace A211533

/-- `A004526(A032765(n)-A002266(n))-A002264(n)` -/
def P15039985429585537545.Spec : Prop :=
  ∀ n, P15039985429585537545.a n = A211533 n

end A211533

/-!
# A211534: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w = 3x + 3y.

The programs for A211534, the canonical program `A211534.P16987860604667639375` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211534 has offset 0).

The definition of A211534 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211534.P9939045289638384348

`floor(n/3)*(floor(n/3)-1)/2`
-/

namespace A211534.P9939045289638384348
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(n : ℚ) / 3⌋ * (⌊(n : ℚ) / 3⌋ - 1) : ℚ) / 2

end

end A211534.P9939045289638384348

namespace A211534

/-- `floor(n/3)*(floor(n/3)-1)/2` -/
def P9939045289638384348.Spec : Prop :=
  ∀ n, P9939045289638384348.a n = (A211534 n : ℚ)

end A211534

/-! ## A211534.P16847970424941161310

`ogf(x^6/(1-x-2x^3+2x^4+x^6-x^7))`
-/

namespace A211534.P16847970424941161310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 0, 1] [1, -1, 0, -2, 2, 0, 1, -1] n

end

end A211534.P16847970424941161310

namespace A211534

/-- `ogf(x^6/(1-x-2x^3+2x^4+x^6-x^7))` -/
def P16847970424941161310.Spec : Prop :=
  ∀ n, P16847970424941161310.a n = A211534 n

/-- Found by the tactic `generating_function`. -/
theorem P16847970424941161310.correct : P16847970424941161310.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211534, Nat.add_sub_cancel, A211534.P16847970424941161310.a, A211534.P16987860604667639375.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A211534

/-! ## A211534.P16987860604667639375

`a(n-1)+2*a(n-3)-2*a(n-4)-a(n-6)+a(n-7)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=0, a(6)=1`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211534

/-- `a(n-1)+2*a(n-3)-2*a(n-4)-a(n-6)+a(n-7)` -/
def P16987860604667639375.Spec : Prop :=
  ∀ n, P16987860604667639375.a n = A211534 n

theorem P16987860604667639375.correct : P16987860604667639375.Spec := by
  intro n
  simp only [A211534]

end A211534

/-! ## A211534.P2295887628068285448

`C(floor(n/3), 2)`
-/

namespace A211534.P2295887628068285448
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌊(n : ℚ) / 3⌋.toNat 2

end

end A211534.P2295887628068285448

namespace A211534

/-- `C(floor(n/3), 2)` -/
def P2295887628068285448.Spec : Prop :=
  ∀ n, (P2295887628068285448.a n : ℤ) = A211534 n

end A211534

/-! ## A211534.P5994094879178886354

`∑[gcd(n, round(n/3))]-n`
-/

namespace A211534.P5994094879178886354
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (SequenceMachineLib.roundAway ((n : ℚ) / 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A211534.P5994094879178886354

namespace A211534

/-- `∑[gcd(n, round(n/3))]-n` -/
def P5994094879178886354.Spec : Prop :=
  ∀ n, P5994094879178886354.a n = A211534 n

end A211534

/-! ## A211534.P11460487532800528516

`∑[floor(gcd(n-1, n%3)/3)]`
-/

namespace A211534.P11460487532800528516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.gcd ((n : ℤ) - 1) ((n % 3 : ℕ) : ℤ) : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211534.P11460487532800528516

namespace A211534

/-- `∑[floor(gcd(n-1, n%3)/3)]` -/
def P11460487532800528516.Spec : Prop :=
  ∀ n, P11460487532800528516.a n = A211534 n

end A211534

/-! ## A211534.P9778294923408312984

`∑[(2*ceil(n/3))%∑[char[3*n]]]`
-/

namespace A211534.P9778294923408312984
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * ⌈(n : ℚ) / 3⌉) ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211534.P9778294923408312984

namespace A211534

/-- `∑[(2*ceil(n/3))%∑[char[3*n]]]` -/
def P9778294923408312984.Spec : Prop :=
  ∀ n, P9778294923408312984.a n = A211534 n

end A211534

/-! ## A211534.P8019306060216699849

`A161680(floor(n/3))`
-/

namespace A211534.P8019306060216699849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 ⌊(n : ℚ) / 3⌋.toNat

end

end A211534.P8019306060216699849

namespace A211534

/-- `A161680(floor(n/3))` -/
def P8019306060216699849.Spec : Prop :=
  ∀ n, P8019306060216699849.a n = A211534 n

end A211534

/-! ## A211534.P11436759569470464549

`A000217(∑[char[3*(n+2)]])`
-/

namespace A211534.P11436759569470464549
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A211534.P11436759569470464549

namespace A211534

/-- `A000217(∑[char[3*(n+2)]])` -/
def P11436759569470464549.Spec : Prop :=
  ∀ n, P11436759569470464549.a n = A211534 n

end A211534

/-! ## A211534.P7146857887289405595

`sqrt(A000537(∑[char[3*(n+2)]]))`
-/

namespace A211534.P7146857887289405595
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A000537 (∑ j ∈ Finset.range (n + 1), f1 j) : ℝ)

end

end A211534.P7146857887289405595

namespace A211534

/-- `sqrt(A000537(∑[char[3*(n+2)]]))` -/
def P7146857887289405595.Spec : Prop :=
  ∀ n, P7146857887289405595.a n = (A211534 n : ℝ)

end A211534

/-! ## A211534.P15862768582069991894

`C(ceil((n-2)/3), 2)%A006094(n+1)`
-/

namespace A211534.P15862768582069991894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Nat.choose ⌈((n : ℤ) - 2 : ℚ) / 3⌉.toNat 2 : ℤ) (A006094 (n + 1))

end

end A211534.P15862768582069991894

namespace A211534

/-- `C(ceil((n-2)/3), 2)%A006094(n+1)` -/
def P15862768582069991894.Spec : Prop :=
  ∀ n, P15862768582069991894.a n = A211534 n

end A211534

/-! ## A211534.P6411622276855345619

`A152947(A008620(n))-1`
-/

namespace A211534.P6411622276855345619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152947 (A008620 n).toNat - 1

end

end A211534.P6411622276855345619

namespace A211534

/-- `A152947(A008620(n))-1` -/
def P6411622276855345619.Spec : Prop :=
  ∀ n, P6411622276855345619.a n = A211534 n

end A211534

/-! ## A211534.P7567061797665450448

`A130519(2*A002264(n))`
-/

namespace A211534.P7567061797665450448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130519 (2 * A002264 n).toNat

end

end A211534.P7567061797665450448

namespace A211534

/-- `A130519(2*A002264(n))` -/
def P7567061797665450448.Spec : Prop :=
  ∀ n, P7567061797665450448.a n = A211534 n

end A211534

/-! ## A211534.P8004385075185738928

`A393093(n)-A069905(n)`
-/

namespace A211534.P8004385075185738928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393093 n - A069905 n

end

end A211534.P8004385075185738928

namespace A211534

/-- `A393093(n)-A069905(n)` -/
def P8004385075185738928.Spec : Prop :=
  ∀ n, P8004385075185738928.a n = A211534 n

end A211534

/-! ## A211534.P300183062579937017

`A101882(n+1)-A042968(n+1)`
-/

namespace A211534.P300183062579937017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101882 (n + 1) - A042968 (n + 1)

end

end A211534.P300183062579937017

namespace A211534

/-- `A101882(n+1)-A042968(n+1)` -/
def P300183062579937017.Spec : Prop :=
  ∀ n, P300183062579937017.a n = A211534 n

end A211534

/-! ## A211534.P1763269015769104804

`A211546(n)-(A393095(n)+A069905(n))`
-/

namespace A211534.P1763269015769104804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211546 n - (A393095 n + A069905 n)

end

end A211534.P1763269015769104804

namespace A211534

/-- `A211546(n)-(A393095(n)+A069905(n))` -/
def P1763269015769104804.Spec : Prop :=
  ∀ n, P1763269015769104804.a n = A211534 n

end A211534

/-! ## A211534.P12261654073471188654

`A024163(A061891(n))`
-/

namespace A211534.P12261654073471188654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024163 (A061891 n).toNat

end

end A211534.P12261654073471188654

namespace A211534

/-- `A024163(A061891(n))` -/
def P12261654073471188654.Spec : Prop :=
  ∀ n, P12261654073471188654.a n = A211534 n

end A211534

/-! ## A211534.P8039806554513948637

`A024163(2*(n+1))`
-/

namespace A211534.P8039806554513948637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024163 (2 * (n + 1))

end

end A211534.P8039806554513948637

namespace A211534

/-- `A024163(2*(n+1))` -/
def P8039806554513948637.Spec : Prop :=
  ∀ n, P8039806554513948637.a n = A211534 n

end A211534

/-! ## A211534.P11289988587484179629

`A024165(2*(n+1))+A024165(2*n+1)`
-/

namespace A211534.P11289988587484179629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024165 (2 * (n + 1)) + A024165 (2 * n + 1)

end

end A211534.P11289988587484179629

namespace A211534

/-- `A024165(2*(n+1))+A024165(2*n+1)` -/
def P11289988587484179629.Spec : Prop :=
  ∀ n, P11289988587484179629.a n = A211534 n

end A211534

/-! ## A211534.P3409662311499171184

`∑{#}[floor(n/3)-1, #]`
-/

namespace A211534.P3409662311499171184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋ - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, k

end

end A211534.P3409662311499171184

namespace A211534

/-- `∑{#}[floor(n/3)-1, #]` -/
def P3409662311499171184.Spec : Prop :=
  ∀ n, (P3409662311499171184.a n : ℤ) = A211534 n

end A211534

/-!
# A211535: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w=4x+5y.

The programs for A211535, the canonical program `A211535.P2962801374352131108` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211535 has offset 0).

The definition of A211535 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211535.P6306880661137676358

`ogf(x^9/(1-x-x^4+x^6+x^9-x^10))`
-/

namespace A211535.P6306880661137676358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [1, -1, 0, 0, -1, 0, 1, 0, 0, 1, -1] n

end

end A211535.P6306880661137676358

namespace A211535

/-- `ogf(x^9/(1-x-x^4+x^6+x^9-x^10))` -/
def P6306880661137676358.Spec : Prop :=
  ∀ n, P6306880661137676358.a n = A211535 n

/-- Found by the tactic `generating_function`. -/
theorem P6306880661137676358.correct : P6306880661137676358.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211535, Nat.add_sub_cancel, A211535.P6306880661137676358.a, A211535.P2962801374352131108.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A211535

/-! ## A211535.P2962801374352131108

`a(n-1)+a(n-4)-a(n-6)-a(n-9)+a(n-10)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=0, a(6)=0, a(7)=0, a(8)=0, a(9)=1`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211535

/-- `a(n-1)+a(n-4)-a(n-6)-a(n-9)+a(n-10)` -/
def P2962801374352131108.Spec : Prop :=
  ∀ n, P2962801374352131108.a n = A211535 n

theorem P2962801374352131108.correct : P2962801374352131108.Spec := by
  intro n
  simp only [A211535]

end A211535

/-! ## A211535.P15329567612563933971

`A211522(n)-floor(n*n/8)`
-/

namespace A211535.P15329567612563933971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211522 n - ⌊(n : ℚ) * ((n : ℚ) / 8)⌋

end

end A211535.P15329567612563933971

namespace A211535

/-- `A211522(n)-floor(n*n/8)` -/
def P15329567612563933971.Spec : Prop :=
  ∀ n, P15329567612563933971.a n = A211535 n

end A211535

/-! ## A211535.P2384629416258763277

`A130519(abs(1-n))-A130520(n)`
-/

namespace A211535.P2384629416258763277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130519 |1 - (n : ℤ)|.toNat - A130520 n

end

end A211535.P2384629416258763277

namespace A211535

/-- `A130519(abs(1-n))-A130520(n)` -/
def P2384629416258763277.Spec : Prop :=
  ∀ n, P2384629416258763277.a n = A211535 n

end A211535

/-! ## A211535.P714731955549720506

`A033437(n+1)-(A033436(n)+n)`
-/

namespace A211535.P714731955549720506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033437 (n + 1) - (A033436 n + (n : ℤ))

end

end A211535.P714731955549720506

namespace A211535

/-- `A033437(n+1)-(A033436(n)+n)` -/
def P714731955549720506.Spec : Prop :=
  ∀ n, P714731955549720506.a n = A211535 n

end A211535

/-! ## A211535.P6451230110746045342

`∑[A004526(A065033(n)-A130497(n))]`
-/

namespace A211535.P6451230110746045342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A065033 n - A130497 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211535.P6451230110746045342

namespace A211535

/-- `∑[A004526(A065033(n)-A130497(n))]` -/
def P6451230110746045342.Spec : Prop :=
  ∀ n, P6451230110746045342.a n = A211535 n

end A211535

/-! ## A211535.P6254608319827141517

`∑[A004526(A004526(n+1)%A130497(n))]`
-/

namespace A211535.P6254608319827141517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (Int.tmod (A004526 (n + 1)) (A130497 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211535.P6254608319827141517

namespace A211535

/-- `∑[A004526(A004526(n+1)%A130497(n))]` -/
def P6254608319827141517.Spec : Prop :=
  ∀ n, P6254608319827141517.a n = A211535 n

end A211535

/-! ## A211535.P13858249205031813727

`A008619(∑[A008619(n)])-A008732(n)`
-/

namespace A211535.P13858249205031813727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - A008732 n

end

end A211535.P13858249205031813727

namespace A211535

/-- `A008619(∑[A008619(n)])-A008732(n)` -/
def P13858249205031813727.Spec : Prop :=
  ∀ n, P13858249205031813727.a n = A211535 n

end A211535

/-!
# A211536: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w=4x-5y.

The programs for A211536, the canonical program `A211536.P3422561043178415085` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211536 has offset 0).

The definition of A211536 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211536.P5949110346956897100

`ogf((2x^3+x^4+x^5+2x^6+x^9)/(1-x-x^4+x^6+x^9-x^10))`
-/

namespace A211536.P5949110346956897100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 2, 1, 1, 2, 0, 0, 1] [1, -1, 0, 0, -1, 0, 1, 0, 0, 1, -1] n

end

end A211536.P5949110346956897100

namespace A211536

/-- `ogf((2x^3+x^4+x^5+2x^6+x^9)/(1-x-x^4+x^6+x^9-x^10))` -/
def P5949110346956897100.Spec : Prop :=
  ∀ n, P5949110346956897100.a n = A211536 n

/-- Found by the tactic `generating_function`. -/
theorem P5949110346956897100.correct : P5949110346956897100.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211536, Nat.add_sub_cancel, A211536.P5949110346956897100.a, A211536.P3422561043178415085.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A211536

/-! ## A211536.P3422561043178415085

`a(n-1)+a(n-4)-a(n-6)-a(n-9)+a(n-10)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=2, a(4)=3, a(5)=4, a(6)=6, a(7)=8, a(8)=11, a(9)=14`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211536

/-- `a(n-1)+a(n-4)-a(n-6)-a(n-9)+a(n-10)` -/
def P3422561043178415085.Spec : Prop :=
  ∀ n, P3422561043178415085.a n = A211536 n

theorem P3422561043178415085.correct : P3422561043178415085.Spec := by
  intro n
  simp only [A211536]

end A211536

/-! ## A211536.P1430502093175084468

`∑[(∑[(n*∑[n²])%5]+n)%comp[5*n]]`
-/

namespace A211536.P1430502093175084468
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f3 j) % 5

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j + n) % SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211536.P1430502093175084468

namespace A211536

/-- `∑[(∑[(n*∑[n²])%5]+n)%comp[5*n]]` -/
def P1430502093175084468.Spec : Prop :=
  ∀ n, (P1430502093175084468.a n : ℤ) = A211536 n

end A211536

/-! ## A211536.P9157912739572388753

`∑[A047560(n+1)%A047201(n+1)]`
-/

namespace A211536.P9157912739572388753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A047560 (n + 1)) (A047201 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211536.P9157912739572388753

namespace A211536

/-- `∑[A047560(n+1)%A047201(n+1)]` -/
def P9157912739572388753.Spec : Prop :=
  ∀ n, P9157912739572388753.a n = A211536 n

end A211536

/-! ## A211536.P2963317949838532558

`Δ[A011892(n)]-∑[A002265(n)]`
-/

namespace A211536.P2963317949838532558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011892 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A211536.P2963317949838532558

namespace A211536

/-- `Δ[A011892(n)]-∑[A002265(n)]` -/
def P2963317949838532558.Spec : Prop :=
  ∀ n, P2963317949838532558.a n = A211536 n

end A211536

/-! ## A211536.P3255517599472554957

`A211535(n)+A008611(A212979(n))`
-/

namespace A211536.P3255517599472554957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211535 n + A008611 (A212979 n).toNat

end

end A211536.P3255517599472554957

namespace A211536

/-- `A211535(n)+A008611(A212979(n))` -/
def P3255517599472554957.Spec : Prop :=
  ∀ n, P3255517599472554957.a n = A211536 n

end A211536

/-! ## A211536.P7243061950614666005

`A130497(∑[n])-A025772(n)`
-/

namespace A211536.P7243061950614666005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130497 (∑ j ∈ Finset.range (n + 1), f1 j) - A025772 n

end

end A211536.P7243061950614666005

namespace A211536

/-- `A130497(∑[n])-A025772(n)` -/
def P7243061950614666005.Spec : Prop :=
  ∀ n, P7243061950614666005.a n = A211536 n

end A211536

/-!
# A211537: Smallest number k such that the sum of prime factors of k (counted with multiplicity) equals n times a nontrivial integer power.

The programs for A211537, there is no canonical definition to state claims against.
-/

/-! ## A211537.P11359640166587864790

`A211144(1+n)%A038872(A100752(n))`
-/

namespace A211537.P11359640166587864790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A211144 (1 + n)) (A038872 (A100752 n).toNat)

end

end A211537.P11359640166587864790

/-! ## A211537.P6866953605041577318

`A211144(ϕ²-(ϕ-n))%(A139610(A218471(n))-n)`
-/

namespace A211537.P6866953605041577318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A211144 (SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 - (Real.goldenRatio - (n : ℝ)))).toNat) (A139610 (A218471 n).toNat - (n : ℤ))

end

end A211537.P6866953605041577318

/-! ## A211537.P886706442831084895

`A211144(n+1)%A333035(n)`
-/

namespace A211537.P886706442831084895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A211144 (n + 1)) (A333035 n)

end

end A211537.P886706442831084895

/-! ## A211537.P10772582572041339273

`A211144(n+1)%A271991(n)`
-/

namespace A211537.P10772582572041339273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A211144 (n + 1)) (A271991 n)

end

end A211537.P10772582572041339273

/-! ## A211537.P11728179516803775686

`A211144(n+1)%A096065(n)`
-/

namespace A211537.P11728179516803775686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A211144 (n + 1)) (A096065 n)

end

end A211537.P11728179516803775686

/-!
# A211538: Number of ordered triples (w,x,y) with all terms in {1,...,n} and 2w=2n-2x-y.

The programs for A211538, the canonical program `A211538.P18207268511497049019` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211538 has offset 1).

The definition of A211538 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211538.P15020252192514845363

`ogf((x^3+2x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A211538.P15020252192514845363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 1, 2] [1, -1, -2, 2, 1, -1] n

end

end A211538.P15020252192514845363

namespace A211538

/-- `ogf((x^3+2x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P15020252192514845363.Spec : Prop :=
  ∀ n, P15020252192514845363.a n = A211538 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15020252192514845363.correct : P15020252192514845363.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211538, Nat.add_sub_cancel, A211538.P15020252192514845363.a, A211538.P18207268511497049019.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A211538

/-! ## A211538.P15537981221398106273

`(6*(n+1)²-26*(n+1)+25-(2*(n+1)-7)*(-1)^(n+1))/16`
-/

namespace A211538.P15537981221398106273
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 * (n + 1) ^ 2 : ℤ) - (26 * (n + 1) : ℤ) + 25 - ((2 * (n + 1) : ℤ) - 7) * (-1) ^ (n + 1) : ℚ) / 16

end

end A211538.P15537981221398106273

namespace A211538

/-- `(6*(n+1)²-26*(n+1)+25-(2*(n+1)-7)*(-1)^(n+1))/16` -/
def P15537981221398106273.Spec : Prop :=
  ∀ n, P15537981221398106273.a n = (A211538 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15537981221398106273.correct : P15537981221398106273.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A211538, Nat.add_sub_cancel, A211538.P15537981221398106273.a, A211538.P18207268511497049019.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A211538, Nat.add_sub_cancel, A211538.P15537981221398106273.a, A211538.P18207268511497049019.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A211538

/-! ## A211538.P18207268511497049019

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=3`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211538

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P18207268511497049019.Spec : Prop :=
  ∀ n, P18207268511497049019.a n = A211538 (n + 1)

theorem P18207268511497049019.correct : P18207268511497049019.Spec := by
  intro n
  simp only [A211538, Nat.add_sub_cancel]

end A211538

/-! ## A211538.P4550124165738366739

`∑{#}[n-2-ceil((n-2)/2), #+ceil((n-2)/2)]`
-/

namespace A211538.P4550124165738366739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2 - ⌈((n : ℤ) - 2 : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((k : ℤ) + ⌈((n : ℤ) - 2 : ℚ) / 2⌉)

end

end A211538.P4550124165738366739

namespace A211538

/-- `∑{#}[n-2-ceil((n-2)/2), #+ceil((n-2)/2)]` -/
def P4550124165738366739.Spec : Prop :=
  ∀ n, P4550124165738366739.a n = A211538 (n + 1)

end A211538

/-! ## A211538.P14528032646931648163

`floor(∑[(lcm(2, 1-n)-1)/2])`
-/

namespace A211538.P14528032646931648163
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Int.lcm 2 (1 - (n : ℤ)) : ℤ) - 1 : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A211538.P14528032646931648163

namespace A211538

/-- `floor(∑[(lcm(2, 1-n)-1)/2])` -/
def P14528032646931648163.Spec : Prop :=
  ∀ n, P14528032646931648163.a n = A211538 (n + 1)

end A211538

/-! ## A211538.P16337709503706567951

`∑[a(n-2)+gcd(2, n)]` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A211538.P16337709503706567951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0] fun n f1 =>
  f1 (n - 2) + Nat.gcd 2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211538.P16337709503706567951

namespace A211538

/-- `∑[a(n-2)+gcd(2, n)]` -/
def P16337709503706567951.Spec : Prop :=
  ∀ n, (P16337709503706567951.a n : ℤ) = A211538 (n + 1)

end A211538

/-! ## A211538.P3061367287141588020

`ceil((C(comp[3*n+4], 2)-2)/3)`
-/

namespace A211538.P3061367287141588020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) 2 : ℤ) - 2 : ℚ) / 3⌉

end

end A211538.P3061367287141588020

namespace A211538

/-- `ceil((C(comp[3*n+4], 2)-2)/3)` -/
def P3061367287141588020.Spec : Prop :=
  ∀ n, P3061367287141588020.a n = A211538 (n + 1)

end A211538

/-! ## A211538.P14370783349946512145

`∑[floor(n/a(n-1))]+∑[n]` with `a(0)=0, a(1)=-1`
-/

namespace A211538.P14370783349946512145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, -1] fun n f1 =>
  ⌊(n : ℚ) / (f1 (n - 1) : ℚ)⌋

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A211538.P14370783349946512145

namespace A211538

/-- `∑[floor(n/a(n-1))]+∑[n]` -/
def P14370783349946512145.Spec : Prop :=
  ∀ n, P14370783349946512145.a n = A211538 (n + 1)

end A211538

/-! ## A211538.P11325151680696773760

`∑[(n-3)/(and(1, n)+1)]+n+3`
-/

namespace A211538.P11325151680696773760
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 3 : ℚ) / (Nat.land 1 n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 3 : ℚ)

end

end A211538.P11325151680696773760

namespace A211538

/-- `∑[(n-3)/(and(1, n)+1)]+n+3` -/
def P11325151680696773760.Spec : Prop :=
  ∀ n, P11325151680696773760.a n = (A211538 (n + 1) : ℚ)

end A211538

/-! ## A211538.P113557832341213017

`∑[3-a(n-1)]+a(n-2)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1`
-/

namespace A211538.P113557832341213017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 1] fun n f1 =>
  3 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 2)

end

end A211538.P113557832341213017

namespace A211538

/-- `∑[3-a(n-1)]+a(n-2)` -/
def P113557832341213017.Spec : Prop :=
  ∀ n, P113557832341213017.a n = A211538 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P113557832341213017.correct : P113557832341213017.Spec := by
  sequence_tactic Tactics.keepers_merged [A211538] [A211538.P113557832341213017.f1, A211538.P113557832341213017.a, A211538.P18207268511497049019.a] []

end A211538

/-! ## A211538.P17219458123038366943

`∑[(n-3)/gcd(n+1, n-1)]+n+3`
-/

namespace A211538.P17219458123038366943
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 3 : ℚ) / (Int.gcd (n + 1 : ℤ) ((n : ℤ) - 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 3 : ℚ)

end

end A211538.P17219458123038366943

namespace A211538

/-- `∑[(n-3)/gcd(n+1, n-1)]+n+3` -/
def P17219458123038366943.Spec : Prop :=
  ∀ n, P17219458123038366943.a n = (A211538 (n + 1) : ℚ)

end A211538

/-! ## A211538.P11230197672621111196

`∑[A029578(abs(1-n))]`
-/

namespace A211538.P11230197672621111196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211538.P11230197672621111196

namespace A211538

/-- `∑[A029578(abs(1-n))]` -/
def P11230197672621111196.Spec : Prop :=
  ∀ n, P11230197672621111196.a n = A211538 (n + 1)

end A211538

/-! ## A211538.P18263077859080632055

`Δ[A111384(abs(1-n))]`
-/

namespace A211538.P18263077859080632055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111384 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A211538.P18263077859080632055

namespace A211538

/-- `Δ[A111384(abs(1-n))]` -/
def P18263077859080632055.Spec : Prop :=
  ∀ n, P18263077859080632055.a n = A211538 (n + 1)

end A211538

/-! ## A211538.P7811557672776208054

`∑[abs(1-n)-A057979(n)]`
-/

namespace A211538.P7811557672776208054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)| - A057979 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211538.P7811557672776208054

namespace A211538

/-- `∑[abs(1-n)-A057979(n)]` -/
def P7811557672776208054.Spec : Prop :=
  ∀ n, P7811557672776208054.a n = A211538 (n + 1)

end A211538

/-! ## A211538.P15256654383036339855

`∑[A065262(n+1)%(n+2)-1]`
-/

namespace A211538.P15256654383036339855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065262 (n + 1)) (n + 2 : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211538.P15256654383036339855

namespace A211538

/-- `∑[A065262(n+1)%(n+2)-1]` -/
def P15256654383036339855.Spec : Prop :=
  ∀ n, P15256654383036339855.a n = A211538 (n + 1)

end A211538

/-! ## A211538.P3222476092071748980

`A085787(n)-A079524(n)`
-/

namespace A211538.P3222476092071748980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085787 n - A079524 n

end

end A211538.P3222476092071748980

namespace A211538

/-- `A085787(n)-A079524(n)` -/
def P3222476092071748980.Spec : Prop :=
  ∀ n, P3222476092071748980.a n = A211538 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3222476092071748980.correct : P3222476092071748980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211538] [A211538.P3222476092071748980.a, A211538.P18207268511497049019.a] [A079524, A079524.P3834706986573524991.a, A085787, A085787.P15793213974452487297.a]

end A211538

/-! ## A211538.P2734424877479986612

`A144065(n)-A042948(n)`
-/

namespace A211538.P2734424877479986612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144065 n - A042948 n

end

end A211538.P2734424877479986612

namespace A211538

/-- `A144065(n)-A042948(n)` -/
def P2734424877479986612.Spec : Prop :=
  ∀ n, P2734424877479986612.a n = A211538 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2734424877479986612.correct : P2734424877479986612.Spec := by
  sequence_tactic Tactics.window7_closers_references [A211538] [A211538.P2734424877479986612.a, A211538.P18207268511497049019.a] [A042948, A042948.P9013836715611112494.a, A144065, A144065.P6303385319579030473.a]

end A211538

/-! ## A211538.P4872953420816805442

`A014848(n)-A210977(n)`
-/

namespace A211538.P4872953420816805442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014848 n - A210977 n

end

end A211538.P4872953420816805442

namespace A211538

/-- `A014848(n)-A210977(n)` -/
def P4872953420816805442.Spec : Prop :=
  ∀ n, P4872953420816805442.a n = A211538 (n + 1)

end A211538

/-! ## A211538.P16977113581749156803

`A193053(n)-A052905(n)`
-/

namespace A211538.P16977113581749156803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193053 n - A052905 n

end

end A211538.P16977113581749156803

namespace A211538

/-- `A193053(n)-A052905(n)` -/
def P16977113581749156803.Spec : Prop :=
  ∀ n, P16977113581749156803.a n = A211538 (n + 1)

end A211538

/-! ## A211538.P13904169859923119110

`A195020(n)-A055998(n)`
-/

namespace A211538.P13904169859923119110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195020 n - A055998 n

end

end A211538.P13904169859923119110

namespace A211538

/-- `A195020(n)-A055998(n)` -/
def P13904169859923119110.Spec : Prop :=
  ∀ n, P13904169859923119110.a n = A211538 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13904169859923119110.correct : P13904169859923119110.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211538] [A211538.P13904169859923119110.a, A211538.P18207268511497049019.a] [A055998, A055998.P11381458021141887221.a, A195020, A195020.P12672019092239494020.a]

end A211538

/-!
# A211539: Number of ordered triples (w,x,y) with all terms in {1,...,n} and 2w = 2n - 2x + y.

The programs for A211539, the canonical program `A211539.P10983255820154818639` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211539 has offset 0).

The definition of A211539 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211539.P5906617647207507180

`ogf((2x^2+x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A211539.P5906617647207507180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 1] [1, -1, -2, 2, 1, -1] n

end

end A211539.P5906617647207507180

namespace A211539

/-- `ogf((2x^2+x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P5906617647207507180.Spec : Prop :=
  ∀ n, P5906617647207507180.a n = A211539 n

/-- Found by the tactic `generating_function`. -/
theorem P5906617647207507180.correct : P5906617647207507180.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211539, Nat.add_sub_cancel, A211539.P5906617647207507180.a, A211539.P10983255820154818639.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A211539

/-! ## A211539.P16162649549312543322

`1/16*(6*n²+2*n-3+(2*n+3)*(-1)^n)`
-/

namespace A211539.P16162649549312543322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 16 * ((6 * n ^ 2 + 2 * n : ℤ) - 3 + (2 * n + 3 : ℤ) * (-1) ^ n : ℚ)

end

end A211539.P16162649549312543322

namespace A211539

/-- `1/16*(6*n²+2*n-3+(2*n+3)*(-1)^n)` -/
def P16162649549312543322.Spec : Prop :=
  ∀ n, P16162649549312543322.a n = (A211539 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16162649549312543322.correct : P16162649549312543322.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A211539, Nat.add_sub_cancel, A211539.P16162649549312543322.a, A211539.P10983255820154818639.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A211539, Nat.add_sub_cancel, A211539.P16162649549312543322.a, A211539.P10983255820154818639.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A211539

/-! ## A211539.P10983255820154818639

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=3, a(4)=7`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211539

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P10983255820154818639.Spec : Prop :=
  ∀ n, P10983255820154818639.a n = A211539 n

theorem P10983255820154818639.correct : P10983255820154818639.Spec := by
  intro n
  simp only [A211539]

end A211539

/-! ## A211539.P6208067785183614596

`A001318(n+1)-(n+1)`
-/

namespace A211539.P6208067785183614596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 (n + 1) - (n + 1 : ℤ)

end

end A211539.P6208067785183614596

namespace A211539

/-- `A001318(n+1)-(n+1)` -/
def P6208067785183614596.Spec : Prop :=
  ∀ n, P6208067785183614596.a n = A211539 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6208067785183614596.correct : P6208067785183614596.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211539] [A211539.P6208067785183614596.a, A211539.P10983255820154818639.a] [A001318, A001318.P1703379608458692801.a]

end A211539

/-! ## A211539.P567227973120314165

`∑{#}[n-(floor((n+1)/2)+1), #+floor((n+1)/2)+1]`
-/

namespace A211539.P567227973120314165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (⌊(n + 1 : ℚ) / 2⌋ + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((k : ℤ) + (⌊(n + 1 : ℚ) / 2⌋ + 1))

end

end A211539.P567227973120314165

namespace A211539

/-- `∑{#}[n-(floor((n+1)/2)+1), #+floor((n+1)/2)+1]` -/
def P567227973120314165.Spec : Prop :=
  ∀ n, P567227973120314165.a n = A211539 n

end A211539

/-! ## A211539.P2219155740646577285

`∑[floor(n/(n%2+1))]`
-/

namespace A211539.P2219155740646577285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / ((n % 2 + 1 : ℕ) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211539.P2219155740646577285

namespace A211539

/-- `∑[floor(n/(n%2+1))]` -/
def P2219155740646577285.Spec : Prop :=
  ∀ n, P2219155740646577285.a n = A211539 n

end A211539

/-! ## A211539.P3116351928429372550

`∑[floor(n/gcd(2, n+1))]`
-/

namespace A211539.P3116351928429372550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (Nat.gcd 2 (n + 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211539.P3116351928429372550

namespace A211539

/-- `∑[floor(n/gcd(2, n+1))]` -/
def P3116351928429372550.Spec : Prop :=
  ∀ n, P3116351928429372550.a n = A211539 n

end A211539

/-! ## A211539.P14957040458960085180

`∑[floor(n/(and(1, n)+1))]`
-/

namespace A211539.P14957040458960085180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (Nat.land 1 n + 1 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211539.P14957040458960085180

namespace A211539

/-- `∑[floor(n/(and(1, n)+1))]` -/
def P14957040458960085180.Spec : Prop :=
  ∀ n, P14957040458960085180.a n = A211539 n

end A211539

/-! ## A211539.P10654733719072724578

`∑[(∑[n]-1)%(n+1)]`
-/

namespace A211539.P10654733719072724578
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211539.P10654733719072724578

namespace A211539

/-- `∑[(∑[n]-1)%(n+1)]` -/
def P10654733719072724578.Spec : Prop :=
  ∀ n, P10654733719072724578.a n = A211539 n

end A211539

/-! ## A211539.P10278890768355447518

`∑[lcm(2, n+1)/2-1]`
-/

namespace A211539.P10278890768355447518
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (n + 1) : ℚ) / 2 - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211539.P10278890768355447518

namespace A211539

/-- `∑[lcm(2, n+1)/2-1]` -/
def P10278890768355447518.Spec : Prop :=
  ∀ n, P10278890768355447518.a n = (A211539 n : ℚ)

end A211539

/-! ## A211539.P17079477404381848552

`∑[floor(gcd(2*n, n²)/2)]`
-/

namespace A211539.P17079477404381848552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.gcd (2 * n) (n ^ 2) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211539.P17079477404381848552

namespace A211539

/-- `∑[floor(gcd(2*n, n²)/2)]` -/
def P17079477404381848552.Spec : Prop :=
  ∀ n, P17079477404381848552.a n = A211539 n

end A211539

/-! ## A211539.P17227786981633384569

`∑[gcd((n+1)², ∑[n])-1]`
-/

namespace A211539.P17227786981633384569
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd ((n + 1) ^ 2) (∑ j ∈ Finset.range (n + 1), f2 j) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211539.P17227786981633384569

namespace A211539

/-- `∑[gcd((n+1)², ∑[n])-1]` -/
def P17227786981633384569.Spec : Prop :=
  ∀ n, P17227786981633384569.a n = A211539 n

end A211539

/-! ## A211539.P2267068208608451654

`∑[floor(lcm(n, ∑[n])/(n+1))]`
-/

namespace A211539.P2267068208608451654
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lcm n (∑ j ∈ Finset.range (n + 1), f2 j) : ℚ) / (n + 1 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211539.P2267068208608451654

namespace A211539

/-- `∑[floor(lcm(n, ∑[n])/(n+1))]` -/
def P2267068208608451654.Spec : Prop :=
  ∀ n, P2267068208608451654.a n = A211539 n

end A211539

/-! ## A211539.P8397533216905665976

`∑[floor(n/(2-and(1, n-1)))]`
-/

namespace A211539.P8397533216905665976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (2 - Int.land 1 ((n : ℤ) - 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211539.P8397533216905665976

namespace A211539

/-- `∑[floor(n/(2-and(1, n-1)))]` -/
def P8397533216905665976.Spec : Prop :=
  ∀ n, P8397533216905665976.a n = A211539 n

end A211539

/-! ## A211539.P1441997221645480439

`∑[n]-C(floor((n+3)/2), 2)`
-/

namespace A211539.P1441997221645480439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.choose ⌊(n + 3 : ℚ) / 2⌋.toNat 2 : ℤ)

end

end A211539.P1441997221645480439

namespace A211539

/-- `∑[n]-C(floor((n+3)/2), 2)` -/
def P1441997221645480439.Spec : Prop :=
  ∀ n, P1441997221645480439.a n = A211539 n

end A211539

/-! ## A211539.P14412221981691217158

`∑[∑[n]/a(n-1)]-n` with `a(0)=0, a(1)=1`
-/

namespace A211539.P14412221981691217158
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℚ)

end

end A211539.P14412221981691217158

namespace A211539

/-- `∑[∑[n]/a(n-1)]-n` -/
def P14412221981691217158.Spec : Prop :=
  ∀ n, P14412221981691217158.a n = (A211539 n : ℚ)

end A211539

/-! ## A211539.P7416954857571795259

`∑[a(n-2)!]+a(n-2)` with `a(0)=0, a(1)=0, a(2)=2`
-/

namespace A211539.P7416954857571795259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2] fun n f1 =>
  Nat.factorial (f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 2)

end

end A211539.P7416954857571795259

namespace A211539

/-- `∑[a(n-2)!]+a(n-2)` -/
def P7416954857571795259.Spec : Prop :=
  ∀ n, (P7416954857571795259.a n : ℤ) = A211539 n

end A211539

/-! ## A211539.P6137807314250400871

`∑[gcd(∑[n+2], ∑[n+1])]-(n+1)`
-/

namespace A211539.P6137807314250400871
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (∑ j ∈ Finset.range (n + 1), f2 j) (∑ j ∈ Finset.range (n + 1), f3 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n + 1 : ℤ)

end

end A211539.P6137807314250400871

namespace A211539

/-- `∑[gcd(∑[n+2], ∑[n+1])]-(n+1)` -/
def P6137807314250400871.Spec : Prop :=
  ∀ n, P6137807314250400871.a n = A211539 n

end A211539

/-! ## A211539.P6009424859664213798

`∑[3-a(n-1)]+a(n-2)` with `a(0)=0, a(1)=0, a(2)=2`
-/

namespace A211539.P6009424859664213798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2] fun n f1 =>
  3 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 2)

end

end A211539.P6009424859664213798

namespace A211539

/-- `∑[3-a(n-1)]+a(n-2)` -/
def P6009424859664213798.Spec : Prop :=
  ∀ n, P6009424859664213798.a n = A211539 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6009424859664213798.correct : P6009424859664213798.Spec := by
  sequence_tactic Tactics.keepers_merged [A211539] [A211539.P6009424859664213798.f1, A211539.P6009424859664213798.a, A211539.P10983255820154818639.a] []

end A211539

/-! ## A211539.P7168333742037231785

`∑[2*a(n-2)-a(n-4)]` with `a(0)=0, a(1)=0, a(2)=2, a(3)=1`
-/

namespace A211539.P7168333742037231785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2, 1] fun n f1 =>
  2 * f1 (n - 2) - f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211539.P7168333742037231785

namespace A211539

/-- `∑[2*a(n-2)-a(n-4)]` -/
def P7168333742037231785.Spec : Prop :=
  ∀ n, P7168333742037231785.a n = A211539 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7168333742037231785.correct : P7168333742037231785.Spec := by
  sequence_tactic Tactics.keepers_merged [A211539] [A211539.P7168333742037231785.f1, A211539.P7168333742037231785.a, A211539.P10983255820154818639.a] []

end A211539

/-!
# A211540: Number of ordered triples (w,x,y) with all terms in {1..n} and 2w = 3x + 4y.

The programs for A211540, the canonical program `A211540.P9449273519256082514` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211540 has offset 0).

The definition of A211540 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211540.P9449273519256082514

`round((n-2)²/12)`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211540

/-- `round((n-2)²/12)` -/
def P9449273519256082514.Spec : Prop :=
  ∀ n, P9449273519256082514.a n = A211540 n

theorem P9449273519256082514.correct : P9449273519256082514.Spec := by
  intro n
  simp only [A211540]

end A211540

/-! ## A211540.P2532462170302399175

`n-5+a(n-6)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=1`
-/

namespace A211540.P2532462170302399175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 0, 1] fun n a =>
  (n : ℤ) - 5 + a (n - 6)

end

end A211540.P2532462170302399175

namespace A211540

/-- `n-5+a(n-6)` -/
def P2532462170302399175.Spec : Prop :=
  ∀ n, P2532462170302399175.a n = A211540 n

end A211540

/-! ## A211540.P3076038106570891095

`ogf(x^5/(1-x-x^2+x^4+x^5-x^6))`
-/

namespace A211540.P3076038106570891095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 1] [1, -1, -1, 0, 1, 1, -1] n

end

end A211540.P3076038106570891095

namespace A211540

/-- `ogf(x^5/(1-x-x^2+x^4+x^5-x^6))` -/
def P3076038106570891095.Spec : Prop :=
  ∀ n, P3076038106570891095.a n = A211540 n

end A211540

/-! ## A211540.P11952388857748413451

`∑{#}[floor(n/3)-1, floor((n-(#+1))/2)-(#+1)]`
-/

namespace A211540.P11952388857748413451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (⌊((n : ℤ) - (k + 1 : ℤ) : ℚ) / 2⌋ - (k + 1 : ℤ))

end

end A211540.P11952388857748413451

namespace A211540

/-- `∑{#}[floor(n/3)-1, floor((n-(#+1))/2)-(#+1)]` -/
def P11952388857748413451.Spec : Prop :=
  ∀ n, P11952388857748413451.a n = A211540 n

end A211540

/-! ## A211540.P17544219525543746944

`∑[ceil(xor(1, 1+n)/6)]-n`
-/

namespace A211540.P17544219525543746944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 (1 + n) : ℚ) / 6⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A211540.P17544219525543746944

namespace A211540

/-- `∑[ceil(xor(1, 1+n)/6)]-n` -/
def P17544219525543746944.Spec : Prop :=
  ∀ n, P17544219525543746944.a n = A211540 n

end A211540

/-! ## A211540.P5920988637849767510

`∑[ceil(n/2)%∑[char[3*n]]]`
-/

namespace A211540.P5920988637849767510
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈(n : ℚ) / 2⌉ ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211540.P5920988637849767510

namespace A211540

/-- `∑[ceil(n/2)%∑[char[3*n]]]` -/
def P5920988637849767510.Spec : Prop :=
  ∀ n, P5920988637849767510.a n = A211540 n

end A211540

/-! ## A211540.P20852233251178582

`∑[round(xor(1, n)/6)]-floor(n/2)`
-/

namespace A211540.P20852233251178582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 1 n : ℚ) / 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ⌊(n : ℚ) / 2⌋

end

end A211540.P20852233251178582

namespace A211540

/-- `∑[round(xor(1, n)/6)]-floor(n/2)` -/
def P20852233251178582.Spec : Prop :=
  ∀ n, P20852233251178582.a n = A211540 n

end A211540

/-! ## A211540.P17326595118033168412

`floor(a(n-2)+(n-2)/3)` with `a(0)=0, a(1)=0`
-/

namespace A211540.P17326595118033168412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  ⌊(a (n - 2) : ℚ) + ((n : ℤ) - 2 : ℚ) / 3⌋

end

end A211540.P17326595118033168412

namespace A211540

/-- `floor(a(n-2)+(n-2)/3)` -/
def P17326595118033168412.Spec : Prop :=
  ∀ n, P17326595118033168412.a n = A211540 n

end A211540

/-! ## A211540.P11141474294885881771

`a(n-2)-floor((4-n)/3)` with `a(0)=0, a(1)=0`
-/

namespace A211540.P11141474294885881771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  a (n - 2) - ⌊(4 - (n : ℤ) : ℚ) / 3⌋

end

end A211540.P11141474294885881771

namespace A211540

/-- `a(n-2)-floor((4-n)/3)` -/
def P11141474294885881771.Spec : Prop :=
  ∀ n, P11141474294885881771.a n = A211540 n

end A211540

/-! ## A211540.P2896108728427698000

`1/72*(47+9*(-1)^(n+1)+16*cos(2*π*(n+1)/3)+6*(n+1)²-36*(n+1))`
-/

namespace A211540.P2896108728427698000
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 72 : ℝ) * ((47 + 9 * (-1) ^ (n + 1) : ℝ) + 16 * Real.cos (2 * Real.pi * ((n + 1 : ℚ) / 3 : ℝ)) + (6 * (n + 1) ^ 2 : ℝ) - (36 * (n + 1) : ℝ))

end

end A211540.P2896108728427698000

namespace A211540

/-- `1/72*(47+9*(-1)^(n+1)+16*cos(2*π*(n+1)/3)+6*(n+1)²-36*(n+1))` -/
def P2896108728427698000.Spec : Prop :=
  ∀ n, P2896108728427698000.a n = (A211540 n : ℝ)

end A211540

/-! ## A211540.P6630614008020687540

`A069905(abs(2-n))`
-/

namespace A211540.P6630614008020687540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069905 |2 - (n : ℤ)|.toNat

end

end A211540.P6630614008020687540

namespace A211540

/-- `A069905(abs(2-n))` -/
def P6630614008020687540.Spec : Prop :=
  ∀ n, P6630614008020687540.a n = A211540 n

end A211540

/-! ## A211540.P12626203379205534949

`A253186(n+1)-n`
-/

namespace A211540.P12626203379205534949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253186 (n + 1) - (n : ℤ)

end

end A211540.P12626203379205534949

namespace A211540

/-- `A253186(n+1)-n` -/
def P12626203379205534949.Spec : Prop :=
  ∀ n, P12626203379205534949.a n = A211540 n

end A211540

/-! ## A211540.P17436155573890735304

`∑[A011960(n+1)]-n`
-/

namespace A211540.P17436155573890735304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011960 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A211540.P17436155573890735304

namespace A211540

/-- `∑[A011960(n+1)]-n` -/
def P17436155573890735304.Spec : Prop :=
  ∀ n, P17436155573890735304.a n = A211540 n

end A211540

/-! ## A211540.P12187155223017723535

`∑[A103221(n+1)]-n`
-/

namespace A211540.P12187155223017723535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A211540.P12187155223017723535

namespace A211540

/-- `∑[A103221(n+1)]-n` -/
def P12187155223017723535.Spec : Prop :=
  ∀ n, P12187155223017723535.a n = A211540 n

end A211540

/-! ## A211540.P11203922637073606769

`Δ[A000601(n)]-(n+1)`
-/

namespace A211540.P11203922637073606769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000601 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (n + 1 : ℤ)

end

end A211540.P11203922637073606769

namespace A211540

/-- `Δ[A000601(n)]-(n+1)` -/
def P11203922637073606769.Spec : Prop :=
  ∀ n, P11203922637073606769.a n = A211540 n

end A211540

/-! ## A211540.P14796715847816691128

`A001399(n+1)-(n+1)`
-/

namespace A211540.P14796715847816691128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 (n + 1) - (n + 1 : ℤ)

end

end A211540.P14796715847816691128

namespace A211540

/-- `A001399(n+1)-(n+1)` -/
def P14796715847816691128.Spec : Prop :=
  ∀ n, P14796715847816691128.a n = A211540 n

end A211540

/-! ## A211540.P9344065469151746754

`(∑[A063195(n+1)]-n)/2`
-/

namespace A211540.P9344065469151746754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063195 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ) : ℤ) : ℚ) / 2

end

end A211540.P9344065469151746754

namespace A211540

/-- `(∑[A063195(n+1)]-n)/2` -/
def P9344065469151746754.Spec : Prop :=
  ∀ n, P9344065469151746754.a n = (A211540 n : ℚ)

end A211540

/-! ## A211540.P11693842403138208185

`A008748(n)-A001399(n)`
-/

namespace A211540.P11693842403138208185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008748 n - A001399 n

end

end A211540.P11693842403138208185

namespace A211540

/-- `A008748(n)-A001399(n)` -/
def P11693842403138208185.Spec : Prop :=
  ∀ n, P11693842403138208185.a n = A211540 n

end A211540

/-! ## A211540.P11122947928298550149

`A008766(n)-A008770(n)`
-/

namespace A211540.P11122947928298550149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008766 n - A008770 n

end

end A211540.P11122947928298550149

namespace A211540

/-- `A008766(n)-A008770(n)` -/
def P11122947928298550149.Spec : Prop :=
  ∀ n, P11122947928298550149.a n = A211540 n

end A211540

/-! ## A211540.P3001863378656542708

`A014591(n)-A008620(n)`
-/

namespace A211540.P3001863378656542708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014591 n - A008620 n

end

end A211540.P3001863378656542708

namespace A211540

/-- `A014591(n)-A008620(n)` -/
def P3001863378656542708.Spec : Prop :=
  ∀ n, P3001863378656542708.a n = A211540 n

end A211540

/-!
# A211541: Number of ordered triples (w,x,y) with all terms in {1,...,n} and 2w=3x-4y.

The programs for A211541, the canonical program `A211541.P2548229444313915772` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211541 has offset 0).

The definition of A211541 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211541.P2548229444313915772

`ogf((x^2+x^3+2x^4+x^5+x^6+x^7+x^8)/(1-x^2-x^3-x^4+x^5+x^6+x^7-x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211541

/-- `ogf((x^2+x^3+2x^4+x^5+x^6+x^7+x^8)/(1-x^2-x^3-x^4+x^5+x^6+x^7-x^9))` -/
def P2548229444313915772.Spec : Prop :=
  ∀ n, P2548229444313915772.a n = A211541 n

theorem P2548229444313915772.correct : P2548229444313915772.Spec := by
  intro n
  simp only [A211541]

end A211541

/-! ## A211541.P6364008902973407762

`A211521(n)-A069905(n)`
-/

namespace A211541.P6364008902973407762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211521 n - A069905 n

end

end A211541.P6364008902973407762

namespace A211541

/-- `A211521(n)-A069905(n)` -/
def P6364008902973407762.Spec : Prop :=
  ∀ n, P6364008902973407762.a n = A211541 n

end A211541

/-! ## A211541.P9557929688416320662

`A054925(n)-A325690(n)`
-/

namespace A211541.P9557929688416320662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054925 n - A325690 n

end

end A211541.P9557929688416320662

namespace A211541

/-- `A054925(n)-A325690(n)` -/
def P9557929688416320662.Spec : Prop :=
  ∀ n, P9557929688416320662.a n = A211541 n

/-- Found by the tactic `unfold_references`. -/
theorem P9557929688416320662.correct : P9557929688416320662.Spec := by
  intro n
  simp only [A211541, Nat.add_sub_cancel, A211541.P9557929688416320662.a, A211541.P2548229444313915772.a, A054925, A054925.P9513446118866584636.a, A325690, A325690.P8837899180845504934.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A211541

/-! ## A211541.P4577096175278676161

`ceil((A008724(n)+A004526(n)²)/2)`
-/

namespace A211541.P4577096175278676161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A008724 n + A004526 n ^ 2 : ℚ) / 2⌉

end

end A211541.P4577096175278676161

namespace A211541

/-- `ceil((A008724(n)+A004526(n)²)/2)` -/
def P4577096175278676161.Spec : Prop :=
  ∀ n, P4577096175278676161.a n = A211541 n

end A211541

/-! ## A211541.P413975716948573449

`A008619(n)+A211521(n)-A001399(n)`
-/

namespace A211541.P413975716948573449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n + (A211521 n - A001399 n)

end

end A211541.P413975716948573449

namespace A211541

/-- `A008619(n)+A211521(n)-A001399(n)` -/
def P413975716948573449.Spec : Prop :=
  ∀ n, P413975716948573449.a n = A211541 n

end A211541

/-! ## A211541.P15623041908295005745

`A211521(n)+A211543(n)-A211522(n)`
-/

namespace A211541.P15623041908295005745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211521 n + (A211543 n - A211522 n)

end

end A211541.P15623041908295005745

namespace A211541

/-- `A211521(n)+A211543(n)-A211522(n)` -/
def P15623041908295005745.Spec : Prop :=
  ∀ n, P15623041908295005745.a n = A211541 n

end A211541

/-! ## A211541.P14334529378443526241

`A004526(A029578(n+1))+A001840(n)-n`
-/

namespace A211541.P14334529378443526241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A029578 (n + 1)).toNat + (A001840 n - (n : ℤ))

end

end A211541.P14334529378443526241

namespace A211541

/-- `A004526(A029578(n+1))+A001840(n)-n` -/
def P14334529378443526241.Spec : Prop :=
  ∀ n, P14334529378443526241.a n = A211541 n

end A211541

/-! ## A211541.P9891603832244686189

`A211540(n+1)+A325695(n+1)+A140106(n+2)`
-/

namespace A211541.P9891603832244686189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211540 (n + 1) + (A325695 (n + 1) + A140106 (n + 2))

end

end A211541.P9891603832244686189

namespace A211541

/-- `A211540(n+1)+A325695(n+1)+A140106(n+2)` -/
def P9891603832244686189.Spec : Prop :=
  ∀ n, P9891603832244686189.a n = A211541 n

end A211541

/-! ## A211541.P16222742760918827486

`A110654(A008794(n)-A008724(n))+A008724(n)`
-/

namespace A211541.P16222742760918827486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A008794 n - A008724 n).toNat + A008724 n

end

end A211541.P16222742760918827486

namespace A211541

/-- `A110654(A008794(n)-A008724(n))+A008724(n)` -/
def P16222742760918827486.Spec : Prop :=
  ∀ n, P16222742760918827486.a n = A211541 n

end A211541

/-! ## A211541.P10309118132016137085

`A004396(A002620(n))-A004526(A057979(n))`
-/

namespace A211541.P10309118132016137085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A002620 n).toNat - A004526 (A057979 n).toNat

end

end A211541.P10309118132016137085

namespace A211541

/-- `A004396(A002620(n))-A004526(A057979(n))` -/
def P10309118132016137085.Spec : Prop :=
  ∀ n, P10309118132016137085.a n = A211541 n

end A211541

/-! ## A211541.P7483458992246492451

`A211521(n)-A002264(A033638(n))`
-/

namespace A211541.P7483458992246492451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211521 n - A002264 (A033638 n).toNat

end

end A211541.P7483458992246492451

namespace A211541

/-- `A211521(n)-A002264(A033638(n))` -/
def P7483458992246492451.Spec : Prop :=
  ∀ n, P7483458992246492451.a n = A211541 n

end A211541

/-! ## A211541.P5213645755806447573

`A110654(A008794(n)+A008724(n))`
-/

namespace A211541.P5213645755806447573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A008794 n + A008724 n).toNat

end

end A211541.P5213645755806447573

namespace A211541

/-- `A110654(A008794(n)+A008724(n))` -/
def P5213645755806447573.Spec : Prop :=
  ∀ n, P5213645755806447573.a n = A211541 n

end A211541

/-! ## A211541.P12094978122782119770

`A004525(A000212(n))-A004526(A057979(n))`
-/

namespace A211541.P12094978122782119770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A000212 n).toNat - A004526 (A057979 n).toNat

end

end A211541.P12094978122782119770

namespace A211541

/-- `A004525(A000212(n))-A004526(A057979(n))` -/
def P12094978122782119770.Spec : Prop :=
  ∀ n, P12094978122782119770.a n = A211541 n

end A211541

/-! ## A211541.P16431232981583077118

`A008619(A008810(n))-A008619(A057979(n))`
-/

namespace A211541.P16431232981583077118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A008810 n).toNat - A008619 (A057979 n).toNat

end

end A211541.P16431232981583077118

namespace A211541

/-- `A008619(A008810(n))-A008619(A057979(n))` -/
def P16431232981583077118.Spec : Prop :=
  ∀ n, P16431232981583077118.a n = A211541 n

end A211541

/-! ## A211541.P18187234678926565570

`A004525(A000212(n))-A002265(A093178(n))`
-/

namespace A211541.P18187234678926565570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A000212 n).toNat - A002265 (A093178 n).toNat

end

end A211541.P18187234678926565570

namespace A211541

/-- `A004525(A000212(n))-A002265(A093178(n))` -/
def P18187234678926565570.Spec : Prop :=
  ∀ n, P18187234678926565570.a n = A211541 n

end A211541

/-! ## A211541.P17660967357291631848

`A008619(n*A008619(n))-A001399(n)`
-/

namespace A211541.P17660967357291631848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 ((n : ℤ) * A008619 n).toNat - A001399 n

end

end A211541.P17660967357291631848

namespace A211541

/-- `A008619(n*A008619(n))-A001399(n)` -/
def P17660967357291631848.Spec : Prop :=
  ∀ n, P17660967357291631848.a n = A211541 n

end A211541

/-! ## A211541.P7181881694701525818

`A008619(n*A008619(n))-∑[A103221(n)]`
-/

namespace A211541.P7181881694701525818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 ((n : ℤ) * A008619 n).toNat - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211541.P7181881694701525818

namespace A211541

/-- `A008619(n*A008619(n))-∑[A103221(n)]` -/
def P7181881694701525818.Spec : Prop :=
  ∀ n, P7181881694701525818.a n = A211541 n

end A211541

/-!
# A211542: Number of ordered triples (w,x,y) with all terms in {1,...,n} and 2w=4y-3x.

The programs for A211542, the canonical program `A211542.P149085157466572022` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211542 has offset 0).

The definition of A211542 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211542.P149085157466572022

`ogf((x^2+2x^3+2x^4+2x^5+2x^6+x^7+x^8)/(1-x^2-x^3-x^4+x^5+x^6+x^7-x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211542

/-- `ogf((x^2+2x^3+2x^4+2x^5+2x^6+x^7+x^8)/(1-x^2-x^3-x^4+x^5+x^6+x^7-x^9))` -/
def P149085157466572022.Spec : Prop :=
  ∀ n, P149085157466572022.a n = A211542 n

theorem P149085157466572022.correct : P149085157466572022.Spec := by
  intro n
  simp only [A211542]

end A211542

/-! ## A211542.P7607861162328610110

`A004652(n)-A069905(A052938(n))`
-/

namespace A211542.P7607861162328610110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 n - A069905 (A052938 n).toNat

end

end A211542.P7607861162328610110

namespace A211542

/-- `A004652(n)-A069905(A052938(n))` -/
def P7607861162328610110.Spec : Prop :=
  ∀ n, P7607861162328610110.a n = A211542 n

end A211542

/-! ## A211542.P7410625180831951092

`A004652(n)+A266755(n)-A025767(n)`
-/

namespace A211542.P7410625180831951092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 n + (A266755 n - A025767 n)

end

end A211542.P7410625180831951092

namespace A211542

/-- `A004652(n)+A266755(n)-A025767(n)` -/
def P7410625180831951092.Spec : Prop :=
  ∀ n, P7410625180831951092.a n = A211542 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7410625180831951092.correct : P7410625180831951092.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211542, Nat.add_sub_cancel, A211542.P7410625180831951092.a, A211542.P149085157466572022.a, A004652, A004652.P6529953097953943564.a, A025767, A025767.P1204197701344899179.a, A266755, A266755.P8389662948252283063.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 0, 1, 2, 2, 2, 2, 1, 1] [1, 0, -1, -1, -1, 1, 1, 1, 0, -1] [1] [1, 0, -1, -1, -1, 1, 1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, 0, -1, -1, -1, 1, 1, 1, 0, -1] [1] [1, 0, -1, -1, -1, 1, 1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -1, 0, -1, 0, 1, 0, 1, -1] [1, 1] [1, 0, -1, -1, -1, 1, 1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 1, 0, 1, 0, 1] [1, -1, -1, 0, 1, 1, -1] [1, 1, 1, 1] [1, 0, -1, -1, -1, 1, 1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A211542

/-! ## A211542.P3487626716597678631

`A005044(n+1)+A211520(n)+A005044(n)`
-/

namespace A211542.P3487626716597678631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 (n + 1) + (A211520 n + A005044 n)

end

end A211542.P3487626716597678631

namespace A211542

/-- `A005044(n+1)+A211520(n)+A005044(n)` -/
def P3487626716597678631.Spec : Prop :=
  ∀ n, P3487626716597678631.a n = A211542 n

end A211542

/-! ## A211542.P5432595201033457422

`ceil((n/2)²)-A005044(n+2)`
-/

namespace A211542.P5432595201033457422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℚ) / 2) ^ 2⌉ - A005044 (n + 2)

end

end A211542.P5432595201033457422

namespace A211542

/-- `ceil((n/2)²)-A005044(n+2)` -/
def P5432595201033457422.Spec : Prop :=
  ∀ n, P5432595201033457422.a n = A211542 n

end A211542

/-! ## A211542.P17071029138306193405

`A004652(n)-A008743(A168195(n+1))`
-/

namespace A211542.P17071029138306193405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 n - A008743 (A168195 (n + 1)).toNat

end

end A211542.P17071029138306193405

namespace A211542

/-- `A004652(n)-A008743(A168195(n+1))` -/
def P17071029138306193405.Spec : Prop :=
  ∀ n, P17071029138306193405.a n = A211542 n

end A211542

/-! ## A211542.P14429987551312496532

`A008620(A118277(n))-A008642(n)`
-/

namespace A211542.P14429987551312496532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A118277 n).toNat - A008642 n

end

end A211542.P14429987551312496532

namespace A211542

/-- `A008620(A118277(n))-A008642(n)` -/
def P14429987551312496532.Spec : Prop :=
  ∀ n, P14429987551312496532.a n = A211542 n

end A211542

/-!
# A211543: Number of ordered triples (w,x,y) with all terms in {1,...,n} and 2w=3x+5y.

The programs for A211543, the canonical program `A211543.P716840881508612577` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211543 has offset 0).

The definition of A211543 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211543.P716840881508612577

`ogf((x^4+x^8)/(1-x-x^3+x^4-x^5+x^6+x^8-x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211543

/-- `ogf((x^4+x^8)/(1-x-x^3+x^4-x^5+x^6+x^8-x^9))` -/
def P716840881508612577.Spec : Prop :=
  ∀ n, P716840881508612577.a n = A211543 n

theorem P716840881508612577.correct : P716840881508612577.Spec := by
  intro n
  simp only [A211543]

end A211543

/-! ## A211543.P2195101067348613468

`ceil((n²/3-(n+1))/5)`
-/

namespace A211543.P2195101067348613468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n ^ 2 : ℚ) / 3 - (n + 1 : ℚ)) / 5⌉

end

end A211543.P2195101067348613468

namespace A211543

/-- `ceil((n²/3-(n+1))/5)` -/
def P2195101067348613468.Spec : Prop :=
  ∀ n, P2195101067348613468.a n = A211543 n

end A211543

/-! ## A211543.P15826589698462554685

`A211522(n)-A069905(n)`
-/

namespace A211543.P15826589698462554685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211522 n - A069905 n

end

end A211543.P15826589698462554685

namespace A211543

/-- `A211522(n)-A069905(n)` -/
def P15826589698462554685.Spec : Prop :=
  ∀ n, P15826589698462554685.a n = A211543 n

end A211543

/-! ## A211543.P8944795960768335349

`A001840(n)+1-A008732(n)`
-/

namespace A211543.P8944795960768335349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001840 n + (1 - A008732 n)

end

end A211543.P8944795960768335349

namespace A211543

/-- `A001840(n)+1-A008732(n)` -/
def P8944795960768335349.Spec : Prop :=
  ∀ n, P8944795960768335349.a n = A211543 n

end A211543

/-! ## A211543.P11117692681454070510

`A143978(n+1)-A183865(n+1)`
-/

namespace A211543.P11117692681454070510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143978 (n + 1) - A183865 (n + 1)

end

end A211543.P11117692681454070510

namespace A211543

/-- `A143978(n+1)-A183865(n+1)` -/
def P11117692681454070510.Spec : Prop :=
  ∀ n, P11117692681454070510.a n = A211543 n

end A211543

/-! ## A211543.P17397260169532989673

`∑[A090223(n+1)-A004396(n+1)]+1`
-/

namespace A211543.P17397260169532989673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090223 (n + 1) - A004396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A211543.P17397260169532989673

namespace A211543

/-- `∑[A090223(n+1)-A004396(n+1)]+1` -/
def P17397260169532989673.Spec : Prop :=
  ∀ n, P17397260169532989673.a n = A211543 n

end A211543

/-! ## A211543.P3052286444355789500

`A130518(n)-(A130520(n)+A002264(n))`
-/

namespace A211543.P3052286444355789500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 n - (A130520 n + A002264 n)

end

end A211543.P3052286444355789500

namespace A211543

/-- `A130518(n)-(A130520(n)+A002264(n))` -/
def P3052286444355789500.Spec : Prop :=
  ∀ n, P3052286444355789500.a n = A211543 n

end A211543

/-! ## A211543.P4622674341504443081

`∑[A002264(n)-A002266(n)]-A002264(n)`
-/

namespace A211543.P4622674341504443081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 n - A002266 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A002264 n

end

end A211543.P4622674341504443081

namespace A211543

/-- `∑[A002264(n)-A002266(n)]-A002264(n)` -/
def P4622674341504443081.Spec : Prop :=
  ∀ n, P4622674341504443081.a n = A211543 n

end A211543

/-! ## A211543.P16121087450888519202

`∑[A165640(n+2)]-n`
-/

namespace A211543.P16121087450888519202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165640 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A211543.P16121087450888519202

namespace A211543

/-- `∑[A165640(n+2)]-n` -/
def P16121087450888519202.Spec : Prop :=
  ∀ n, P16121087450888519202.a n = A211543 n

end A211543

/-! ## A211543.P5592698208532798401

`A058937(n+2)-A130520(n)`
-/

namespace A211543.P5592698208532798401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058937 (n + 2) - A130520 n

end

end A211543.P5592698208532798401

namespace A211543

/-- `A058937(n+2)-A130520(n)` -/
def P5592698208532798401.Spec : Prop :=
  ∀ n, P5592698208532798401.a n = A211543 n

end A211543

/-! ## A211543.P7916205774279271912

`(A254011(n+1)+A211524(2*n))/2`
-/

namespace A211543.P7916205774279271912
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A254011 (n + 1) + A211524 (2 * n) : ℚ) / 2

end

end A211543.P7916205774279271912

namespace A211543

/-- `(A254011(n+1)+A211524(2*n))/2` -/
def P7916205774279271912.Spec : Prop :=
  ∀ n, P7916205774279271912.a n = (A211543 n : ℚ)

end A211543

/-! ## A211543.P1846092320143716413

`A008748(n+1)-A008728(2*n+1)/2`
-/

namespace A211543.P1846092320143716413
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008748 (n + 1) : ℚ) - (A008728 (2 * n + 1) : ℚ) / 2

end

end A211543.P1846092320143716413

namespace A211543

/-- `A008748(n+1)-A008728(2*n+1)/2` -/
def P1846092320143716413.Spec : Prop :=
  ∀ n, P1846092320143716413.a n = (A211543 n : ℚ)

end A211543

/-! ## A211543.P13868022314947195337

`A025770(2*n+5)-(n+2)`
-/

namespace A211543.P13868022314947195337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025770 (2 * n + 5) - (n + 2 : ℤ)

end

end A211543.P13868022314947195337

namespace A211543

/-- `A025770(2*n+5)-(n+2)` -/
def P13868022314947195337.Spec : Prop :=
  ∀ n, P13868022314947195337.a n = A211543 n

end A211543

/-! ## A211543.P16972099524992156883

`A025795(2*n+7)-(n+2)`
-/

namespace A211543.P16972099524992156883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025795 (2 * n + 7) - (n + 2 : ℤ)

end

end A211543.P16972099524992156883

namespace A211543

/-- `A025795(2*n+7)-(n+2)` -/
def P16972099524992156883.Spec : Prop :=
  ∀ n, P16972099524992156883.a n = A211543 n

end A211543

/-! ## A211543.P7076521665739900787

`∑[A008651(A008574(n)-1)]-1`
-/

namespace A211543.P7076521665739900787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (A008574 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A211543.P7076521665739900787

namespace A211543

/-- `∑[A008651(A008574(n)-1)]-1` -/
def P7076521665739900787.Spec : Prop :=
  ∀ n, P7076521665739900787.a n = A211543 n

end A211543

/-! ## A211543.P16560677931738456352

`∑[A008651(2*A004273(n)+1)]`
-/

namespace A211543.P16560677931738456352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (2 * A004273 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211543.P16560677931738456352

namespace A211543

/-- `∑[A008651(2*A004273(n)+1)]` -/
def P16560677931738456352.Spec : Prop :=
  ∀ n, P16560677931738456352.a n = A211543 n

end A211543

/-! ## A211543.P13921292841715051691

`∑[A008651(A004280(2*n+1))]`
-/

namespace A211543.P13921292841715051691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (A004280 (2 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211543.P13921292841715051691

namespace A211543

/-- `∑[A008651(A004280(2*n+1))]` -/
def P13921292841715051691.Spec : Prop :=
  ∀ n, P13921292841715051691.a n = A211543 n

end A211543

/-! ## A211543.P12430693110687101664

`∑[A008651(A004273(2*n))]-1`
-/

namespace A211543.P12430693110687101664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (A004273 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A211543.P12430693110687101664

namespace A211543

/-- `∑[A008651(A004273(2*n))]-1` -/
def P12430693110687101664.Spec : Prop :=
  ∀ n, P12430693110687101664.a n = A211543 n

end A211543

/-! ## A211543.P15344344448394684783

`∑[A008651(or(1, A004273(2*n)))]`
-/

namespace A211543.P15344344448394684783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (Int.lor 1 (A004273 (2 * n))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211543.P15344344448394684783

namespace A211543

/-- `∑[A008651(or(1, A004273(2*n)))]` -/
def P15344344448394684783.Spec : Prop :=
  ∀ n, P15344344448394684783.a n = A211543 n

end A211543

/-! ## A211543.P18027570328365264461

`∑[A008651(A004273(A004273(n)+1))]`
-/

namespace A211543.P18027570328365264461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (A004273 (A004273 n + 1).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211543.P18027570328365264461

namespace A211543

/-- `∑[A008651(A004273(A004273(n)+1))]` -/
def P18027570328365264461.Spec : Prop :=
  ∀ n, P18027570328365264461.a n = A211543 n

end A211543

/-!
# A211544: Number of ordered triples (w,x,y) with all terms in {1,...,n} and 2w=3x-5y.

The programs for A211544, the canonical program `A211544.P17398475072384345461` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211544 has offset 0).

The definition of A211544 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211544.P17398475072384345461

`ogf((x^3+x^4+x^5+x^8)/(1-x-x^3+x^4-x^5+x^6+x^8-x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211544

/-- `ogf((x^3+x^4+x^5+x^8)/(1-x-x^3+x^4-x^5+x^6+x^8-x^9))` -/
def P17398475072384345461.Spec : Prop :=
  ∀ n, P17398475072384345461.a n = A211544 n

theorem P17398475072384345461.correct : P17398475072384345461.Spec := by
  intro n
  simp only [A211544]

end A211544

/-! ## A211544.P9151625775490492516

`∑[(∑[(n*∑[n²])%5]+n)%comp[4*n]]`
-/

namespace A211544.P9151625775490492516
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f3 j) % 5

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j + n) % SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211544.P9151625775490492516

namespace A211544

/-- `∑[(∑[(n*∑[n²])%5]+n)%comp[4*n]]` -/
def P9151625775490492516.Spec : Prop :=
  ∀ n, (P9151625775490492516.a n : ℤ) = A211544 n

end A211544

/-! ## A211544.P17142035383738019160

`∑[A047560(n+1)%A042968(n+1)]`
-/

namespace A211544.P17142035383738019160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A047560 (n + 1)) (A042968 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211544.P17142035383738019160

namespace A211544

/-- `∑[A047560(n+1)%A042968(n+1)]` -/
def P17142035383738019160.Spec : Prop :=
  ∀ n, P17142035383738019160.a n = A211544 n

end A211544

/-! ## A211544.P8460226339715020165

`Δ[A011892(n)]-A130518(n)`
-/

namespace A211544.P8460226339715020165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011892 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A130518 n

end

end A211544.P8460226339715020165

namespace A211544

/-- `Δ[A011892(n)]-A130518(n)` -/
def P8460226339715020165.Spec : Prop :=
  ∀ n, P8460226339715020165.a n = A211544 n

end A211544

/-! ## A211544.P2131844589706575437

`Δ[A011892(n)]-∑[A002264(n)]`
-/

namespace A211544.P2131844589706575437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011892 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A211544.P2131844589706575437

namespace A211544

/-- `Δ[A011892(n)]-∑[A002264(n)]` -/
def P2131844589706575437.Spec : Prop :=
  ∀ n, P2131844589706575437.a n = A211544 n

end A211544

/-! ## A211544.P7006283663732656391

`A211524(2*n+3)-Δ[A211524(n)]`
-/

namespace A211544.P7006283663732656391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211524 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211524 (2 * n + 3) - (f1 (n + 1) - f1 n)

end

end A211544.P7006283663732656391

namespace A211544

/-- `A211524(2*n+3)-Δ[A211524(n)]` -/
def P7006283663732656391.Spec : Prop :=
  ∀ n, P7006283663732656391.a n = A211544 n

end A211544

/-! ## A211544.P15358066837467345010

`A008613(A267881(2*n))+A002266(n+2)`
-/

namespace A211544.P15358066837467345010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008613 (A267881 (2 * n)).toNat + A002266 (n + 2)

end

end A211544.P15358066837467345010

namespace A211544

/-- `A008613(A267881(2*n))+A002266(n+2)` -/
def P15358066837467345010.Spec : Prop :=
  ∀ n, P15358066837467345010.a n = A211544 n

end A211544

/-! ## A211544.P5718310500110205300

`A004396(A011858(n)+A011658(n))`
-/

namespace A211544.P5718310500110205300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A011858 n + A011658 n).toNat

end

end A211544.P5718310500110205300

namespace A211544

/-- `A004396(A011858(n)+A011658(n))` -/
def P5718310500110205300.Spec : Prop :=
  ∀ n, P5718310500110205300.a n = A211544 n

end A211544

/-! ## A211544.P11453477759526359959

`A288156(A000212(n+1))-A288156(n)`
-/

namespace A211544.P11453477759526359959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288156 (A000212 (n + 1)).toNat - A288156 n

end

end A211544.P11453477759526359959

namespace A211544

/-- `A288156(A000212(n+1))-A288156(n)` -/
def P11453477759526359959.Spec : Prop :=
  ∀ n, P11453477759526359959.a n = A211544 n

end A211544

/-!
# A211545: Number of ordered triples (w,x,y) with all terms in {-n,...-1,1,...,n} and w+x+y>0.

The programs for A211545, the canonical program `A211545.P2594090177456453528` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211545 has offset 0).

The definition of A211545 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211545.P3747733734434096707

`ogf((4x+13x^2+7x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A211545.P3747733734434096707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 13, 7] [1, -4, 6, -4, 1] n

end

end A211545.P3747733734434096707

namespace A211545

/-- `ogf((4x+13x^2+7x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P3747733734434096707.Spec : Prop :=
  ∀ n, P3747733734434096707.a n = A211545 n

/-- Found by the tactic `generating_function`. -/
theorem P3747733734434096707.correct : P3747733734434096707.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211545, Nat.add_sub_cancel, A211545.P3747733734434096707.a, A211545.P2594090177456453528.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A211545

/-! ## A211545.P516673038898435723

`n*(3-3*n+8*n²)/2`
-/

namespace A211545.P516673038898435723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * (3 - (3 * n : ℤ) + (8 * n ^ 2 : ℤ)) : ℚ) / 2

end

end A211545.P516673038898435723

namespace A211545

/-- `n*(3-3*n+8*n²)/2` -/
def P516673038898435723.Spec : Prop :=
  ∀ n, P516673038898435723.a n = (A211545 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P516673038898435723.correct : P516673038898435723.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A211545, Nat.add_sub_cancel, A211545.P516673038898435723.a, A211545.P2594090177456453528.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A211545, Nat.add_sub_cancel, A211545.P516673038898435723.a, A211545.P2594090177456453528.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A211545

/-! ## A211545.P2594090177456453528

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=4, a(2)=29, a(3)=99`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211545

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P2594090177456453528.Spec : Prop :=
  ∀ n, P2594090177456453528.a n = A211545 n

theorem P2594090177456453528.correct : P2594090177456453528.Spec := by
  intro n
  simp only [A211545]

end A211545

/-! ## A211545.P6878780731673704516

`n²*(4*n+3)-C(3*n, 2)`
-/

namespace A211545.P6878780731673704516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 * (4 * n + 3) : ℤ) - (Nat.choose (3 * n) 2 : ℤ)

end

end A211545.P6878780731673704516

namespace A211545

/-- `n²*(4*n+3)-C(3*n, 2)` -/
def P6878780731673704516.Spec : Prop :=
  ∀ n, P6878780731673704516.a n = A211545 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P6878780731673704516.correct : P6878780731673704516.Spec := by
  sequence_tactic Tactics.offset_window_closers [A211545] [A211545.P6878780731673704516.a, A211545.P2594090177456453528.a] []

end A211545

/-! ## A211545.P346942265639035182

`abs(∑[∑[3*n]+2]-1-A081583(n))`
-/

namespace A211545.P346942265639035182
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1 - A081583 n|

end

end A211545.P346942265639035182

namespace A211545

/-- `abs(∑[∑[3*n]+2]-1-A081583(n))` -/
def P346942265639035182.Spec : Prop :=
  ∀ n, P346942265639035182.a n = A211545 n

end A211545

/-! ## A211545.P2891248100378248436

`A027444(n)+A005945(n)`
-/

namespace A211545.P2891248100378248436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027444 n + A005945 n

end

end A211545.P2891248100378248436

namespace A211545

/-- `A027444(n)+A005945(n)` -/
def P2891248100378248436.Spec : Prop :=
  ∀ n, P2891248100378248436.a n = A211545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2891248100378248436.correct : P2891248100378248436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211545] [A211545.P2891248100378248436.a, A211545.P2594090177456453528.a] [A005945, A005945.P457557800414493776.a, A027444, A027444.P13486811862535796769.a]

end A211545

/-! ## A211545.P1284748331668443717

`A051895(n)+A015240(n)`
-/

namespace A211545.P1284748331668443717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051895 n + A015240 n

end

end A211545.P1284748331668443717

namespace A211545

/-- `A051895(n)+A015240(n)` -/
def P1284748331668443717.Spec : Prop :=
  ∀ n, P1284748331668443717.a n = A211545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1284748331668443717.correct : P1284748331668443717.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211545] [A211545.P1284748331668443717.a, A211545.P2594090177456453528.a] [A015240, A015240.P5000654862916003814.a, A051895, A051895.P13989922458305069876.a]

end A211545

/-! ## A211545.P5122380467360109839

`A056578(n)-A006137(n)`
-/

namespace A211545.P5122380467360109839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056578 n - A006137 n

end

end A211545.P5122380467360109839

namespace A211545

/-- `A056578(n)-A006137(n)` -/
def P5122380467360109839.Spec : Prop :=
  ∀ n, P5122380467360109839.a n = A211545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5122380467360109839.correct : P5122380467360109839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211545] [A211545.P5122380467360109839.a, A211545.P2594090177456453528.a] [A006137, A006137.P269046196185100711.a, A056578, A056578.P9350945664084925479.a]

end A211545

/-! ## A211545.P8695580454156271482

`A061804(n)-A005449(n)`
-/

namespace A211545.P8695580454156271482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061804 n - A005449 n

end

end A211545.P8695580454156271482

namespace A211545

/-- `A061804(n)-A005449(n)` -/
def P8695580454156271482.Spec : Prop :=
  ∀ n, P8695580454156271482.a n = A211545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8695580454156271482.correct : P8695580454156271482.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211545] [A211545.P8695580454156271482.a, A211545.P2594090177456453528.a] [A005449, A005449.P12864083839943164145.a, A061804, A061804.P16305426185761710400.a]

end A211545

/-! ## A211545.P3138390836193809547

`A084367(n)-A022268(n)`
-/

namespace A211545.P3138390836193809547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084367 n - A022268 n

end

end A211545.P3138390836193809547

namespace A211545

/-- `A084367(n)-A022268(n)` -/
def P3138390836193809547.Spec : Prop :=
  ∀ n, P3138390836193809547.a n = A211545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3138390836193809547.correct : P3138390836193809547.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211545] [A211545.P3138390836193809547.a, A211545.P2594090177456453528.a] [A022268, A022268.P10958892736804617201.a, A084367, A084367.P17760541641912809913.a]

end A211545

/-! ## A211545.P3926388243282031598

`A110451(n)-A022264(n)`
-/

namespace A211545.P3926388243282031598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110451 n - A022264 n

end

end A211545.P3926388243282031598

namespace A211545

/-- `A110451(n)-A022264(n)` -/
def P3926388243282031598.Spec : Prop :=
  ∀ n, P3926388243282031598.a n = A211545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3926388243282031598.correct : P3926388243282031598.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211545] [A211545.P3926388243282031598.a, A211545.P2594090177456453528.a] [A022264, A022264.P2699644023608496467.a, A110451, A110451.P14386301386351783775.a]

end A211545

/-! ## A211545.P18437491066290417959

`A016743(n)-A211612(n)`
-/

namespace A211545.P18437491066290417959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016743 n - A211612 n

end

end A211545.P18437491066290417959

namespace A211545

/-- `A016743(n)-A211612(n)` -/
def P18437491066290417959.Spec : Prop :=
  ∀ n, P18437491066290417959.a n = A211545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18437491066290417959.correct : P18437491066290417959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211545] [A211545.P18437491066290417959.a, A211545.P2594090177456453528.a] [A016743, A016743.P7621108068918767533.a, A211612, A211612.P11399790217341165351.a]

end A211545

/-! ## A211545.P14384616923761736170

`A300758(n)-A022273(n)`
-/

namespace A211545.P14384616923761736170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300758 n - A022273 n

end

end A211545.P14384616923761736170

namespace A211545

/-- `A300758(n)-A022273(n)` -/
def P14384616923761736170.Spec : Prop :=
  ∀ n, P14384616923761736170.a n = A211545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14384616923761736170.correct : P14384616923761736170.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211545] [A211545.P14384616923761736170.a, A211545.P2594090177456453528.a] [A022273, A022273.P2071249530846667850.a, A300758, A300758.P12177003143173864216.a]

end A211545

/-! ## A211545.P10330391545139176795

`A302302(n)-A033581(n)`
-/

namespace A211545.P10330391545139176795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302302 n - A033581 n

end

end A211545.P10330391545139176795

namespace A211545

/-- `A302302(n)-A033581(n)` -/
def P10330391545139176795.Spec : Prop :=
  ∀ n, P10330391545139176795.a n = A211545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10330391545139176795.correct : P10330391545139176795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211545] [A211545.P10330391545139176795.a, A211545.P2594090177456453528.a] [A033581, A033581.P13583599227635646969.a, A302302, A302302.P6616039552332113462.a]

end A211545

/-! ## A211545.P911036552047082132

`A395241(n)-A062741(n)`
-/

namespace A211545.P911036552047082132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395241 n - A062741 n

end

end A211545.P911036552047082132

namespace A211545

/-- `A395241(n)-A062741(n)` -/
def P911036552047082132.Spec : Prop :=
  ∀ n, P911036552047082132.a n = A211545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P911036552047082132.correct : P911036552047082132.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211545] [A211545.P911036552047082132.a, A211545.P2594090177456453528.a] [A062741, A062741.P8795457046949095258.a, A395241, A395241.P8661816280605708552.a]

end A211545

/-! ## A211545.P17262849016822362231

`A103532(n)-A381109(n)`
-/

namespace A211545.P17262849016822362231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103532 n - A381109 n

end

end A211545.P17262849016822362231

namespace A211545

/-- `A103532(n)-A381109(n)` -/
def P17262849016822362231.Spec : Prop :=
  ∀ n, P17262849016822362231.a n = A211545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17262849016822362231.correct : P17262849016822362231.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211545] [A211545.P17262849016822362231.a, A211545.P2594090177456453528.a] [A103532, A103532.P17143324640364294921.a, A381109, A381109.P12301097533651236327.a]

end A211545

/-! ## A211545.P14952830204744605299

`A268644(n)+A095794(n+1)`
-/

namespace A211545.P14952830204744605299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268644 n + A095794 (n + 1)

end

end A211545.P14952830204744605299

namespace A211545

/-- `A268644(n)+A095794(n+1)` -/
def P14952830204744605299.Spec : Prop :=
  ∀ n, P14952830204744605299.a n = A211545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14952830204744605299.correct : P14952830204744605299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211545] [A211545.P14952830204744605299.a, A211545.P2594090177456453528.a] [A095794, A095794.P4139454410001183502.a, A268644, A268644.P12002499388164464672.a, A005449, A005449.P12864083839943164145.a]

end A211545

/-! ## A211545.P1222528823614020991

`A393231(n+1)+A329530(n)`
-/

namespace A211545.P1222528823614020991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393231 (n + 1) + A329530 n

end

end A211545.P1222528823614020991

namespace A211545

/-- `A393231(n+1)+A329530(n)` -/
def P1222528823614020991.Spec : Prop :=
  ∀ n, P1222528823614020991.a n = A211545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1222528823614020991.correct : P1222528823614020991.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211545] [A211545.P1222528823614020991.a, A211545.P2594090177456453528.a] [A329530, A329530.P1955603069220622707.a, A393231, A393231.P17955154013371398717.a]

end A211545

/-! ## A211545.P14784691082443653857

`A081583(n)-A132127(n+1)`
-/

namespace A211545.P14784691082443653857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081583 n - A132127 (n + 1)

end

end A211545.P14784691082443653857

namespace A211545

/-- `A081583(n)-A132127(n+1)` -/
def P14784691082443653857.Spec : Prop :=
  ∀ n, P14784691082443653857.a n = A211545 n

end A211545

/-! ## A211545.P12885076969714226525

`A105374(n)-A115067(n+1)`
-/

namespace A211545.P12885076969714226525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105374 n - A115067 (n + 1)

end

end A211545.P12885076969714226525

namespace A211545

/-- `A105374(n)-A115067(n+1)` -/
def P12885076969714226525.Spec : Prop :=
  ∀ n, P12885076969714226525.a n = A211545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12885076969714226525.correct : P12885076969714226525.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211545] [A211545.P12885076969714226525.a, A211545.P2594090177456453528.a] [A105374, A105374.P15227727533401661173.a, A115067, A115067.P3639683867303312803.a]

end A211545

/-!
# A211546: Number of ordered triples (w,x,y) with all terms in {1,...,n} and w = 3x-3y.

The programs for A211546, the canonical program `A211546.P12685251211447747206` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211546 has offset 0).

The definition of A211546 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211546.P11108557000683217999

`floor(n/3)*(2*n-1-floor(n/3))/2`
-/

namespace A211546.P11108557000683217999
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(n : ℚ) / 3⌋ * ((2 * n : ℤ) - 1 - ⌊(n : ℚ) / 3⌋) : ℚ) / 2

end

end A211546.P11108557000683217999

namespace A211546

/-- `floor(n/3)*(2*n-1-floor(n/3))/2` -/
def P11108557000683217999.Spec : Prop :=
  ∀ n, P11108557000683217999.a n = (A211546 n : ℚ)

end A211546

/-! ## A211546.P8442392007678573410

`ogf((2x^3+x^4+x^5+x^6)/(1-x-2x^3+2x^4+x^6-x^7))`
-/

namespace A211546.P8442392007678573410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 2, 1, 1, 1] [1, -1, 0, -2, 2, 0, 1, -1] n

end

end A211546.P8442392007678573410

namespace A211546

/-- `ogf((2x^3+x^4+x^5+x^6)/(1-x-2x^3+2x^4+x^6-x^7))` -/
def P8442392007678573410.Spec : Prop :=
  ∀ n, P8442392007678573410.a n = A211546 n

/-- Found by the tactic `generating_function`. -/
theorem P8442392007678573410.correct : P8442392007678573410.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211546, Nat.add_sub_cancel, A211546.P8442392007678573410.a, A211546.P12685251211447747206.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A211546

/-! ## A211546.P12685251211447747206

`a(n-1)+2*a(n-3)-2*a(n-4)-a(n-6)+a(n-7)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=2, a(4)=3, a(5)=4, a(6)=9`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211546

/-- `a(n-1)+2*a(n-3)-2*a(n-4)-a(n-6)+a(n-7)` -/
def P12685251211447747206.Spec : Prop :=
  ∀ n, P12685251211447747206.a n = A211546 n

theorem P12685251211447747206.correct : P12685251211447747206.Spec := by
  intro n
  simp only [A211546]

end A211546

/-! ## A211546.P16876059291458733074

`floor(C(n, 2)/3)+floor(n/3)²`
-/

namespace A211546.P16876059291458733074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose n 2 : ℚ) / 3⌋ + ⌊(n : ℚ) / 3⌋ ^ 2

end

end A211546.P16876059291458733074

namespace A211546

/-- `floor(C(n, 2)/3)+floor(n/3)²` -/
def P16876059291458733074.Spec : Prop :=
  ∀ n, P16876059291458733074.a n = A211546 n

end A211546

/-! ## A211546.P12662421882205200487

`∑[a(n-3)+gcd(3, n)]` with `a(0)=0, a(1)=0, a(2)=0, a(3)=2`
-/

namespace A211546.P12662421882205200487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 2] fun n f1 =>
  f1 (n - 3) + Nat.gcd 3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211546.P12662421882205200487

namespace A211546

/-- `∑[a(n-3)+gcd(3, n)]` -/
def P12662421882205200487.Spec : Prop :=
  ∀ n, (P12662421882205200487.a n : ℤ) = A211546 n

end A211546

/-! ## A211546.P1508554832792417454

`ceil(2*n²/3)-∑[A051176(n)]`
-/

namespace A211546.P1508554832792417454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051176 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 * n ^ 2 : ℚ) / 3⌉ - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211546.P1508554832792417454

namespace A211546

/-- `ceil(2*n²/3)-∑[A051176(n)]` -/
def P1508554832792417454.Spec : Prop :=
  ∀ n, P1508554832792417454.a n = A211546 n

end A211546

/-! ## A211546.P4903654581472689942

`A211547(n)+A130518(n)`
-/

namespace A211546.P4903654581472689942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211547 n + A130518 n

end

end A211546.P4903654581472689942

namespace A211546

/-- `A211547(n)+A130518(n)` -/
def P4903654581472689942.Spec : Prop :=
  ∀ n, P4903654581472689942.a n = A211546 n

end A211546

/-! ## A211546.P8118588885034551488

`A393095(n)+A393093(n)`
-/

namespace A211546.P8118588885034551488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393095 n + A393093 n

end

end A211546.P8118588885034551488

namespace A211546

/-- `A393095(n)+A393093(n)` -/
def P8118588885034551488.Spec : Prop :=
  ∀ n, P8118588885034551488.a n = A211546 n

end A211546

/-! ## A211546.P6161206977624406596

`A130518(n)+A002264(n)²`
-/

namespace A211546.P6161206977624406596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 n + A002264 n ^ 2

end

end A211546.P6161206977624406596

namespace A211546

/-- `A130518(n)+A002264(n)²` -/
def P6161206977624406596.Spec : Prop :=
  ∀ n, P6161206977624406596.a n = A211546 n

end A211546

/-! ## A211546.P2698429037185253882

`A212985(n)-A042968(n+1)`
-/

namespace A211546.P2698429037185253882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212985 n - A042968 (n + 1)

end

end A211546.P2698429037185253882

namespace A211546

/-- `A212985(n)-A042968(n+1)` -/
def P2698429037185253882.Spec : Prop :=
  ∀ n, P2698429037185253882.a n = A211546 n

end A211546

/-! ## A211546.P7033428294077062662

`A069905(n)+A393095(n)+A211534(n)`
-/

namespace A211546.P7033428294077062662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069905 n + (A393095 n + A211534 n)

end

end A211546.P7033428294077062662

namespace A211546

/-- `A069905(n)+A393095(n)+A211534(n)` -/
def P7033428294077062662.Spec : Prop :=
  ∀ n, P7033428294077062662.a n = A211546 n

end A211546

/-! ## A211546.P16478159186591652527

`A130520(A047223(n+1))`
-/

namespace A211546.P16478159186591652527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130520 (A047223 (n + 1)).toNat

end

end A211546.P16478159186591652527

namespace A211546

/-- `A130520(A047223(n+1))` -/
def P16478159186591652527.Spec : Prop :=
  ∀ n, P16478159186591652527.a n = A211546 n

end A211546

/-! ## A211546.P1965798430728778054

`A008133(2*n)-A114209(2*n+1)`
-/

namespace A211546.P1965798430728778054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008133 (2 * n) - A114209 (2 * n + 1)

end

end A211546.P1965798430728778054

namespace A211546

/-- `A008133(2*n)-A114209(2*n+1)` -/
def P1965798430728778054.Spec : Prop :=
  ∀ n, P1965798430728778054.a n = A211546 n

end A211546

/-! ## A211546.P6725006134556913127

`A008803(A063241(n+1))`
-/

namespace A211546.P6725006134556913127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008803 (A063241 (n + 1)).toNat

end

end A211546.P6725006134556913127

namespace A211546

/-- `A008803(A063241(n+1))` -/
def P6725006134556913127.Spec : Prop :=
  ∀ n, P6725006134556913127.a n = A211546 n

end A211546

/-!
# A211547: The squares n^2, n >= 0, each one written three times.

The programs for A211547, the canonical program `A211547.P8304566921588765029` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211547 has offset 0).

The definition of A211547 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A211547.P12184946877298395928

`ogf((x^3+x^6)/(1-x-2x^3+2x^4+x^6-x^7))`
-/

namespace A211547.P12184946877298395928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 1, 0, 0, 1] [1, -1, 0, -2, 2, 0, 1, -1] n

end

end A211547.P12184946877298395928

namespace A211547

/-- `ogf((x^3+x^6)/(1-x-2x^3+2x^4+x^6-x^7))` -/
def P12184946877298395928.Spec : Prop :=
  ∀ n, P12184946877298395928.a n = A211547 n

/-- Found by the tactic `generating_function`. -/
theorem P12184946877298395928.correct : P12184946877298395928.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211547, Nat.add_sub_cancel, A211547.P12184946877298395928.a, A211547.P8304566921588765029.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A211547

/-! ## A211547.P8304566921588765029

`a(n-1)+2*a(n-3)-2*a(n-4)-a(n-6)+a(n-7)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=1, a(5)=1, a(6)=4`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211547

/-- `a(n-1)+2*a(n-3)-2*a(n-4)-a(n-6)+a(n-7)` -/
def P8304566921588765029.Spec : Prop :=
  ∀ n, P8304566921588765029.a n = A211547 n

theorem P8304566921588765029.correct : P8304566921588765029.Spec := by
  intro n
  simp only [A211547]

end A211547

/-! ## A211547.P982964743135699118

`floor(n/3)²`
-/

namespace A211547.P982964743135699118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋ ^ 2

end

end A211547.P982964743135699118

namespace A211547

/-- `floor(n/3)²` -/
def P982964743135699118.Spec : Prop :=
  ∀ n, P982964743135699118.a n = A211547 n

end A211547

/-! ## A211547.P2211301220446230056

`(comp[or(3, n)]-n)^2`
-/

namespace A211547.P2211301220446230056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)) ^ 2

end

end A211547.P2211301220446230056

namespace A211547

/-- `(comp[or(3, n)]-n)^2` -/
def P2211301220446230056.Spec : Prop :=
  ∀ n, P2211301220446230056.a n = A211547 n

end A211547

/-! ## A211547.P10128553741088615166

`((n-n%3)/3)^2`
-/

namespace A211547.P10128553741088615166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - ((n % 3 : ℕ) : ℤ) : ℚ) / 3) ^ 2

end

end A211547.P10128553741088615166

namespace A211547

/-- `((n-n%3)/3)^2` -/
def P10128553741088615166.Spec : Prop :=
  ∀ n, P10128553741088615166.a n = (A211547 n : ℚ)

end A211547

/-! ## A211547.P12082012499392827870

`and((comp[or(3, n)]-n)², -3)`
-/

namespace A211547.P12082012499392827870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)) ^ 2) (-3)

end

end A211547.P12082012499392827870

namespace A211547

/-- `and((comp[or(3, n)]-n)², -3)` -/
def P12082012499392827870.Spec : Prop :=
  ∀ n, P12082012499392827870.a n = A211547 n

end A211547

/-! ## A211547.P13271638537969891278

`floor(xor(1, 2*n)/6)^2`
-/

namespace A211547.P13271638537969891278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 1 (2 * n) : ℚ) / 6⌋ ^ 2

end

end A211547.P13271638537969891278

namespace A211547

/-- `floor(xor(1, 2*n)/6)^2` -/
def P13271638537969891278.Spec : Prop :=
  ∀ n, P13271638537969891278.a n = A211547 n

end A211547

/-! ## A211547.P4821833834374545093

`(floor(n/3)%(n+2))^2`
-/

namespace A211547.P4821833834374545093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊(n : ℚ) / 3⌋ (n + 2 : ℤ) ^ 2

end

end A211547.P4821833834374545093

namespace A211547

/-- `(floor(n/3)%(n+2))^2` -/
def P4821833834374545093.Spec : Prop :=
  ∀ n, P4821833834374545093.a n = A211547 n

end A211547

/-! ## A211547.P1277446012495638994

`floor(n/3)^gcd(2, 2*n)`
-/

namespace A211547.P1277446012495638994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋ ^ Nat.gcd 2 (2 * n)

end

end A211547.P1277446012495638994

namespace A211547

/-- `floor(n/3)^gcd(2, 2*n)` -/
def P1277446012495638994.Spec : Prop :=
  ∀ n, P1277446012495638994.a n = A211547 n

end A211547

/-! ## A211547.P3798579346944244587

`and(-3, round((n-1)/3)²)`
-/

namespace A211547.P3798579346944244587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-3) (SequenceMachineLib.roundAway (((n : ℤ) - 1 : ℚ) / 3) ^ 2)

end

end A211547.P3798579346944244587

namespace A211547

/-- `and(-3, round((n-1)/3)²)` -/
def P3798579346944244587.Spec : Prop :=
  ∀ n, P3798579346944244587.a n = A211547 n

end A211547

/-! ## A211547.P13718636805339018236

`∑[char[a(n-1)+3]]²` with `a(0)=3`
-/

namespace A211547.P13718636805339018236
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f2 =>
  f2 (n - 1) + 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A211547.P13718636805339018236

namespace A211547

/-- `∑[char[a(n-1)+3]]²` -/
def P13718636805339018236.Spec : Prop :=
  ∀ n, (P13718636805339018236.a n : ℤ) = A211547 n

end A211547

/-! ## A211547.P11819879508445111091

`(sqrt(a(n-3))+1)²` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A211547.P11819879508445111091
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  (Real.sqrt (a (n - 3)) + 1) ^ 2

end

end A211547.P11819879508445111091

namespace A211547

/-- `(sqrt(a(n-3))+1)²` -/
def P11819879508445111091.Spec : Prop :=
  ∀ n, P11819879508445111091.a n = (A211547 n : ℝ)

end A211547

/-! ## A211547.P5603451770447437645

`∑[abs(a(n-3))]²` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1`
-/

namespace A211547.P5603451770447437645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 1] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A211547.P5603451770447437645

namespace A211547

/-- `∑[abs(a(n-3))]²` -/
def P5603451770447437645.Spec : Prop :=
  ∀ n, (P5603451770447437645.a n : ℤ) = A211547 n

end A211547

/-! ## A211547.P7657167419987990026

`∑[a(n-3)²]²` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1`
-/

namespace A211547.P7657167419987990026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 1] fun n f1 =>
  f1 (n - 3) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A211547.P7657167419987990026

namespace A211547

/-- `∑[a(n-3)²]²` -/
def P7657167419987990026.Spec : Prop :=
  ∀ n, (P7657167419987990026.a n : ℤ) = A211547 n

end A211547

/-! ## A211547.P15814863437467205072

`(comp[a(n-1)+4]-n)²` with `a(0)=3`
-/

namespace A211547.P15814863437467205072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + 4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)) ^ 2

end

end A211547.P15814863437467205072

namespace A211547

/-- `(comp[a(n-1)+4]-n)²` -/
def P15814863437467205072.Spec : Prop :=
  ∀ n, P15814863437467205072.a n = A211547 n

end A211547

/-! ## A211547.P6961627763614557052

`A002264(n)^2`
-/

namespace A211547.P6961627763614557052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 n ^ 2

end

end A211547.P6961627763614557052

namespace A211547

/-- `A002264(n)^2` -/
def P6961627763614557052.Spec : Prop :=
  ∀ n, P6961627763614557052.a n = A211547 n

end A211547

/-! ## A211547.P2840463012370123355

`A000290(floor(n/3))`
-/

namespace A211547.P2840463012370123355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 ⌊(n : ℚ) / 3⌋.toNat

end

end A211547.P2840463012370123355

namespace A211547

/-- `A000290(floor(n/3))` -/
def P2840463012370123355.Spec : Prop :=
  ∀ n, P2840463012370123355.a n = A211547 n

end A211547

/-! ## A211547.P12277300085901981040

`n²-A213035(n)`
-/

namespace A211547.P12277300085901981040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - A213035 n

end

end A211547.P12277300085901981040

namespace A211547

/-- `n²-A213035(n)` -/
def P12277300085901981040.Spec : Prop :=
  ∀ n, P12277300085901981040.a n = A211547 n

end A211547

/-! ## A211547.P12691097061335354942

`A008794(floor(2*n/3))`
-/

namespace A211547.P12691097061335354942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008794 ⌊2 * ((n : ℚ) / 3)⌋.toNat

end

end A211547.P12691097061335354942

namespace A211547

/-- `A008794(floor(2*n/3))` -/
def P12691097061335354942.Spec : Prop :=
  ∀ n, P12691097061335354942.a n = A211547 n

end A211547

/-! ## A211547.P10489757709176287617

`A115881(A130823(n+1))`
-/

namespace A211547.P10489757709176287617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115881 (A130823 (n + 1)).toNat

end

end A211547.P10489757709176287617

namespace A211547

/-- `A115881(A130823(n+1))` -/
def P10489757709176287617.Spec : Prop :=
  ∀ n, P10489757709176287617.a n = A211547 n

end A211547

/-!
# A211548: Sum of primes below Fibonacci(n).

The programs for A211548, there is no canonical definition to state claims against.
-/

/-! ## A211548.P11539787100240047895

`A007504(A182564(n))`
-/

namespace A211548.P11539787100240047895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A182564 n).toNat

end

end A211548.P11539787100240047895

/-! ## A211548.P16552645496728751827

`A175965(A182564(n)+2)-2`
-/

namespace A211548.P16552645496728751827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175965 (A182564 n + 2).toNat - 2

end

end A211548.P16552645496728751827

/-! ## A211548.P2617061891033802519

`A066911(A138185(n))`
-/

namespace A211548.P2617061891033802519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066911 (A138185 n).toNat

end

end A211548.P2617061891033802519

/-! ## A211548.P18258284946661882655

`A034387(A138185(n)-1)`
-/

namespace A211548.P18258284946661882655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (A138185 n - 1).toNat

end

end A211548.P18258284946661882655

/-!
# A211549: Number of (n+1) X (n+1) -9..9 symmetric matrices with every 2 X 2 subblock having sum zero and one or two distinct values.

The programs for A211549, the canonical program `A211549.P12408494511822516736` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211549 has offset 1).

The definition of A211549 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 473 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211549.P1356548306884312895

`ogf((31-19x-25x^2)/(1-2x+x^3))`
-/

namespace A211549.P1356548306884312895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [31, -19, -25] [1, -2, 0, 1] n

end

end A211549.P1356548306884312895

namespace A211549

/-- `ogf((31-19x-25x^2)/(1-2x+x^3))` -/
def P1356548306884312895.Spec : Prop :=
  ∀ n, P1356548306884312895.a n = A211549 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1356548306884312895.correct : P1356548306884312895.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211549, Nat.add_sub_cancel, A211549.P1356548306884312895.a, A211549.P12408494511822516736.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A211549

/-! ## A211549.P10023059598099406863

`2*a(n-1)-a(n-3)` with `a(0)=31, a(1)=43, a(2)=61`
-/

namespace A211549.P10023059598099406863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [31, 43, 61] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A211549.P10023059598099406863

namespace A211549

/-- `2*a(n-1)-a(n-3)` -/
def P10023059598099406863.Spec : Prop :=
  ∀ n, P10023059598099406863.a n = A211549 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10023059598099406863.correct : P10023059598099406863.Spec := by
  sequence_tactic Tactics.keepers_merged [A211549] [A211549.P10023059598099406863.a, A211549.P12408494511822516736.a] []

end A211549

/-! ## A211549.P12408494511822516736

`a(n-1)+a(n-2)-13` with `a(0)=31, a(1)=43`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211549

/-- `a(n-1)+a(n-2)-13` -/
def P12408494511822516736.Spec : Prop :=
  ∀ n, P12408494511822516736.a n = A211549 (n + 1)

theorem P12408494511822516736.correct : P12408494511822516736.Spec := by
  intro n
  simp only [A211549, Nat.add_sub_cancel]

end A211549

/-! ## A211549.P9466559059446834569

`a(n-1)-(13-a(n-2))` with `a(0)=31, a(1)=43`
-/

namespace A211549.P9466559059446834569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [31, 43] fun n a =>
  a (n - 1) - (13 - a (n - 2))

end

end A211549.P9466559059446834569

namespace A211549

/-- `a(n-1)-(13-a(n-2))` -/
def P9466559059446834569.Spec : Prop :=
  ∀ n, P9466559059446834569.a n = A211549 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P9466559059446834569.correct : P9466559059446834569.Spec := by
  intro n
  simp only [A211549, Nat.add_sub_cancel, A211549.P9466559059446834569.a, A211549.P12408494511822516736.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A211549

/-! ## A211549.P15357535025820605870

`A211813(n+1)-1`
-/

namespace A211549.P15357535025820605870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211813 (n + 1) - 1

end

end A211549.P15357535025820605870

namespace A211549

/-- `A211813(n+1)-1` -/
def P15357535025820605870.Spec : Prop :=
  ∀ n, P15357535025820605870.a n = A211549 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15357535025820605870.correct : P15357535025820605870.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211549] [A211549.P15357535025820605870.a, A211549.P12408494511822516736.a] [A211813, A211813.P4229429204270368905.a]

end A211549

/-! ## A211549.P6145871952517603869

`A211710(n+1)-3`
-/

namespace A211549.P6145871952517603869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211710 (n + 1) - 3

end

end A211549.P6145871952517603869

namespace A211549

/-- `A211710(n+1)-3` -/
def P6145871952517603869.Spec : Prop :=
  ∀ n, P6145871952517603869.a n = A211549 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6145871952517603869.correct : P6145871952517603869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211549] [A211549.P6145871952517603869.a, A211549.P12408494511822516736.a] [A211710, A211710.P13955364698227816698.a]

end A211549

/-! ## A211549.P8134577180432907503

`6*A048584(n)+1`
-/

namespace A211549.P8134577180432907503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A048584 n + 1

end

end A211549.P8134577180432907503

namespace A211549

/-- `6*A048584(n)+1` -/
def P8134577180432907503.Spec : Prop :=
  ∀ n, P8134577180432907503.a n = A211549 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8134577180432907503.correct : P8134577180432907503.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211549] [A211549.P8134577180432907503.a, A211549.P12408494511822516736.a] [A048584, A048584.P9091899586838581431.a]

end A211549

/-! ## A211549.P14088612512700087654

`6*A020706(n)+7`
-/

namespace A211549.P14088612512700087654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A020706 n + 7

end

end A211549.P14088612512700087654

namespace A211549

/-- `6*A020706(n)+7` -/
def P14088612512700087654.Spec : Prop :=
  ∀ n, P14088612512700087654.a n = A211549 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14088612512700087654.correct : P14088612512700087654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211549] [A211549.P14088612512700087654.a, A211549.P12408494511822516736.a] [A020706, A020706.P17542088062975438782.a, A000045, A000045.P11838749114346432762.a]

end A211549

/-! ## A211549.P12857024873394465359

`A330010(n+3)+13`
-/

namespace A211549.P12857024873394465359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330010 (n + 3) + 13

end

end A211549.P12857024873394465359

namespace A211549

/-- `A330010(n+3)+13` -/
def P12857024873394465359.Spec : Prop :=
  ∀ n, P12857024873394465359.a n = A211549 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12857024873394465359.correct : P12857024873394465359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211549] [A211549.P12857024873394465359.a, A211549.P12408494511822516736.a] [A330010, A330010.P3407223877072817178.a]

end A211549

/-! ## A211549.P15475079570506739372

`3*A211322(n+1)-2`
-/

namespace A211549.P15475079570506739372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A211322 (n + 1) - 2

end

end A211549.P15475079570506739372

namespace A211549

/-- `3*A211322(n+1)-2` -/
def P15475079570506739372.Spec : Prop :=
  ∀ n, P15475079570506739372.a n = A211549 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15475079570506739372.correct : P15475079570506739372.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211549] [A211549.P15475079570506739372.a, A211549.P12408494511822516736.a] [A211322, A211322.P17030240498738334825.a]

end A211549

/-! ## A211549.P14867494958552262351

`6*A006327(n+4)+31`
-/

namespace A211549.P14867494958552262351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A006327 (n + 4) + 31

end

end A211549.P14867494958552262351

namespace A211549

/-- `6*A006327(n+4)+31` -/
def P14867494958552262351.Spec : Prop :=
  ∀ n, P14867494958552262351.a n = A211549 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14867494958552262351.correct : P14867494958552262351.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211549] [A211549.P14867494958552262351.a, A211549.P12408494511822516736.a] [A006327, A006327.P16731944309453537489.a, A000045, A000045.P11838749114346432762.a]

end A211549

/-! ## A211549.P2028117943450156909

`2*3*(A020701(n)+2)+1`
-/

namespace A211549.P2028117943450156909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (3 * (A020701 n + 2)) + 1

end

end A211549.P2028117943450156909

namespace A211549

/-- `2*3*(A020701(n)+2)+1` -/
def P2028117943450156909.Spec : Prop :=
  ∀ n, P2028117943450156909.a n = A211549 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2028117943450156909.correct : P2028117943450156909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211549] [A211549.P2028117943450156909.a, A211549.P12408494511822516736.a] [A020701, A020701.P3023773977330208485.a]

end A211549

/-! ## A211549.P10520435735332863883

`6*(A000045(n+4)+2)+1`
-/

namespace A211549.P10520435735332863883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (A000045 (n + 4) + 2) + 1

end

end A211549.P10520435735332863883

namespace A211549

/-- `6*(A000045(n+4)+2)+1` -/
def P10520435735332863883.Spec : Prop :=
  ∀ n, P10520435735332863883.a n = A211549 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10520435735332863883.correct : P10520435735332863883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211549] [A211549.P10520435735332863883.a, A211549.P12408494511822516736.a] [A000045, A000045.P11838749114346432762.a]

end A211549

/-! ## A211549.P6268217418830779618

`6*(A001911(n+1)+3)+7`
-/

namespace A211549.P6268217418830779618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (A001911 (n + 1) + 3) + 7

end

end A211549.P6268217418830779618

namespace A211549

/-- `6*(A001911(n+1)+3)+7` -/
def P6268217418830779618.Spec : Prop :=
  ∀ n, P6268217418830779618.a n = A211549 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6268217418830779618.correct : P6268217418830779618.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211549] [A211549.P6268217418830779618.a, A211549.P12408494511822516736.a] [A001911, A001911.P2299546665043418976.a, A000045, A000045.P11838749114346432762.a]

end A211549

/-! ## A211549.P14743129732326785706

`A211466(n+1)+A090991(n+1)`
-/

namespace A211549.P14743129732326785706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211466 (n + 1) + A090991 (n + 1)

end

end A211549.P14743129732326785706

namespace A211549

/-- `A211466(n+1)+A090991(n+1)` -/
def P14743129732326785706.Spec : Prop :=
  ∀ n, P14743129732326785706.a n = A211549 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14743129732326785706.correct : P14743129732326785706.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211549] [A211549.P14743129732326785706.a, A211549.P12408494511822516736.a] [A090991, A090991.P7596988342963813071.a, A211466, A211466.P16375337698534124056.a]

end A211549

/-! ## A211549.P12709018895458510378

`A211253(n+1)+A211322(n+1)-1`
-/

namespace A211549.P12709018895458510378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211253 (n + 1) + (A211322 (n + 1) - 1)

end

end A211549.P12709018895458510378

namespace A211549

/-- `A211253(n+1)+A211322(n+1)-1` -/
def P12709018895458510378.Spec : Prop :=
  ∀ n, P12709018895458510378.a n = A211549 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12709018895458510378.correct : P12709018895458510378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211549] [A211549.P12709018895458510378.a, A211549.P12408494511822516736.a] [A211253, A211253.P15551715546563988252.a, A211322, A211322.P17030240498738334825.a]

end A211549

/-!
# A211557: Number of nonnegative integer arrays of length n+3 with new values 0 upwards introduced in order, and containing the value 3.

The programs for A211557, there is no canonical definition to state claims against.
-/

/-! ## A211557.P3926730699317546143

`∑[A005465(2+n)]`
-/

namespace A211557.P3926730699317546143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005465 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211557.P3926730699317546143

/-! ## A211557.P2787813387009119330

`A211561(3+∑[n+4])`
-/

namespace A211557.P2787813387009119330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211561 (3 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A211557.P2787813387009119330

/-! ## A211557.P4916200087579546538

`A133611(A167499(n+3))`
-/

namespace A211557.P4916200087579546538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133611 (A167499 (n + 3)).toNat

end

end A211557.P4916200087579546538

/-!
# A211558: Number of nonnegative integer arrays of length n+4 with new values 0 upwards introduced in order, and containing the value 4.

The programs for A211558, there is no canonical definition to state claims against.
-/

/-! ## A211558.P1676951903613161357

`A211561(A046691(n+3))`
-/

namespace A211558.P1676951903613161357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211561 (A046691 (n + 3)).toNat

end

end A211558.P1676951903613161357

/-! ## A211558.P15119746115610976308

`A137650(A155212(n)+13)`
-/

namespace A211558.P15119746115610976308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137650 (A155212 n + 13).toNat

end

end A211558.P15119746115610976308

/-! ## A211558.P15887609708444163775

`A133611(A167499(n+4)+1)`
-/

namespace A211558.P15887609708444163775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133611 (A167499 (n + 4) + 1).toNat

end

end A211558.P15887609708444163775

/-!
# A211559: Number of nonnegative integer arrays of length n+5 with new values 0 upwards introduced in order, and containing the value 5.

The programs for A211559, there is no canonical definition to state claims against.
-/

/-! ## A211559.P15802779574414256090

`A211561(A052905(3+n))`
-/

namespace A211559.P15802779574414256090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211561 (A052905 (3 + n)).toNat

end

end A211559.P15802779574414256090

/-! ## A211559.P1408375876339375620

`A133611(A167499(n+5)+2)`
-/

namespace A211559.P1408375876339375620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133611 (A167499 (n + 5) + 2).toNat

end

end A211559.P1408375876339375620

/-!
# A211560: Number of nonnegative integer arrays of length n+6 with new values 0 upwards introduced in order, and containing the value 6.

The programs for A211560, there is no canonical definition to state claims against.
-/

/-! ## A211560.P4043606019187605262

`A211561(A055999(n+4))`
-/

namespace A211560.P4043606019187605262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211561 (A055999 (n + 4)).toNat

end

end A211560.P4043606019187605262

/-! ## A211560.P14548502660017285947

`A133611(A167499(n+6)+3)`
-/

namespace A211560.P14548502660017285947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133611 (A167499 (n + 6) + 3).toNat

end

end A211560.P14548502660017285947

/-!
# A211561: T(n,k) = number of nonnegative integer arrays of length n+k-1 with new values 0 upwards introduced in order, and containing the value k-1.

The programs for A211561, there is no canonical definition to state claims against.
-/

/-! ## A211561.P16388485476526903349

`A137650(∑[char[∑[n]]]²-n)`
-/

namespace A211561.P16388485476526903349
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137650 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A211561.P16388485476526903349

/-! ## A211561.P6958586912751693775

`A133611(2*(row(n)-col(n)+1)+n+1)`
-/

namespace A211561.P6958586912751693775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133611 (2 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) + (n : ℤ) + 1).toNat

end

end A211561.P6958586912751693775

/-!
# A211562: Number of nonnegative integer arrays of length n+2 with new values 0 upwards introduced in order, and containing the value n-1.

The programs for A211562, the canonical program `A211562.P5589316892921567303` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211562 has offset 1).

The definition of A211562 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211562.P5589316892921567303

`ogf((5-11x+16x^2-9x^3+2x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211562

/-- `ogf((5-11x+16x^2-9x^3+2x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P5589316892921567303.Spec : Prop :=
  ∀ n, P5589316892921567303.a n = A211562 (n + 1)

theorem P5589316892921567303.correct : P5589316892921567303.Spec := by
  intro n
  simp only [A211562, Nat.add_sub_cancel]

end A211562

/-! ## A211562.P9446412628703786193

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=5, a(1)=14, a(2)=36, a(3)=81, a(4)=162`
-/

namespace A211562.P9446412628703786193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 14, 36, 81, 162] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A211562.P9446412628703786193

namespace A211562

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P9446412628703786193.Spec : Prop :=
  ∀ n, P9446412628703786193.a n = A211562 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9446412628703786193.correct : P9446412628703786193.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211562, Nat.add_sub_cancel, A211562.P9446412628703786193.a, A211562.P5589316892921567303.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A211562

/-! ## A211562.P12263089994820059600

`1/8*(n+1)^4+5/12*(n+1)^3+7/8*(n+1)²+19/12*(n+1)+2`
-/

namespace A211562.P12263089994820059600
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 8 * ((n + 1) ^ 4 : ℚ) + (5 : ℚ) / 12 * ((n + 1) ^ 3 : ℚ) + (7 : ℚ) / 8 * ((n + 1) ^ 2 : ℚ) + (19 : ℚ) / 12 * (n + 1 : ℚ) + 2

end

end A211562.P12263089994820059600

namespace A211562

/-- `1/8*(n+1)^4+5/12*(n+1)^3+7/8*(n+1)²+19/12*(n+1)+2` -/
def P12263089994820059600.Spec : Prop :=
  ∀ n, P12263089994820059600.a n = (A211562 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12263089994820059600.correct : P12263089994820059600.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211562, Nat.add_sub_cancel, A211562.P12263089994820059600.a, A211562.P5589316892921567303.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A211562

/-! ## A211562.P5614324165816787069

`Δ[A341209(n)+A051836(n)]`
-/

namespace A211562.P5614324165816787069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341209 n + A051836 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A211562.P5614324165816787069

namespace A211562

/-- `Δ[A341209(n)+A051836(n)]` -/
def P5614324165816787069.Spec : Prop :=
  ∀ n, P5614324165816787069.a n = A211562 (n + 1)

end A211562

/-! ## A211562.P2086263327067790355

`∑[A064808(n+1)+A000038(n)]`
-/

namespace A211562.P2086263327067790355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064808 (n + 1) + A000038 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211562.P2086263327067790355

namespace A211562

/-- `∑[A064808(n+1)+A000038(n)]` -/
def P2086263327067790355.Spec : Prop :=
  ∀ n, P2086263327067790355.a n = A211562 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2086263327067790355.correct : P2086263327067790355.Spec := by
  sequence_tactic Tactics.window7_closers_references [A211562] [A211562.P2086263327067790355.f1, A211562.P2086263327067790355.a, A211562.P5589316892921567303.a] [A000038, A000038.P13734959004655594922.a, A064808, A064808.P202906029436536577.a, A000007, A000007.P6599383543502402472.a]

end A211562

/-! ## A211562.P12680898079416448072

`∑[A064808(n+1)+2*A061393(n)%2]`
-/

namespace A211562.P12680898079416448072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064808 (n + 1) + 2 * Int.tmod (A061393 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A211562.P12680898079416448072

namespace A211562

/-- `∑[A064808(n+1)+2*A061393(n)%2]` -/
def P12680898079416448072.Spec : Prop :=
  ∀ n, P12680898079416448072.a n = A211562 (n + 1)

end A211562

/-! ## A211562.P8102849064558315046

`abs(A006003(n+2)-A130218(n+3))`
-/

namespace A211562.P8102849064558315046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A006003 (n + 2) - A130218 (n + 3)|

end

end A211562.P8102849064558315046

namespace A211562

/-- `abs(A006003(n+2)-A130218(n+3))` -/
def P8102849064558315046.Spec : Prop :=
  ∀ n, P8102849064558315046.a n = A211562 (n + 1)

end A211562

/-! ## A211562.P13038130639086793126

`Δ[A051836(n)+A000125(n+2)]`
-/

namespace A211562.P13038130639086793126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051836 n + A000125 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A211562.P13038130639086793126

namespace A211562

/-- `Δ[A051836(n)+A000125(n+2)]` -/
def P13038130639086793126.Spec : Prop :=
  ∀ n, P13038130639086793126.a n = A211562 (n + 1)

end A211562

/-! ## A211562.P17318207044844404259

`A211561(∑[n+2]+4)`
-/

namespace A211562.P17318207044844404259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211561 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A211562.P17318207044844404259

namespace A211562

/-- `A211561(∑[n+2]+4)` -/
def P17318207044844404259.Spec : Prop :=
  ∀ n, P17318207044844404259.a n = A211562 (n + 1)

end A211562

/-! ## A211562.P15102308762236857528

`A133611((n+3)²-∑[n+1])`
-/

namespace A211562.P15102308762236857528
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133611 ((n + 3) ^ 2 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A211562.P15102308762236857528

namespace A211562

/-- `A133611((n+3)²-∑[n+1])` -/
def P15102308762236857528.Spec : Prop :=
  ∀ n, P15102308762236857528.a n = A211562 (n + 1)

end A211562

/-!
# A211563: Number of nonnegative integer arrays of length n+3 with new values 0 upwards introduced in order, and containing the value n-1.

The programs for A211563, the canonical program `A211563.P8885277332103216765` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211563 has offset 1).

The definition of A211563 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211563.P8885277332103216765

`ogf((15-54x+129x^2-139x^3+92x^4-33x^5+5x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211563

/-- `ogf((15-54x+129x^2-139x^3+92x^4-33x^5+5x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P8885277332103216765.Spec : Prop :=
  ∀ n, P8885277332103216765.a n = A211563 (n + 1)

theorem P8885277332103216765.correct : P8885277332103216765.Spec := by
  intro n
  simp only [A211563, Nat.add_sub_cancel]

end A211563

/-! ## A211563.P1095052537085968158

`A211561(∑[n+3]+7)`
-/

namespace A211563.P1095052537085968158
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211561 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A211563.P1095052537085968158

namespace A211563

/-- `A211561(∑[n+3]+7)` -/
def P1095052537085968158.Spec : Prop :=
  ∀ n, P1095052537085968158.a n = A211563 (n + 1)

end A211563

/-! ## A211563.P13489485750230994110

`A133611(Δ[A111396(n)])`
-/

namespace A211563.P13489485750230994110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111396 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133611 (f1 (n + 1) - f1 n).toNat

end

end A211563.P13489485750230994110

namespace A211563

/-- `A133611(Δ[A111396(n)])` -/
def P13489485750230994110.Spec : Prop :=
  ∀ n, P13489485750230994110.a n = A211563 (n + 1)

end A211563

/-!
# A211564: Number of nonnegative integer arrays of length n+4 with new values 0 upwards introduced in order, and containing the value n-1.

The programs for A211564, there is no canonical definition to state claims against.
-/

/-! ## A211564.P16954348650846879410

`A211561(A167499(n+3))`
-/

namespace A211564.P16954348650846879410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211561 (A167499 (n + 3)).toNat

end

end A211564.P16954348650846879410

/-! ## A211564.P16168949282581665969

`A133611(A046691(n+4))`
-/

namespace A211564.P16168949282581665969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133611 (A046691 (n + 4)).toNat

end

end A211564.P16168949282581665969

/-!
# A211565: Number of nonnegative integer arrays of length n+5 with new values 0 upwards introduced in order, and containing the value n-1.

The programs for A211565, there is no canonical definition to state claims against.
-/

/-! ## A211565.P3531393924925500703

`A211561(A000124(n+5)+5)`
-/

namespace A211565.P3531393924925500703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211561 (A000124 (n + 5) + 5).toNat

end

end A211565.P3531393924925500703

/-! ## A211565.P11682242633380889530

`A133611(A052905(n+4))`
-/

namespace A211565.P11682242633380889530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133611 (A052905 (n + 4)).toNat

end

end A211565.P11682242633380889530

/-!
# A211566: Number of nonnegative integer arrays of length n+6 with new values 0 upwards introduced in order, and containing the value n-1.

The programs for A211566, there is no canonical definition to state claims against.
-/

/-! ## A211566.P13588861275788494272

`A211561(A167487(n+5))`
-/

namespace A211566.P13588861275788494272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211561 (A167487 (n + 5)).toNat

end

end A211566.P13588861275788494272

/-! ## A211566.P3336818120014058443

`A133611(A027379(n+6)-3)`
-/

namespace A211566.P3336818120014058443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133611 (A027379 (n + 6) - 3).toNat

end

end A211566.P3336818120014058443

/-!
# A211567: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two or four distinct values for every i,j,k<=n.

The programs for A211567, the canonical program `A211567.P6793695605798828179` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211567 has offset 1).

The definition of A211567 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 328 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211567.P6793695605798828179

`ogf((24-32x-124x^2+158x^3+154x^4-188x^5)/(1-3x-3x^2+15x^3-4x^4-18x^5+12x^6))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211567

/-- `ogf((24-32x-124x^2+158x^3+154x^4-188x^5)/(1-3x-3x^2+15x^3-4x^4-18x^5+12x^6))` -/
def P6793695605798828179.Spec : Prop :=
  ∀ n, P6793695605798828179.a n = A211567 (n + 1)

theorem P6793695605798828179.correct : P6793695605798828179.Spec := by
  intro n
  simp only [A211567, Nat.add_sub_cancel]

end A211567

/-! ## A211567.P755845901949076634

`A211568(n+1)-2*A006327(n+4)`
-/

namespace A211567.P755845901949076634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211568 (n + 1) - 2 * A006327 (n + 4)

end

end A211567.P755845901949076634

namespace A211567

/-- `A211568(n+1)-2*A006327(n+4)` -/
def P755845901949076634.Spec : Prop :=
  ∀ n, P755845901949076634.a n = A211567 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P755845901949076634.correct : P755845901949076634.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211567] [A211567.P755845901949076634.a, A211567.P6793695605798828179.a] [A006327, A006327.P16731944309453537489.a, A211568, A211568.P2404391428240630472.a, A000045, A000045.P11838749114346432762.a]

end A211567

/-! ## A211567.P14947684207349285724

`A211525(n+1)+A211568(n+1)-A211528(n+1)`
-/

namespace A211567.P14947684207349285724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211525 (n + 1) + (A211568 (n + 1) - A211528 (n + 1))

end

end A211567.P14947684207349285724

namespace A211567

/-- `A211525(n+1)+A211568(n+1)-A211528(n+1)` -/
def P14947684207349285724.Spec : Prop :=
  ∀ n, P14947684207349285724.a n = A211567 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14947684207349285724.correct : P14947684207349285724.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211567] [A211567.P14947684207349285724.a, A211567.P6793695605798828179.a] [A211525, A211525.P18373832557662633230.a, A211528, A211528.P14625012457903362307.a, A211568, A211568.P2404391428240630472.a, A006327, A006327.P16731944309453537489.a, A000045, A000045.P11838749114346432762.a]

end A211567

/-! ## A211567.P17658723652984981542

`A211526(n+1)+A211568(n+1)-A211529(n+1)`
-/

namespace A211567.P17658723652984981542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211526 (n + 1) + (A211568 (n + 1) - A211529 (n + 1))

end

end A211567.P17658723652984981542

namespace A211567

/-- `A211526(n+1)+A211568(n+1)-A211529(n+1)` -/
def P17658723652984981542.Spec : Prop :=
  ∀ n, P17658723652984981542.a n = A211567 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17658723652984981542.correct : P17658723652984981542.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211567] [A211567.P17658723652984981542.a, A211567.P6793695605798828179.a] [A211526, A211526.P11396501206578348479.a, A211529, A211529.P292426756212088253.a, A211568, A211568.P2404391428240630472.a, A006327, A006327.P16731944309453537489.a, A061776, A061776.P6419063357440924845.a, A095121, A095121.P4101196610852856255.a, A000045, A000045.P11838749114346432762.a]

end A211567

/-! ## A211567.P16761633773683138295

`A211568(n+1)+A211574(n+1)-A211575(n+1)`
-/

namespace A211567.P16761633773683138295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211568 (n + 1) + (A211574 (n + 1) - A211575 (n + 1))

end

end A211567.P16761633773683138295

namespace A211567

/-- `A211568(n+1)+A211574(n+1)-A211575(n+1)` -/
def P16761633773683138295.Spec : Prop :=
  ∀ n, P16761633773683138295.a n = A211567 (n + 1)

end A211567

/-! ## A211567.P1975486827206769063

`A211568(n+1)+A211588(n+1)-A211589(n+1)`
-/

namespace A211567.P1975486827206769063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211568 (n + 1) + (A211588 (n + 1) - A211589 (n + 1))

end

end A211567.P1975486827206769063

namespace A211567

/-- `A211568(n+1)+A211588(n+1)-A211589(n+1)` -/
def P1975486827206769063.Spec : Prop :=
  ∀ n, P1975486827206769063.a n = A211567 (n + 1)

end A211567

/-!
# A211568: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two, three or four distinct values for every i,j,k<=n.

The programs for A211568, the canonical program `A211568.P2404391428240630472` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211568 has offset 1).

The definition of A211568 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 330 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211568.P15890324558855952792

`ogf((24-52x-122x^2+290x^3+150x^4-456x^5-2x^6+164x^7)/(1-4x-x^2+21x^3-16x^4-29x^5+34x^6+6x^7-12x^8))`
-/

namespace A211568.P15890324558855952792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [24, -52, -122, 290, 150, -456, -2, 164] [1, -4, -1, 21, -16, -29, 34, 6, -12] n

end

end A211568.P15890324558855952792

namespace A211568

/-- `ogf((24-52x-122x^2+290x^3+150x^4-456x^5-2x^6+164x^7)/(1-4x-x^2+21x^3-16x^4-29x^5+34x^6+6x^7-12x^8))` -/
def P15890324558855952792.Spec : Prop :=
  ∀ n, P15890324558855952792.a n = A211568 (n + 1)

end A211568

/-! ## A211568.P2404391428240630472

`A211567(1+n)+2*A006327(n+4)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A211568

/-- `A211567(1+n)+2*A006327(n+4)` -/
def P2404391428240630472.Spec : Prop :=
  ∀ n, P2404391428240630472.a n = A211568 (n + 1)

theorem P2404391428240630472.correct : P2404391428240630472.Spec := by
  intro n
  simp only [A211568, Nat.add_sub_cancel]

end A211568

/-! ## A211568.P13170622550315621951

`A211528(n+1)+A211567(n+1)-A211525(n+1)`
-/

namespace A211568.P13170622550315621951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211528 (n + 1) + (A211567 (n + 1) - A211525 (n + 1))

end

end A211568.P13170622550315621951

namespace A211568

/-- `A211528(n+1)+A211567(n+1)-A211525(n+1)` -/
def P13170622550315621951.Spec : Prop :=
  ∀ n, P13170622550315621951.a n = A211568 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13170622550315621951.correct : P13170622550315621951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211568] [A211568.P13170622550315621951.a, A211568.P2404391428240630472.a] [A006327, A006327.P16731944309453537489.a, A211525, A211525.P18373832557662633230.a, A211528, A211528.P14625012457903362307.a, A211567, A211567.P6793695605798828179.a, A000045, A000045.P11838749114346432762.a]

end A211568

/-! ## A211568.P13218084861505291710

`A211529(n+1)+A211567(n+1)-A211526(n+1)`
-/

namespace A211568.P13218084861505291710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211529 (n + 1) + (A211567 (n + 1) - A211526 (n + 1))

end

end A211568.P13218084861505291710

namespace A211568

/-- `A211529(n+1)+A211567(n+1)-A211526(n+1)` -/
def P13218084861505291710.Spec : Prop :=
  ∀ n, P13218084861505291710.a n = A211568 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13218084861505291710.correct : P13218084861505291710.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A211568] [A211568.P13218084861505291710.a, A211568.P2404391428240630472.a] [A006327, A006327.P16731944309453537489.a, A211526, A211526.P11396501206578348479.a, A211529, A211529.P292426756212088253.a, A211567, A211567.P6793695605798828179.a, A000045, A000045.P11838749114346432762.a, A061776, A061776.P6419063357440924845.a, A095121, A095121.P4101196610852856255.a]

end A211568

/-! ## A211568.P3207278456376243383

`A211567(n+1)+A211575(n+1)-A211574(n+1)`
-/

namespace A211568.P3207278456376243383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211567 (n + 1) + (A211575 (n + 1) - A211574 (n + 1))

end

end A211568.P3207278456376243383

namespace A211568

/-- `A211567(n+1)+A211575(n+1)-A211574(n+1)` -/
def P3207278456376243383.Spec : Prop :=
  ∀ n, P3207278456376243383.a n = A211568 (n + 1)

end A211568

/-! ## A211568.P730906397451590756

`A211567(n+1)+A211589(n+1)-A211588(n+1)`
-/

namespace A211568.P730906397451590756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211567 (n + 1) + (A211589 (n + 1) - A211588 (n + 1))

end

end A211568.P730906397451590756

namespace A211568

/-- `A211567(n+1)+A211589(n+1)-A211588(n+1)` -/
def P730906397451590756.Spec : Prop :=
  ∀ n, P730906397451590756.a n = A211568 (n + 1)

end A211568

/-!
# A211569: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two, four or five distinct values for every i,j,k<=n.

The programs for A211569, the canonical program `A211569.P4564047300021264943` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211569 has offset 1).

The definition of A211569 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 327 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211569.P4564047300021264943

`ogf((24-44x-138x^2+250x^3+222x^4-392x^5-74x^6+116x^7)/(1-4x-x^2+21x^3-16x^4-29x^5+34x^6+6x^7-12x^8))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211569

/-- `ogf((24-44x-138x^2+250x^3+222x^4-392x^5-74x^6+116x^7)/(1-4x-x^2+21x^3-16x^4-29x^5+34x^6+6x^7-12x^8))` -/
def P4564047300021264943.Spec : Prop :=
  ∀ n, P4564047300021264943.a n = A211569 (n + 1)

theorem P4564047300021264943.correct : P4564047300021264943.Spec := by
  intro n
  simp only [A211569, Nat.add_sub_cancel]

end A211569

/-!
# A211570: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having three, four or five distinct values for every i,j,k<=n.

The programs for A211570, the canonical program `A211570.P13900154914944656727` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211570 has offset 1).

The definition of A211570 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 414 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211570.P1586658507691798225

`ogf((16+12x-64x^2-30x^3+58x^4)/(1-x-5x^2+5x^3+6x^4-6x^5))`
-/

namespace A211570.P1586658507691798225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [16, 12, -64, -30, 58] [1, -1, -5, 5, 6, -6] n

end

end A211570.P1586658507691798225

namespace A211570

/-- `ogf((16+12x-64x^2-30x^3+58x^4)/(1-x-5x^2+5x^3+6x^4-6x^5))` -/
def P1586658507691798225.Spec : Prop :=
  ∀ n, P1586658507691798225.a n = A211570 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1586658507691798225.correct : P1586658507691798225.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A211570, Nat.add_sub_cancel, A211570.P1586658507691798225.a, A211570.P13900154914944656727.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A211570

/-! ## A211570.P13900154914944656727

`a(n-1)+5*a(n-2)-5*a(n-3)-6*a(n-4)+6*a(n-5)` with `a(0)=16, a(1)=28, a(2)=44, a(3)=74, a(4)=116`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211570

/-- `a(n-1)+5*a(n-2)-5*a(n-3)-6*a(n-4)+6*a(n-5)` -/
def P13900154914944656727.Spec : Prop :=
  ∀ n, P13900154914944656727.a n = A211570 (n + 1)

theorem P13900154914944656727.correct : P13900154914944656727.Spec := by
  intro n
  simp only [A211570, Nat.add_sub_cancel]

end A211570

/-!
# A211571: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two, three, four or five distinct values for every i,j,k<=n.

The programs for A211571, the canonical program `A211571.P981129671596234966` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211571 has offset 1).

The definition of A211571 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 324 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211571.P981129671596234966

`ogf((24-60x-140x^2+402x^3+234x^4-908x^5-48x^6+794x^7-152x^8-198x^9+68x^10)/(1-5x+x^2+31x^3-39x^4-56x^5+116x^6+14x^7-115x^8+34x^9+30x^10-12x^11))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211571

/-- `ogf((24-60x-140x^2+402x^3+234x^4-908x^5-48x^6+794x^7-152x^8-198x^9+68x^10)/(1-5x+x^2+31x^3-39x^4-56x^5+116x^6+14x^7-115x^8+34x^9+30x^10-12x^11))` -/
def P981129671596234966.Spec : Prop :=
  ∀ n, P981129671596234966.a n = A211571 (n + 1)

theorem P981129671596234966.correct : P981129671596234966.Spec := by
  intro n
  simp only [A211571, Nat.add_sub_cancel]

end A211571

/-!
# A211572: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having one, two, three, four or five distinct values for every i,j,k<=n.

The programs for A211572, there is no canonical definition to state claims against.
-/

/-! ## A211572.P8317505298489117344

`A248356((n+1)*A248355(A248347(n+2)))`
-/

namespace A211572.P8317505298489117344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248356 ((n + 1 : ℤ) * A248355 (A248347 (n + 2)).toNat).toNat

end

end A211572.P8317505298489117344

/-!
# A211573: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having four or six distinct values for every i,j,k<=n.

The programs for A211573, the canonical program `A211573.P14887997633408474217` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211573 has offset 1).

The definition of A211573 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 253 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211573.P14887997633408474217

`ogf((16-4x-120x^2+56x^3+168x^4-96x^5)/(1-3x-6x^2+24x^3-4x^4-36x^5+24x^6))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211573

/-- `ogf((16-4x-120x^2+56x^3+168x^4-96x^5)/(1-3x-6x^2+24x^3-4x^4-36x^5+24x^6))` -/
def P14887997633408474217.Spec : Prop :=
  ∀ n, P14887997633408474217.a n = A211573 (n + 1)

theorem P14887997633408474217.correct : P14887997633408474217.Spec := by
  intro n
  simp only [A211573, Nat.add_sub_cancel]

end A211573

/-!
# A211574: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two, four or six distinct values for every i,j,k<=n.

The programs for A211574, there is no canonical definition to state claims against.
-/

/-! ## A211574.P1035956061526124795

`A211575(n+1)-2*A006327(n+4)`
-/

namespace A211574.P1035956061526124795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211575 (n + 1) - 2 * A006327 (n + 4)

end

end A211574.P1035956061526124795

/-! ## A211574.P17469575848077655285

`A211525(n+1)+A211575(n+1)-A211528(n+1)`
-/

namespace A211574.P17469575848077655285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211525 (n + 1) + (A211575 (n + 1) - A211528 (n + 1))

end

end A211574.P17469575848077655285

/-! ## A211574.P8493833332880500871

`A211526(n+1)+A211575(n+1)-A211529(n+1)`
-/

namespace A211574.P8493833332880500871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211526 (n + 1) + (A211575 (n + 1) - A211529 (n + 1))

end

end A211574.P8493833332880500871

/-! ## A211574.P10829107208335455688

`A211567(n+1)+A211575(n+1)-A211568(n+1)`
-/

namespace A211574.P10829107208335455688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211567 (n + 1) + (A211575 (n + 1) - A211568 (n + 1))

end

end A211574.P10829107208335455688

/-! ## A211574.P14082603267552428288

`A211575(n+1)+A211588(n+1)-A211589(n+1)`
-/

namespace A211574.P14082603267552428288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211575 (n + 1) + (A211588 (n + 1) - A211589 (n + 1))

end

end A211574.P14082603267552428288

/-!
# A211575: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two, three, four or six distinct values for every i,j,k<=n.

The programs for A211575, there is no canonical definition to state claims against.
-/

/-! ## A211575.P1072894076417908483

`A211574(n+1)+2*A006327(n+4)`
-/

namespace A211575.P1072894076417908483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211574 (n + 1) + 2 * A006327 (n + 4)

end

end A211575.P1072894076417908483

/-! ## A211575.P6899298314733471570

`A211528(n+1)+A211574(n+1)-A211525(n+1)`
-/

namespace A211575.P6899298314733471570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211528 (n + 1) + (A211574 (n + 1) - A211525 (n + 1))

end

end A211575.P6899298314733471570

/-! ## A211575.P10086903082027110699

`A211529(n+1)+A211574(n+1)-A211526(n+1)`
-/

namespace A211575.P10086903082027110699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211529 (n + 1) + (A211574 (n + 1) - A211526 (n + 1))

end

end A211575.P10086903082027110699

/-! ## A211575.P6942557177305172716

`A211568(n+1)+A211574(n+1)-A211567(n+1)`
-/

namespace A211575.P6942557177305172716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211568 (n + 1) + (A211574 (n + 1) - A211567 (n + 1))

end

end A211575.P6942557177305172716

/-! ## A211575.P6021319827033815665

`A211574(n+1)+A211589(n+1)-A211588(n+1)`
-/

namespace A211575.P6021319827033815665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211574 (n + 1) + (A211589 (n + 1) - A211588 (n + 1))

end

end A211575.P6021319827033815665

/-!
# A211576: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having four, five or six distinct values for every i,j,k<=n.

The programs for A211576, the canonical program `A211576.P2749653665950396761` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211576 has offset 1).

The definition of A211576 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 251 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211576.P2749653665950396761

`ogf((16-16x-180x^2+182x^3+636x^4-580x^5-842x^6+572x^7+372x^8-120x^9)/(1-4x-7x^2+45x^3-10x^4-155x^5+130x^6+180x^7-216x^8-36x^9+72x^10))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211576

/-- `ogf((16-16x-180x^2+182x^3+636x^4-580x^5-842x^6+572x^7+372x^8-120x^9)/(1-4x-7x^2+45x^3-10x^4-155x^5+130x^6+180x^7-216x^8-36x^9+72x^10))` -/
def P2749653665950396761.Spec : Prop :=
  ∀ n, P2749653665950396761.a n = A211576 (n + 1)

theorem P2749653665950396761.correct : P2749653665950396761.Spec := by
  intro n
  simp only [A211576, Nat.add_sub_cancel]

end A211576

/-! ## A211576.P15306621327561955685

`A211578(n+1)+A211590(n+1)-A211592(n+1)`
-/

namespace A211576.P15306621327561955685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211578 (n + 1) + (A211590 (n + 1) - A211592 (n + 1))

end

end A211576.P15306621327561955685

namespace A211576

/-- `A211578(n+1)+A211590(n+1)-A211592(n+1)` -/
def P15306621327561955685.Spec : Prop :=
  ∀ n, P15306621327561955685.a n = A211576 (n + 1)

end A211576

/-!
# A211578: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having three, four, five or six distinct values for every i,j,k<=n.

The programs for A211578, the canonical program `A211578.P5810656534427800214` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211578 has offset 1).

The definition of A211578 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 240 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211578.P5810656534427800214

`ogf((16+20x-152x^2-196x^3+336x^4+464x^5-72x^6-144x^7)/(1-2x-12x^2+21x^3+48x^4-64x^5-80x^6+60x^7+48x^8))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211578

/-- `ogf((16+20x-152x^2-196x^3+336x^4+464x^5-72x^6-144x^7)/(1-2x-12x^2+21x^3+48x^4-64x^5-80x^6+60x^7+48x^8))` -/
def P5810656534427800214.Spec : Prop :=
  ∀ n, P5810656534427800214.a n = A211578 (n + 1)

theorem P5810656534427800214.correct : P5810656534427800214.Spec := by
  intro n
  simp only [A211578, Nat.add_sub_cancel]

end A211578

/-! ## A211578.P6077613984604541982

`A211576(n+1)+A211592(n+1)-A211590(n+1)`
-/

namespace A211578.P6077613984604541982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211576 (n + 1) + (A211592 (n + 1) - A211590 (n + 1))

end

end A211578.P6077613984604541982

namespace A211578

/-- `A211576(n+1)+A211592(n+1)-A211590(n+1)` -/
def P6077613984604541982.Spec : Prop :=
  ∀ n, P6077613984604541982.a n = A211578 (n + 1)

end A211578

/-!
# A211579: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having one, three, four, five or six distinct values for every i,j,k<=n.

The programs for A211579, there is no canonical definition to state claims against.
-/

/-! ## A211579.P3986525311077558599

`A020882(A261474(n)+A003174(3*n+2))`
-/

namespace A211579.P3986525311077558599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020882 (A261474 n + A003174 (3 * n + 2)).toNat

end

end A211579.P3986525311077558599

/-!
# A211582: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having three, four, six or seven distinct values for every i,j,k<=n.

The programs for A211582, there is no canonical definition to state claims against.
-/

/-! ## A211582.P4469981121788405157

`A401069(A258121(n+1))`
-/

namespace A211582.P4469981121788405157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401069 (A258121 (n + 1)).toNat

end

end A211582.P4469981121788405157

/-!
# A211584: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having four, five, six or seven distinct values for every i,j,k<=n.

The programs for A211584, the canonical program `A211584.P444387332877647200` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A211584 has offset 1).

The definition of A211584 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 251 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A211584.P444387332877647200

`ogf((16-176x^2-2x^3+598x^4+90x^5-680x^6-252x^7+120x^8)/(1-3x-10x^2+35x^3+25x^4-130x^5+180x^7-36x^8-72x^9))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A211584

/-- `ogf((16-176x^2-2x^3+598x^4+90x^5-680x^6-252x^7+120x^8)/(1-3x-10x^2+35x^3+25x^4-130x^5+180x^7-36x^8-72x^9))` -/
def P444387332877647200.Spec : Prop :=
  ∀ n, P444387332877647200.a n = A211584 (n + 1)

theorem P444387332877647200.correct : P444387332877647200.Spec := by
  intro n
  simp only [A211584, Nat.add_sub_cancel]

end A211584

/-!
# A211588: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two, four, six or eight distinct values for every i,j,k<=n.

The programs for A211588, there is no canonical definition to state claims against.
-/

/-! ## A211588.P5867771842648779963

`A211589(n+1)-2*A006327(n+4)`
-/

namespace A211588.P5867771842648779963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211589 (n + 1) - 2 * A006327 (n + 4)

end

end A211588.P5867771842648779963

/-! ## A211588.P13992290929213482599

`A211525(n+1)+A211589(n+1)-A211528(n+1)`
-/

namespace A211588.P13992290929213482599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211525 (n + 1) + (A211589 (n + 1) - A211528 (n + 1))

end

end A211588.P13992290929213482599

/-! ## A211588.P9831260529268670261

`A211526(n+1)+A211589(n+1)-A211529(n+1)`
-/

namespace A211588.P9831260529268670261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211526 (n + 1) + (A211589 (n + 1) - A211529 (n + 1))

end

end A211588.P9831260529268670261

/-! ## A211588.P2106716906421836830

`A211567(n+1)+A211589(n+1)-A211568(n+1)`
-/

namespace A211588.P2106716906421836830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211567 (n + 1) + (A211589 (n + 1) - A211568 (n + 1))

end

end A211588.P2106716906421836830

/-! ## A211588.P6270916999984175149

`A211574(n+1)+A211589(n+1)-A211575(n+1)`
-/

namespace A211588.P6270916999984175149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211574 (n + 1) + (A211589 (n + 1) - A211575 (n + 1))

end

end A211588.P6270916999984175149

/-!
# A211589: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two, three, four, six or eight distinct values for every i,j,k<=n.

The programs for A211589, there is no canonical definition to state claims against.
-/

/-! ## A211589.P17147671825388601912

`A211588(n+1)+2*A006327(n+4)`
-/

namespace A211589.P17147671825388601912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211588 (n + 1) + 2 * A006327 (n + 4)

end

end A211589.P17147671825388601912

/-! ## A211589.P8411557224512178869

`A211528(n+1)+A211588(n+1)-A211525(n+1)`
-/

namespace A211589.P8411557224512178869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211528 (n + 1) + (A211588 (n + 1) - A211525 (n + 1))

end

end A211589.P8411557224512178869

/-! ## A211589.P976203524293956549

`A211529(n+1)+A211588(n+1)-A211526(n+1)`
-/

namespace A211589.P976203524293956549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211529 (n + 1) + (A211588 (n + 1) - A211526 (n + 1))

end

end A211589.P976203524293956549

/-! ## A211589.P16188891761778021505

`A211568(n+1)+A211588(n+1)-A211567(n+1)`
-/

namespace A211589.P16188891761778021505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211568 (n + 1) + (A211588 (n + 1) - A211567 (n + 1))

end

end A211589.P16188891761778021505

/-! ## A211589.P6312279735285784404

`A211575(n+1)+A211588(n+1)-A211574(n+1)`
-/

namespace A211589.P6312279735285784404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211575 (n + 1) + (A211588 (n + 1) - A211574 (n + 1))

end

end A211589.P6312279735285784404

/-!
# A211590: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having four, five, six or eight distinct values for every i,j,k<=n.

The programs for A211590, there is no canonical definition to state claims against.
-/

/-! ## A211590.P5537615803446032725

`A211576(n+1)+A211592(n+1)-A211578(n+1)`
-/

namespace A211590.P5537615803446032725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211576 (n + 1) + (A211592 (n + 1) - A211578 (n + 1))

end

end A211590.P5537615803446032725

/-!
# A211592: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having three, four, five, six or eight distinct values for every i,j,k<=n.

The programs for A211592, there is no canonical definition to state claims against.
-/

/-! ## A211592.P17446704493383532734

`A211578(n+1)+A211590(n+1)-A211576(n+1)`
-/

namespace A211592.P17446704493383532734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211578 (n + 1) + (A211590 (n + 1) - A211576 (n + 1))

end

end A211592.P17446704493383532734

/-!
# A211596: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having two, four, six, seven or eight distinct values for every i,j,k<=n.

The programs for A211596, there is no canonical definition to state claims against.
-/

/-! ## A211596.P16273595442166784992

`A316945(A106515(n))+A211588(n+1)`
-/

namespace A211596.P16273595442166784992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316945 (A106515 n).toNat + A211588 (n + 1)

end

end A211596.P16273595442166784992

/-!
# A211598: Number of -2..2 arrays x(i) of n+1 elements i=1..n+1 with set{t,u,v in 0,1}((x[i+t]+x[j+u]+x[k+v])*(-1)^(t+u+v)) having four, five, six, seven or eight distinct values for every i,j,k<=n.

The programs for A211598, there is no canonical definition to state claims against.
-/

/-! ## A211598.P4996736207075728787

`A233583(A211590(n+1)+A149701(n))`
-/

namespace A211598.P4996736207075728787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A211590 (n + 1) + A149701 n).toNat

end

end A211598.P4996736207075728787

