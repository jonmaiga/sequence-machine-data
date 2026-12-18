import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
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
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C010
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B003.C001
import Seq.B003.C004
import Seq.B004.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C001
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C003
import Seq.Opaque.C005
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C014
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A250700: Number of (n+1)X(1+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250700, there is no canonical definition to state claims against.
-/

/-! ## A250700.P12205771651197610200

`A250707(∑[n+1])`
-/

namespace A250700.P12205771651197610200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250700.P12205771651197610200

/-! ## A250700.P13437294685633419678

`record[A250707(n+1)/A027466(n)]`
-/

namespace A250700.P13437294685633419678
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250707 (n + 1) : ℚ) / (A027466 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250700.P13437294685633419678

/-! ## A250700.P410591481775190641

`record[gcd(A025581(n), A250707(n+1))]`
-/

namespace A250700.P410591481775190641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A025581 n) (A250707 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250700.P410591481775190641

/-! ## A250700.P1964694155357240975

`record[A250707(A057944(n^(n%2)))]`
-/

namespace A250700.P1964694155357240975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (A057944 (n ^ (n % 2))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250700.P1964694155357240975

/-! ## A250700.P3233420842099762140

`record[A010054(n+1)*A250707(n+1)]`
-/

namespace A250700.P3233420842099762140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 1) * A250707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250700.P3233420842099762140

/-!
# A250701: Number of (n+1)X(2+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250701, there is no canonical definition to state claims against.
-/

/-! ## A250701.P5283751265160534641

`A250707(∑[n+2])`
-/

namespace A250701.P5283751265160534641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250701.P5283751265160534641

/-! ## A250701.P16347012077985427659

`record[A250707(A000096(A028920(n)))]`
-/

namespace A250701.P16347012077985427659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (A000096 (A028920 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250701.P16347012077985427659

/-! ## A250701.P6995831424468332683

`record[A250707(A000096(A053261(n)))]`
-/

namespace A250701.P6995831424468332683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (A000096 (A053261 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250701.P6995831424468332683

/-! ## A250701.P18164635086254075926

`record[A250707(A000096(A003963(n+1)))]`
-/

namespace A250701.P18164635086254075926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (A000096 (A003963 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250701.P18164635086254075926

/-! ## A250701.P3614869673083255519

`record[A250707(A000096(A097285(n+1)))]`
-/

namespace A250701.P3614869673083255519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (A000096 (A097285 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250701.P3614869673083255519

/-!
# A250702: Number of (n+1)X(3+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250702, there is no canonical definition to state claims against.
-/

/-! ## A250702.P14724426253263545673

`A250707(∑[n+3]+1)`
-/

namespace A250702.P14724426253263545673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250702.P14724426253263545673

/-!
# A250703: Number of (n+1)X(4+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250703, there is no canonical definition to state claims against.
-/

/-! ## A250703.P8599766752496602089

`A250707(A141214(n+1))`
-/

namespace A250703.P8599766752496602089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (A141214 (n + 1)).toNat

end

end A250703.P8599766752496602089

/-!
# A250704: Number of (n+1) X (5+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250704, there is no canonical definition to state claims against.
-/

/-! ## A250704.P17700733194699243800

`A250707(Δ[A264443(n)])`
-/

namespace A250704.P17700733194699243800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (f1 (n + 1) - f1 n).toNat

end

end A250704.P17700733194699243800

/-!
# A250705: Number of (n+1) X (6+1) 0..3 arrays with nondecreasing x(i,j) + x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250705, there is no canonical definition to state claims against.
-/

/-! ## A250705.P14131405945174206427

`A250707(A052905(n+3))`
-/

namespace A250705.P14131405945174206427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (A052905 (n + 3)).toNat

end

end A250705.P14131405945174206427

/-!
# A250706: Number of (n+1)X(7+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250706, there is no canonical definition to state claims against.
-/

/-! ## A250706.P9232300621092890514

`A250707(A055999(n+4))`
-/

namespace A250706.P9232300621092890514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (A055999 (n + 4)).toNat

end

end A250706.P9232300621092890514

/-!
# A250708: Number of (1+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250708, there is no canonical definition to state claims against.
-/

/-! ## A250708.P6188494562644656481

`A250707(∑[n]+1)`
-/

namespace A250708.P6188494562644656481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250708.P6188494562644656481

/-! ## A250708.P7797489190545249078

`record[A250707(∑[A057979(n)])]`
-/

namespace A250708.P7797489190545249078
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250708.P7797489190545249078

/-! ## A250708.P1541311689401013675

`record[A010054(n)*A250707(n+1)]`
-/

namespace A250708.P1541311689401013675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A250707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250708.P1541311689401013675

/-! ## A250708.P10680288406515341582

`record[A250707(n+1)/A007318(n)]`
-/

namespace A250708.P10680288406515341582
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250707 (n + 1) : ℚ) / (A007318 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250708.P10680288406515341582

/-! ## A250708.P9517141373073172787

`record[A250707(n+1)/A008288(n)]`
-/

namespace A250708.P9517141373073172787
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250707 (n + 1) : ℚ) / (A008288 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250708.P9517141373073172787

/-!
# A250709: Number of (2+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250709, there is no canonical definition to state claims against.
-/

/-! ## A250709.P16210042783133139666

`A250707(∑[n+1]+2)`
-/

namespace A250709.P16210042783133139666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A250709.P16210042783133139666

/-! ## A250709.P7185883913844869688

`record[A250707(n+3)/A055905(n)]`
-/

namespace A250709.P7185883913844869688
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250707 (n + 3) : ℚ) / (A055905 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250709.P7185883913844869688

/-! ## A250709.P15821513987643259094

`record[A250707(n+3)/A008275(n+1)]`
-/

namespace A250709.P15821513987643259094
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250707 (n + 3) : ℚ) / (A008275 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250709.P15821513987643259094

/-!
# A250710: Number of (3+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250710, there is no canonical definition to state claims against.
-/

/-! ## A250710.P714203019026959725

`A250707(∑[n+2]+4)`
-/

namespace A250710.P714203019026959725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250710.P714203019026959725

/-!
# A250711: Number of (4+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250711, there is no canonical definition to state claims against.
-/

/-! ## A250711.P6156874859465516292

`A250707(A141214(n)+7)`
-/

namespace A250711.P6156874859465516292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (A141214 n + 7).toNat

end

end A250711.P6156874859465516292

/-!
# A250712: Number of (5+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250712, there is no canonical definition to state claims against.
-/

/-! ## A250712.P4973079388264332815

`A250707(A167499(3+n))`
-/

namespace A250712.P4973079388264332815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (A167499 (3 + n)).toNat

end

end A250712.P4973079388264332815

/-!
# A250713: Number of (6+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250713, there is no canonical definition to state claims against.
-/

/-! ## A250713.P5773511481321933564

`A250707(A166136(n+4))`
-/

namespace A250713.P5773511481321933564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (A166136 (n + 4)).toNat

end

end A250713.P5773511481321933564

/-!
# A250714: Number of (7+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250714, there is no canonical definition to state claims against.
-/

/-! ## A250714.P9041182472238988645

`A250707(A167487(n+5))`
-/

namespace A250714.P9041182472238988645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250707 (A167487 (n + 5)).toNat

end

end A250714.P9041182472238988645

/-!
# A250715: Numbers of the form 7^x + y^7 with x, y >= 0.

The programs for A250715, there is no canonical definition to state claims against.
-/

/-! ## A250715.P8289959914032215181

`∑[A307056(A307004(n+2))*n+1]`
-/

namespace A250715.P8289959914032215181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307056 (A307004 (n + 2)).toNat * (n : ℤ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250715.P8289959914032215181

/-!
# A250716: Primes of the form 3^x + y^3 with x, y >0.

The programs for A250716, there is no canonical definition to state claims against.
-/

/-! ## A250716.P5828974119648817765

`p?[A250483(n+4)]`
-/

namespace A250716.P5828974119648817765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250483 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A250716.P5828974119648817765

/-! ## A250716.P6885815672612499395

`∩[A157996(n+1), A250483(n+1)]`
-/

namespace A250716.P6885815672612499395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157996 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250483 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A250716.P6885815672612499395

/-! ## A250716.P10446318718916477545

`∩[A215848(n+1), A250483(n+1)]`
-/

namespace A250716.P10446318718916477545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250483 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A250716.P10446318718916477545

/-! ## A250716.P8013697711957574086

`∩[A216495(n+1), A250483(n+1)]`
-/

namespace A250716.P8013697711957574086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216495 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250483 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A250716.P8013697711957574086

/-! ## A250716.P14178191971703690383

`∩[A217090(n+1), A250483(n+1)]`
-/

namespace A250716.P14178191971703690383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250483 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A250716.P14178191971703690383

/-!
# A250717: Primes of the form 4^x + y^4 with x, y > 0.

The programs for A250717, there is no canonical definition to state claims against.
-/

/-! ## A250717.P6617281609217149238

`A092525(A002645(n+1))`
-/

namespace A250717.P6617281609217149238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092525 (A002645 (n + 1)).toNat

end

end A250717.P6617281609217149238

/-! ## A250717.P9724564607485878006

`A006530(80*A002645(n+1))`
-/

namespace A250717.P9724564607485878006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (80 * A002645 (n + 1)).toNat

end

end A250717.P9724564607485878006

/-! ## A250717.P10605845889954506311

`∩[A250481(n+1), A250545(n+1)]`
-/

namespace A250717.P10605845889954506311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250545 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A250717.P10605845889954506311

/-!
# A250722: Number of (n+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250722, there is no canonical definition to state claims against.
-/

/-! ## A250722.P914641102417966571

`A250729(∑[4*n]+1)`
-/

namespace A250722.P914641102417966571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250722.P914641102417966571

/-! ## A250722.P6197637169603171338

`record[A003982(n)*A250729(n+1)]`
-/

namespace A250722.P6197637169603171338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A250729 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250722.P6197637169603171338

/-! ## A250722.P8664904603207327220

`record[gcd(A037012(n), A250729(n+1))]`
-/

namespace A250722.P8664904603207327220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037012 n) (A250729 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250722.P8664904603207327220

/-! ## A250722.P573567583392279201

`record[A250729(A016813(n))/A076112(n+1)]`
-/

namespace A250722.P573567583392279201
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250729 (A016813 n).toNat : ℚ) / (A076112 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250722.P573567583392279201

/-!
# A250723: Number of (n+1) X (2+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250723, the canonical program `A250723.P16667113063916796021` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250723 has offset 1).

The definition of A250723 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250723.P6440031632204811631

`ogf((22-42x+11x^2+34x^3-31x^4+8x^5)/(1-4x+5x^2-5x^4+4x^5-x^6))`
-/

namespace A250723.P6440031632204811631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [22, -42, 11, 34, -31, 8] [1, -4, 5, 0, -5, 4, -1] n

end

end A250723.P6440031632204811631

namespace A250723

/-- `ogf((22-42x+11x^2+34x^3-31x^4+8x^5)/(1-4x+5x^2-5x^4+4x^5-x^6))` -/
def P6440031632204811631.Spec : Prop :=
  ∀ n, P6440031632204811631.a n = A250723 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6440031632204811631.correct : P6440031632204811631.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250723, Nat.add_sub_cancel, A250723.P6440031632204811631.a, A250723.P16667113063916796021.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250723

/-! ## A250723.P16667113063916796021

`4*a(n-1)-5*a(n-2)+5*a(n-4)-4*a(n-5)+a(n-6)` with `a(0)=22, a(1)=46, a(2)=85, a(3)=144, a(4)=230, a(5)=350`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250723

/-- `4*a(n-1)-5*a(n-2)+5*a(n-4)-4*a(n-5)+a(n-6)` -/
def P16667113063916796021.Spec : Prop :=
  ∀ n, P16667113063916796021.a n = A250723 (n + 1)

theorem P16667113063916796021.correct : P16667113063916796021.Spec := by
  intro n
  simp only [A250723, Nat.add_sub_cancel]

end A250723

/-! ## A250723.P10397126117216315960

`A133263(n+4)+∑[A173154(n+2)]`
-/

namespace A250723.P10397126117216315960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173154 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133263 (n + 4) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250723.P10397126117216315960

namespace A250723

/-- `A133263(n+4)+∑[A173154(n+2)]` -/
def P10397126117216315960.Spec : Prop :=
  ∀ n, P10397126117216315960.a n = A250723 (n + 1)

end A250723

/-! ## A250723.P14952638210398704174

`A014206(n+3)+∑[A005232(2*(n+2))]`
-/

namespace A250723.P14952638210398704174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005232 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014206 (n + 3) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250723.P14952638210398704174

namespace A250723

/-- `A014206(n+3)+∑[A005232(2*(n+2))]` -/
def P14952638210398704174.Spec : Prop :=
  ∀ n, P14952638210398704174.a n = A250723 (n + 1)

end A250723

/-! ## A250723.P17635138414491241810

`A250729(∑[n+2])`
-/

namespace A250723.P17635138414491241810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250723.P17635138414491241810

namespace A250723

/-- `A250729(∑[n+2])` -/
def P17635138414491241810.Spec : Prop :=
  ∀ n, P17635138414491241810.a n = A250723 (n + 1)

end A250723

/-! ## A250723.P16495116368214966544

`record[A250729(A000096(A003963(n+1)))]`
-/

namespace A250723.P16495116368214966544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (A000096 (A003963 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250723.P16495116368214966544

namespace A250723

/-- `record[A250729(A000096(A003963(n+1)))]` -/
def P16495116368214966544.Spec : Prop :=
  ∀ n, P16495116368214966544.a n = A250723 (n + 1)

end A250723

/-! ## A250723.P7669329704508805373

`record[A250729(A000096(A079643(n+1)))]`
-/

namespace A250723.P7669329704508805373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (A000096 (A079643 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250723.P7669329704508805373

namespace A250723

/-- `record[A250729(A000096(A079643(n+1)))]` -/
def P7669329704508805373.Spec : Prop :=
  ∀ n, P7669329704508805373.a n = A250723 (n + 1)

end A250723

/-! ## A250723.P11523550286706286660

`record[A250729(A000096(A220603(n+1)))]`
-/

namespace A250723.P11523550286706286660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (A000096 (A220603 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250723.P11523550286706286660

namespace A250723

/-- `record[A250729(A000096(A220603(n+1)))]` -/
def P11523550286706286660.Spec : Prop :=
  ∀ n, P11523550286706286660.a n = A250723 (n + 1)

end A250723

/-! ## A250723.P14457266282830844470

`record[A250729(A000096(A290103(n+1)))]`
-/

namespace A250723.P14457266282830844470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (A000096 (A290103 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250723.P14457266282830844470

namespace A250723

/-- `record[A250729(A000096(A290103(n+1)))]` -/
def P14457266282830844470.Spec : Prop :=
  ∀ n, P14457266282830844470.a n = A250723 (n + 1)

end A250723

/-!
# A250724: Number of (n+1) X (3+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250724, the canonical program `A250724.P14495835719039274925` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250724 has offset 1).

The definition of A250724 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250724.P16217670220830757559

`ogf((50-90x+18x^2+83x^3-70x^4+17x^5)/(1-4x+5x^2-5x^4+4x^5-x^6))`
-/

namespace A250724.P16217670220830757559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [50, -90, 18, 83, -70, 17] [1, -4, 5, 0, -5, 4, -1] n

end

end A250724.P16217670220830757559

namespace A250724

/-- `ogf((50-90x+18x^2+83x^3-70x^4+17x^5)/(1-4x+5x^2-5x^4+4x^5-x^6))` -/
def P16217670220830757559.Spec : Prop :=
  ∀ n, P16217670220830757559.a n = A250724 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16217670220830757559.correct : P16217670220830757559.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250724, Nat.add_sub_cancel, A250724.P16217670220830757559.a, A250724.P14495835719039274925.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250724

/-! ## A250724.P14495835719039274925

`4*a(n-1)-5*a(n-2)+5*a(n-4)-4*a(n-5)+a(n-6)` with `a(0)=50, a(1)=110, a(2)=208, a(3)=365, a(4)=600, a(5)=942`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250724

/-- `4*a(n-1)-5*a(n-2)+5*a(n-4)-4*a(n-5)+a(n-6)` -/
def P14495835719039274925.Spec : Prop :=
  ∀ n, P14495835719039274925.a n = A250724 (n + 1)

theorem P14495835719039274925.correct : P14495835719039274925.Spec := by
  intro n
  simp only [A250724, Nat.add_sub_cancel]

end A250724

/-! ## A250724.P9578326484604928936

`A250729(∑[n+3]+1)`
-/

namespace A250724.P9578326484604928936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250724.P9578326484604928936

namespace A250724

/-- `A250729(∑[n+3]+1)` -/
def P9578326484604928936.Spec : Prop :=
  ∀ n, P9578326484604928936.a n = A250724 (n + 1)

end A250724

/-!
# A250725: Number of (n+1) X (4+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250725, the canonical program `A250725.P9684120921318063585` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250725 has offset 1).

The definition of A250725 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250725.P9684120921318063585

`ogf((114-313x+237x^2+148x^3-316x^4+160x^5-25x^6-x^7)/(1-5x+9x^2-5x^3-5x^4+9x^5-5x^6+x^7))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250725

/-- `ogf((114-313x+237x^2+148x^3-316x^4+160x^5-25x^6-x^7)/(1-5x+9x^2-5x^3-5x^4+9x^5-5x^6+x^7))` -/
def P9684120921318063585.Spec : Prop :=
  ∀ n, P9684120921318063585.a n = A250725 (n + 1)

theorem P9684120921318063585.correct : P9684120921318063585.Spec := by
  intro n
  simp only [A250725, Nat.add_sub_cancel]

end A250725

/-! ## A250725.P9235991665930455230

`A250729(∑[n+4]+3)`
-/

namespace A250725.P9235991665930455230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A250725.P9235991665930455230

namespace A250725

/-- `A250729(∑[n+4]+3)` -/
def P9235991665930455230.Spec : Prop :=
  ∀ n, P9235991665930455230.a n = A250725 (n + 1)

end A250725

/-!
# A250726: Number of (n+1) X (5+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250726, there is no canonical definition to state claims against.
-/

/-! ## A250726.P11639938853199544925

`A250729(∑[n+5]+6)`
-/

namespace A250726.P11639938853199544925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A250726.P11639938853199544925

/-!
# A250727: Number of (n+1) X (6+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250727, there is no canonical definition to state claims against.
-/

/-! ## A250727.P7258584027578981792

`A250729(A052905(n+3))`
-/

namespace A250727.P7258584027578981792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (A052905 (n + 3)).toNat

end

end A250727.P7258584027578981792

/-!
# A250728: Number of (n+1)X(7+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250728, there is no canonical definition to state claims against.
-/

/-! ## A250728.P478177431690591687

`A250729(A055999(n+4))`
-/

namespace A250728.P478177431690591687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (A055999 (n + 4)).toNat

end

end A250728.P478177431690591687

/-!
# A250730: Number of (1+1)X(n+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250730, the canonical program `A250730.P6095042262793482170` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250730 has offset 1).

The definition of A250730 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 282 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250730.P6095042262793482170

`3*a(n-1)-a(n-2)-2*a(n-3)+a(n-4)` with `a(0)=9, a(1)=22, a(2)=50, a(3)=114`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250730

/-- `3*a(n-1)-a(n-2)-2*a(n-3)+a(n-4)` -/
def P6095042262793482170.Spec : Prop :=
  ∀ n, P6095042262793482170.a n = A250730 (n + 1)

theorem P6095042262793482170.correct : P6095042262793482170.Spec := by
  intro n
  simp only [A250730, Nat.add_sub_cancel]

end A250730

/-! ## A250730.P5187374120135140042

`A077850(2+n)+A006356(n)`
-/

namespace A250730.P5187374120135140042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077850 (2 + n) + A006356 n

end

end A250730.P5187374120135140042

namespace A250730

/-- `A077850(2+n)+A006356(n)` -/
def P5187374120135140042.Spec : Prop :=
  ∀ n, P5187374120135140042.a n = A250730 (n + 1)

end A250730

/-! ## A250730.P16906686483917560110

`A250576(1+n)-A106805(n)`
-/

namespace A250730.P16906686483917560110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250576 (1 + n) - A106805 n

end

end A250730.P16906686483917560110

namespace A250730

/-- `A250576(1+n)-A106805(n)` -/
def P16906686483917560110.Spec : Prop :=
  ∀ n, P16906686483917560110.a n = A250730 (n + 1)

end A250730

/-! ## A250730.P3456993638529797586

`A077998(n+1)+A077850(n+2)`
-/

namespace A250730.P3456993638529797586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077998 (n + 1) + A077850 (n + 2)

end

end A250730.P3456993638529797586

namespace A250730

/-- `A077998(n+1)+A077850(n+2)` -/
def P3456993638529797586.Spec : Prop :=
  ∀ n, P3456993638529797586.a n = A250730 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3456993638529797586.correct : P3456993638529797586.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250730] [A250730.P3456993638529797586.a, A250730.P6095042262793482170.a] [A077850, A077850.P8544488254574730932.a, A077998, A077998.P10353918802167166776.a]

end A250730

/-! ## A250730.P3534050542444584179

`A033304(n+2)-A052949(n+1)`
-/

namespace A250730.P3534050542444584179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033304 (n + 2) - A052949 (n + 1)

end

end A250730.P3534050542444584179

namespace A250730

/-- `A033304(n+2)-A052949(n+1)` -/
def P3534050542444584179.Spec : Prop :=
  ∀ n, P3534050542444584179.a n = A250730 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3534050542444584179.correct : P3534050542444584179.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250730] [A250730.P3534050542444584179.a, A250730.P6095042262793482170.a] [A033304, A033304.P2578425182462046637.a, A052949, A052949.P8385732411221850163.a]

end A250730

/-! ## A250730.P11758863156185431649

`A106803(n+2)+A077850(n+2)`
-/

namespace A250730.P11758863156185431649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106803 (n + 2) + A077850 (n + 2)

end

end A250730.P11758863156185431649

namespace A250730

/-- `A106803(n+2)+A077850(n+2)` -/
def P11758863156185431649.Spec : Prop :=
  ∀ n, P11758863156185431649.a n = A250730 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11758863156185431649.correct : P11758863156185431649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250730] [A250730.P11758863156185431649.a, A250730.P6095042262793482170.a] [A077850, A077850.P8544488254574730932.a, A106803, A106803.P6931847788555504054.a]

end A250730

/-! ## A250730.P15735733352379263733

`A106805(n+3)-(A106805(n)+1)`
-/

namespace A250730.P15735733352379263733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106805 (n + 3) - (A106805 n + 1)

end

end A250730.P15735733352379263733

namespace A250730

/-- `A106805(n+3)-(A106805(n)+1)` -/
def P15735733352379263733.Spec : Prop :=
  ∀ n, P15735733352379263733.a n = A250730 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15735733352379263733.correct : P15735733352379263733.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250730] [A250730.P15735733352379263733.a, A250730.P6095042262793482170.a] [A106805, A106805.P10230369565004288492.a]

end A250730

/-! ## A250730.P1673866806024236593

`A077850(n+1)+Δ[Δ[A077850(n+1)]]`
-/

namespace A250730.P1673866806024236593
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077850 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077850 (n + 1) + (f1 (n + 1) - f1 n)

end

end A250730.P1673866806024236593

namespace A250730

/-- `A077850(n+1)+Δ[Δ[A077850(n+1)]]` -/
def P1673866806024236593.Spec : Prop :=
  ∀ n, P1673866806024236593.a n = A250730 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1673866806024236593.correct : P1673866806024236593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250730] [A250730.P1673866806024236593.f2, A250730.P1673866806024236593.f1, A250730.P1673866806024236593.a, A250730.P6095042262793482170.a] [A077850, A077850.P8544488254574730932.a]

end A250730

/-! ## A250730.P14078965343493387827

`A250729(1+∑[n])`
-/

namespace A250730.P14078965343493387827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250730.P14078965343493387827

namespace A250730

/-- `A250729(1+∑[n])` -/
def P14078965343493387827.Spec : Prop :=
  ∀ n, P14078965343493387827.a n = A250730 (n + 1)

end A250730

/-! ## A250730.P1851994095263046147

`record[A250729(n+1)/A007318(n)]`
-/

namespace A250730.P1851994095263046147
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250729 (n + 1) : ℚ) / (A007318 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250730.P1851994095263046147

namespace A250730

/-- `record[A250729(n+1)/A007318(n)]` -/
def P1851994095263046147.Spec : Prop :=
  ∀ n, P1851994095263046147.a n = (A250730 (n + 1) : ℚ)

end A250730

/-!
# A250731: Number of (2+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250731, the canonical program `A250731.P7677101849927175857` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250731 has offset 1).

The definition of A250731 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 273 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250731.P6607454636252126254

`ogf((18+10x-18x^2-x^3)/(1-2x-2x^2+3x^3))`
-/

namespace A250731.P6607454636252126254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [18, 10, -18, -1] [1, -2, -2, 3] n

end

end A250731.P6607454636252126254

namespace A250731

/-- `ogf((18+10x-18x^2-x^3)/(1-2x-2x^2+3x^3))` -/
def P6607454636252126254.Spec : Prop :=
  ∀ n, P6607454636252126254.a n = A250731 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6607454636252126254.correct : P6607454636252126254.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250731, Nat.add_sub_cancel, A250731.P6607454636252126254.a, A250731.P7677101849927175857.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250731

/-! ## A250731.P7677101849927175857

`2*a(n-1)+2*a(n-2)-3*a(n-3)` with `a(0)=18, a(1)=46, a(2)=110, a(3)=257`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250731

/-- `2*a(n-1)+2*a(n-2)-3*a(n-3)` -/
def P7677101849927175857.Spec : Prop :=
  ∀ n, P7677101849927175857.a n = A250731 (n + 1)

theorem P7677101849927175857.correct : P7677101849927175857.Spec := by
  intro n
  simp only [A250731, Nat.add_sub_cancel]

end A250731

/-! ## A250731.P12885742821052990061

`A250729(∑[1+n]+2)`
-/

namespace A250731.P12885742821052990061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A250731.P12885742821052990061

namespace A250731

/-- `A250729(∑[1+n]+2)` -/
def P12885742821052990061.Spec : Prop :=
  ∀ n, P12885742821052990061.a n = A250731 (n + 1)

end A250731

/-!
# A250732: Number of (3+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250732, the canonical program `A250732.P1002672231257771777` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250732 has offset 1).

The definition of A250732 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 269 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250732.P1002672231257771777

`ogf((33-47x-66x^2+131x^3-41x^4-23x^5+14x^6-2x^7)/(1-4x+2x^2+9x^3-12x^4+2x^5+3x^6-x^7))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250732

/-- `ogf((33-47x-66x^2+131x^3-41x^4-23x^5+14x^6-2x^7)/(1-4x+2x^2+9x^3-12x^4+2x^5+3x^6-x^7))` -/
def P1002672231257771777.Spec : Prop :=
  ∀ n, P1002672231257771777.a n = A250732 (n + 1)

theorem P1002672231257771777.correct : P1002672231257771777.Spec := by
  intro n
  simp only [A250732, Nat.add_sub_cancel]

end A250732

/-! ## A250732.P2922232652330711013

`A250729(4+∑[n+2])`
-/

namespace A250732.P2922232652330711013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (4 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250732.P2922232652330711013

namespace A250732

/-- `A250729(4+∑[n+2])` -/
def P2922232652330711013.Spec : Prop :=
  ∀ n, P2922232652330711013.a n = A250732 (n + 1)

end A250732

/-!
# A250733: Number of (4+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250733, the canonical program `A250733.P5892253546772425965` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250733 has offset 1).

The definition of A250733 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 267 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250733.P5892253546772425965

`ogf((58-88x-153x^2+323x^3-81x^4-183x^5+149x^6-22x^7-8x^8)/(1-4x+x^2+13x^3-15x^4-3x^5+11x^6-4x^7))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250733

/-- `ogf((58-88x-153x^2+323x^3-81x^4-183x^5+149x^6-22x^7-8x^8)/(1-4x+x^2+13x^3-15x^4-3x^5+11x^6-4x^7))` -/
def P5892253546772425965.Spec : Prop :=
  ∀ n, P5892253546772425965.a n = A250733 (n + 1)

theorem P5892253546772425965.correct : P5892253546772425965.Spec := by
  intro n
  simp only [A250733, Nat.add_sub_cancel]

end A250733

/-! ## A250733.P11335465159202684990

`A250729(∑[3+n]+7)`
-/

namespace A250733.P11335465159202684990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A250733.P11335465159202684990

namespace A250733

/-- `A250729(∑[3+n]+7)` -/
def P11335465159202684990.Spec : Prop :=
  ∀ n, P11335465159202684990.a n = A250733 (n + 1)

end A250733

/-!
# A250734: Number of (5+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250734, the canonical program `A250734.P15169576736453467567` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250734 has offset 1).

The definition of A250734 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 266 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250734.P15169576736453467567

`ogf((99-166x-320x^2+783x^3-168x^4-804x^5+648x^6+48x^7-119x^8-17x^9+3x^10+3x^11)/(1-4x+17x^3-17x^4-12x^5+23x^6-6x^7-3x^8+x^9))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250734

/-- `ogf((99-166x-320x^2+783x^3-168x^4-804x^5+648x^6+48x^7-119x^8-17x^9+3x^10+3x^11)/(1-4x+17x^3-17x^4-12x^5+23x^6-6x^7-3x^8+x^9))` -/
def P15169576736453467567.Spec : Prop :=
  ∀ n, P15169576736453467567.a n = A250734 (n + 1)

theorem P15169576736453467567.correct : P15169576736453467567.Spec := by
  intro n
  simp only [A250734, Nat.add_sub_cancel]

end A250734

/-! ## A250734.P850631276013338523

`A250729(A167499(n+3))`
-/

namespace A250734.P850631276013338523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (A167499 (n + 3)).toNat

end

end A250734.P850631276013338523

namespace A250734

/-- `A250729(A167499(n+3))` -/
def P850631276013338523.Spec : Prop :=
  ∀ n, P850631276013338523.a n = A250734 (n + 1)

end A250734

/-!
# A250735: Number of (6+1)X(n+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250735, there is no canonical definition to state claims against.
-/

/-! ## A250735.P9094704309121246092

`A250729(A167499(n+4)+1)`
-/

namespace A250735.P9094704309121246092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (A167499 (n + 4) + 1).toNat

end

end A250735.P9094704309121246092

/-!
# A250736: Number of (7+1)X(n+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250736, there is no canonical definition to state claims against.
-/

/-! ## A250736.P4887731254156209125

`A250729(A167499(n+5)+2)`
-/

namespace A250736.P4887731254156209125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250729 (A167499 (n + 5) + 2).toNat

end

end A250736.P4887731254156209125

/-!
# A250737: Number of (n+1) X (3+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nonincreasing x(i,j)-x(i-1,j) in the j direction.

The programs for A250737, the canonical program `A250737.P1285217340800884059` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250737 has offset 1).

The definition of A250737 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250737.P1285217340800884059

`2^(n+2)+14`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250737

/-- `2^(n+2)+14` -/
def P1285217340800884059.Spec : Prop :=
  ∀ n, (P1285217340800884059.a n : ℤ) = A250737 (n + 1)

theorem P1285217340800884059.correct : P1285217340800884059.Spec := by
  intro n
  simp only [A250737, Nat.add_sub_cancel]

end A250737

/-! ## A250737.P17484973962775048649

`ogf((18-32x)/(1-3x+2x^2))`
-/

namespace A250737.P17484973962775048649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [18, -32] [1, -3, 2] n

end

end A250737.P17484973962775048649

namespace A250737

/-- `ogf((18-32x)/(1-3x+2x^2))` -/
def P17484973962775048649.Spec : Prop :=
  ∀ n, P17484973962775048649.a n = A250737 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17484973962775048649.correct : P17484973962775048649.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250737, Nat.add_sub_cancel, A250737.P17484973962775048649.a, A250737.P1285217340800884059.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250737

/-! ## A250737.P7763761803351279584

`3*a(n-1)-2*a(n-2)` with `a(0)=18, a(1)=22`
-/

namespace A250737.P7763761803351279584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [18, 22] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A250737.P7763761803351279584

namespace A250737

/-- `3*a(n-1)-2*a(n-2)` -/
def P7763761803351279584.Spec : Prop :=
  ∀ n, P7763761803351279584.a n = A250737 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P7763761803351279584.correct : P7763761803351279584.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A250737, Nat.add_sub_cancel, A250737.P7763761803351279584.a, A250737.P1285217340800884059.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A250737, Nat.add_sub_cancel, A250737.P7763761803351279584.a, A250737.P1285217340800884059.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250737

/-! ## A250737.P9946186348281729124

`2*(a(n-1)-7)` with `a(0)=18`
-/

namespace A250737.P9946186348281729124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [18] fun n a =>
  2 * (a (n - 1) - 7)

end

end A250737.P9946186348281729124

namespace A250737

/-- `2*(a(n-1)-7)` -/
def P9946186348281729124.Spec : Prop :=
  ∀ n, P9946186348281729124.a n = A250737 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P9946186348281729124.correct : P9946186348281729124.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A250737, Nat.add_sub_cancel, A250737.P9946186348281729124.a, A250737.P1285217340800884059.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A250737, Nat.add_sub_cancel, A250737.P9946186348281729124.a, A250737.P1285217340800884059.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250737

/-! ## A250737.P736211089717444156

`lcm(2, 7-a(n-1))` with `a(0)=18`
-/

namespace A250737.P736211089717444156
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [18] fun n a =>
  Int.lcm 2 (7 - (a (n - 1) : ℤ))

end

end A250737.P736211089717444156

namespace A250737

/-- `lcm(2, 7-a(n-1))` -/
def P736211089717444156.Spec : Prop :=
  ∀ n, (P736211089717444156.a n : ℤ) = A250737 (n + 1)

end A250737

/-! ## A250737.P8806377821666089037

`∑[a(n-1)+a(n-1)]` with `a(0)=18, a(1)=4`
-/

namespace A250737.P8806377821666089037
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [18, 4] fun n f1 =>
  f1 (n - 1) + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250737.P8806377821666089037

namespace A250737

/-- `∑[a(n-1)+a(n-1)]` -/
def P8806377821666089037.Spec : Prop :=
  ∀ n, (P8806377821666089037.a n : ℤ) = A250737 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8806377821666089037.correct : P8806377821666089037.Spec := by
  sequence_tactic Tactics.keepers_merged [A250737] [A250737.P8806377821666089037.f1, A250737.P8806377821666089037.a, A250737.P1285217340800884059.a] []

end A250737

/-! ## A250737.P14940498187517921484

`floor(a(n-1)+a(n-1)-14)` with `a(0)=18`

`floor` is left out, it is the identity on integers.
-/

namespace A250737.P14940498187517921484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [18] fun n a =>
  a (n - 1) + (a (n - 1) - 14)

end

end A250737.P14940498187517921484

namespace A250737

/-- `floor(a(n-1)+a(n-1)-14)` -/
def P14940498187517921484.Spec : Prop :=
  ∀ n, P14940498187517921484.a n = A250737 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P14940498187517921484.correct : P14940498187517921484.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A250737, Nat.add_sub_cancel, A250737.P14940498187517921484.a, A250737.P1285217340800884059.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A250737, Nat.add_sub_cancel, A250737.P14940498187517921484.a, A250737.P1285217340800884059.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250737

/-! ## A250737.P17265785205572447897

`floor(a(n-1)-(14-a(n-1)))` with `a(0)=18`

`floor` is left out, it is the identity on integers.
-/

namespace A250737.P17265785205572447897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [18] fun n a =>
  a (n - 1) - (14 - a (n - 1))

end

end A250737.P17265785205572447897

namespace A250737

/-- `floor(a(n-1)-(14-a(n-1)))` -/
def P17265785205572447897.Spec : Prop :=
  ∀ n, P17265785205572447897.a n = A250737 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P17265785205572447897.correct : P17265785205572447897.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A250737, Nat.add_sub_cancel, A250737.P17265785205572447897.a, A250737.P1285217340800884059.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A250737, Nat.add_sub_cancel, A250737.P17265785205572447897.a, A250737.P1285217340800884059.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250737

/-! ## A250737.P9761456371649610922

`record[A112032(n)+14]`
-/

namespace A250737.P9761456371649610922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112032 n + 14

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250737.P9761456371649610922

namespace A250737

/-- `record[A112032(n)+14]` -/
def P9761456371649610922.Spec : Prop :=
  ∀ n, P9761456371649610922.a n = A250737 (n + 1)

end A250737

/-! ## A250737.P1219386439242692522

`2*A168415(n+1)`
-/

namespace A250737.P1219386439242692522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A168415 (n + 1)

end

end A250737.P1219386439242692522

namespace A250737

/-- `2*A168415(n+1)` -/
def P1219386439242692522.Spec : Prop :=
  ∀ n, P1219386439242692522.a n = A250737 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1219386439242692522.correct : P1219386439242692522.Spec := by
  intro n
  simp only [A250737, Nat.add_sub_cancel, A250737.P1219386439242692522.a, A250737.P1285217340800884059.a, A168415, A168415.P15469723963420890649.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250737

/-! ## A250737.P12087796743988023126

`A209726(2*n+3)`
-/

namespace A250737.P12087796743988023126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209726 (2 * n + 3)

end

end A250737.P12087796743988023126

namespace A250737

/-- `A209726(2*n+3)` -/
def P12087796743988023126.Spec : Prop :=
  ∀ n, P12087796743988023126.a n = A250737 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12087796743988023126.correct : P12087796743988023126.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250737] [A250737.P12087796743988023126.a, A250737.P1285217340800884059.a] [A209726, A209726.P16224831591025779515.a]

end A250737

/-! ## A250737.P16299883270488792220

`2*(A153972(n+1)+1)`
-/

namespace A250737.P16299883270488792220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A153972 (n + 1) + 1)

end

end A250737.P16299883270488792220

namespace A250737

/-- `2*(A153972(n+1)+1)` -/
def P16299883270488792220.Spec : Prop :=
  ∀ n, P16299883270488792220.a n = A250737 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16299883270488792220.correct : P16299883270488792220.Spec := by
  intro n
  simp only [A250737, Nat.add_sub_cancel, A250737.P16299883270488792220.a, A250737.P1285217340800884059.a, A153972, A153972.P197572763491864962.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250737

/-! ## A250737.P7004630933456485416

`2*(A168614(n+1)+2)`
-/

namespace A250737.P7004630933456485416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A168614 (n + 1) + 2)

end

end A250737.P7004630933456485416

namespace A250737

/-- `2*(A168614(n+1)+2)` -/
def P7004630933456485416.Spec : Prop :=
  ∀ n, P7004630933456485416.a n = A250737 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7004630933456485416.correct : P7004630933456485416.Spec := by
  intro n
  simp only [A250737, Nat.add_sub_cancel, A250737.P7004630933456485416.a, A250737.P1285217340800884059.a, A168614, A168614.P8565637346810562881.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250737

/-! ## A250737.P7831786541481507624

`2*(A242475(n+1)-1)`
-/

namespace A250737.P7831786541481507624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A242475 (n + 1) - 1)

end

end A250737.P7831786541481507624

namespace A250737

/-- `2*(A242475(n+1)-1)` -/
def P7831786541481507624.Spec : Prop :=
  ∀ n, P7831786541481507624.a n = A250737 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7831786541481507624.correct : P7831786541481507624.Spec := by
  intro n
  simp only [A250737, Nat.add_sub_cancel, A250737.P7831786541481507624.a, A250737.P1285217340800884059.a, A242475, A242475.P2006482224610185527.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250737

/-! ## A250737.P3778269078160271750

`2*(A140504(n+1)+3)`
-/

namespace A250737.P3778269078160271750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A140504 (n + 1) + 3)

end

end A250737.P3778269078160271750

namespace A250737

/-- `2*(A140504(n+1)+3)` -/
def P3778269078160271750.Spec : Prop :=
  ∀ n, P3778269078160271750.a n = A250737 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3778269078160271750.correct : P3778269078160271750.Spec := by
  intro n
  simp only [A250737, Nat.add_sub_cancel, A250737.P3778269078160271750.a, A250737.P1285217340800884059.a, A140504, A140504.P8641820625195625758.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250737

/-! ## A250737.P12888945249452591794

`2*(A146528(n+1)+3)`
-/

namespace A250737.P12888945249452591794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A146528 (n + 1) + 3)

end

end A250737.P12888945249452591794

namespace A250737

/-- `2*(A146528(n+1)+3)` -/
def P12888945249452591794.Spec : Prop :=
  ∀ n, P12888945249452591794.a n = A250737 (n + 1)

end A250737

/-! ## A250737.P3991140612249216758

`2*(A188165(n+1)-2)`
-/

namespace A250737.P3991140612249216758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A188165 (n + 1) - 2)

end

end A250737.P3991140612249216758

namespace A250737

/-- `2*(A188165(n+1)-2)` -/
def P3991140612249216758.Spec : Prop :=
  ∀ n, P3991140612249216758.a n = A250737 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3991140612249216758.correct : P3991140612249216758.Spec := by
  intro n
  simp only [A250737, Nat.add_sub_cancel, A250737.P3991140612249216758.a, A250737.P1285217340800884059.a, A188165, A188165.P8185940414168996735.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250737

/-! ## A250737.P8868397209026151788

`2*(2*A062709(n)+1)`
-/

namespace A250737.P8868397209026151788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (2 * A062709 n + 1)

end

end A250737.P8868397209026151788

namespace A250737

/-- `2*(2*A062709(n)+1)` -/
def P8868397209026151788.Spec : Prop :=
  ∀ n, P8868397209026151788.a n = A250737 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8868397209026151788.correct : P8868397209026151788.Spec := by
  intro n
  simp only [A250737, Nat.add_sub_cancel, A250737.P8868397209026151788.a, A250737.P1285217340800884059.a, A062709, A062709.P9130590619411367143.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250737

/-! ## A250737.P3897423986094789928

`2*(A246139(n+1)-3)`
-/

namespace A250737.P3897423986094789928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A246139 (n + 1) - 3)

end

end A250737.P3897423986094789928

namespace A250737

/-- `2*(A246139(n+1)-3)` -/
def P3897423986094789928.Spec : Prop :=
  ∀ n, P3897423986094789928.a n = A250737 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3897423986094789928.correct : P3897423986094789928.Spec := by
  intro n
  simp only [A250737, Nat.add_sub_cancel, A250737.P3897423986094789928.a, A250737.P1285217340800884059.a, A246139, A246139.P9892592564014298492.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250737

/-! ## A250737.P10304984362167274755

`2*(A052548(n+1)+5)`
-/

namespace A250737.P10304984362167274755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A052548 (n + 1) + 5)

end

end A250737.P10304984362167274755

namespace A250737

/-- `2*(A052548(n+1)+5)` -/
def P10304984362167274755.Spec : Prop :=
  ∀ n, P10304984362167274755.a n = A250737 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10304984362167274755.correct : P10304984362167274755.Spec := by
  intro n
  simp only [A250737, Nat.add_sub_cancel, A250737.P10304984362167274755.a, A250737.P1285217340800884059.a, A052548, A052548.P18180923888402085992.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250737

/-!
# A250738: Number of (n+1) X (4+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nonincreasing x(i,j)-x(i-1,j) in the j direction.

The programs for A250738, the canonical program `A250738.P2644938546744848395` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250738 has offset 1).

The definition of A250738 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250738.P2644938546744848395

`2^(n+2)+30`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250738

/-- `2^(n+2)+30` -/
def P2644938546744848395.Spec : Prop :=
  ∀ n, (P2644938546744848395.a n : ℤ) = A250738 (n + 1)

theorem P2644938546744848395.correct : P2644938546744848395.Spec := by
  intro n
  simp only [A250738, Nat.add_sub_cancel]

end A250738

/-! ## A250738.P1135990089518293043

`ogf((34-64x)/(1-3x+2x^2))`
-/

namespace A250738.P1135990089518293043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [34, -64] [1, -3, 2] n

end

end A250738.P1135990089518293043

namespace A250738

/-- `ogf((34-64x)/(1-3x+2x^2))` -/
def P1135990089518293043.Spec : Prop :=
  ∀ n, P1135990089518293043.a n = A250738 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1135990089518293043.correct : P1135990089518293043.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250738, Nat.add_sub_cancel, A250738.P1135990089518293043.a, A250738.P2644938546744848395.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250738

/-! ## A250738.P11103191073162283901

`3*a(n-1)-2*a(n-2)` with `a(0)=34, a(1)=38`
-/

namespace A250738.P11103191073162283901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [34, 38] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A250738.P11103191073162283901

namespace A250738

/-- `3*a(n-1)-2*a(n-2)` -/
def P11103191073162283901.Spec : Prop :=
  ∀ n, P11103191073162283901.a n = A250738 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P11103191073162283901.correct : P11103191073162283901.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A250738, Nat.add_sub_cancel, A250738.P11103191073162283901.a, A250738.P2644938546744848395.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A250738, Nat.add_sub_cancel, A250738.P11103191073162283901.a, A250738.P2644938546744848395.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250738

/-! ## A250738.P3236170495105131997

`2*(a(n-1)-15)` with `a(0)=34`
-/

namespace A250738.P3236170495105131997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [34] fun n a =>
  2 * (a (n - 1) - 15)

end

end A250738.P3236170495105131997

namespace A250738

/-- `2*(a(n-1)-15)` -/
def P3236170495105131997.Spec : Prop :=
  ∀ n, P3236170495105131997.a n = A250738 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P3236170495105131997.correct : P3236170495105131997.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A250738, Nat.add_sub_cancel, A250738.P3236170495105131997.a, A250738.P2644938546744848395.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A250738, Nat.add_sub_cancel, A250738.P3236170495105131997.a, A250738.P2644938546744848395.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250738

/-! ## A250738.P1212642005914121428

`∑[n-xor(n-a(n-1), a(n-1))]` with `a(0)=34`
-/

namespace A250738.P1212642005914121428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [34] fun n f1 =>
  (n : ℤ) - Int.xor ((n : ℤ) - f1 (n - 1)) (f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250738.P1212642005914121428

namespace A250738

/-- `∑[n-xor(n-a(n-1), a(n-1))]` -/
def P1212642005914121428.Spec : Prop :=
  ∀ n, P1212642005914121428.a n = A250738 (n + 1)

end A250738

/-! ## A250738.P5761396615813651144

`2*(A126646(n)+16)`
-/

namespace A250738.P5761396615813651144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A126646 n + 16)

end

end A250738.P5761396615813651144

namespace A250738

/-- `2*(A126646(n)+16)` -/
def P5761396615813651144.Spec : Prop :=
  ∀ n, P5761396615813651144.a n = A250738 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5761396615813651144.correct : P5761396615813651144.Spec := by
  intro n
  simp only [A250738, Nat.add_sub_cancel, A250738.P5761396615813651144.a, A250738.P2644938546744848395.a, A126646, A126646.P3746310572697910447.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A250738

/-! ## A250738.P17284314680776942038

`2*(∑[A000079(n)]+16)`
-/

namespace A250738.P17284314680776942038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A250738.P17284314680776942038

namespace A250738

/-- `2*(∑[A000079(n)]+16)` -/
def P17284314680776942038.Spec : Prop :=
  ∀ n, P17284314680776942038.a n = A250738 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17284314680776942038.correct : P17284314680776942038.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250738] [A250738.P17284314680776942038.f1, A250738.P17284314680776942038.a, A250738.P2644938546744848395.a] [A000079, A000079.P10855139691139572931.a]

end A250738

/-! ## A250738.P4771953625450489222

`2*(2*A153972(n)+3)`
-/

namespace A250738.P4771953625450489222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (2 * A153972 n + 3)

end

end A250738.P4771953625450489222

namespace A250738

/-- `2*(2*A153972(n)+3)` -/
def P4771953625450489222.Spec : Prop :=
  ∀ n, P4771953625450489222.a n = A250738 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4771953625450489222.correct : P4771953625450489222.Spec := by
  intro n
  simp only [A250738, Nat.add_sub_cancel, A250738.P4771953625450489222.a, A250738.P2644938546744848395.a, A153972, A153972.P197572763491864962.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250738

/-! ## A250738.P11414271971450531391

`2*(2*A062709(n)+9)`
-/

namespace A250738.P11414271971450531391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (2 * A062709 n + 9)

end

end A250738.P11414271971450531391

namespace A250738

/-- `2*(2*A062709(n)+9)` -/
def P11414271971450531391.Spec : Prop :=
  ∀ n, P11414271971450531391.a n = A250738 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11414271971450531391.correct : P11414271971450531391.Spec := by
  intro n
  simp only [A250738, Nat.add_sub_cancel, A250738.P11414271971450531391.a, A250738.P2644938546744848395.a, A062709, A062709.P9130590619411367143.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250738

/-! ## A250738.P1470150582922719646

`2*(A011782(n+2)+15)`
-/

namespace A250738.P1470150582922719646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A011782 (n + 2) + 15)

end

end A250738.P1470150582922719646

namespace A250738

/-- `2*(A011782(n+2)+15)` -/
def P1470150582922719646.Spec : Prop :=
  ∀ n, P1470150582922719646.a n = A250738 (n + 1)

end A250738

/-! ## A250738.P16536824759655281242

`record[A122111(2*n+3)+30]`
-/

namespace A250738.P16536824759655281242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122111 (2 * n + 3) + 30

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250738.P16536824759655281242

namespace A250738

/-- `record[A122111(2*n+3)+30]` -/
def P16536824759655281242.Spec : Prop :=
  ∀ n, P16536824759655281242.a n = A250738 (n + 1)

end A250738

/-! ## A250738.P9098935118787178218

`2*(A209726(2*n+1)+1)`
-/

namespace A250738.P9098935118787178218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A209726 (2 * n + 1) + 1)

end

end A250738.P9098935118787178218

namespace A250738

/-- `2*(A209726(2*n+1)+1)` -/
def P9098935118787178218.Spec : Prop :=
  ∀ n, P9098935118787178218.a n = A250738 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9098935118787178218.correct : P9098935118787178218.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250738] [A250738.P9098935118787178218.a, A250738.P2644938546744848395.a] [A209726, A209726.P16224831591025779515.a]

end A250738

/-! ## A250738.P13844827981227177883

`2*((8/2)²+A000225(n+1))`
-/

namespace A250738.P13844827981227177883
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (((8 : ℚ) / 2) ^ 2 + (A000225 (n + 1) : ℚ))

end

end A250738.P13844827981227177883

namespace A250738

/-- `2*((8/2)²+A000225(n+1))` -/
def P13844827981227177883.Spec : Prop :=
  ∀ n, P13844827981227177883.a n = (A250738 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13844827981227177883.correct : P13844827981227177883.Spec := by
  intro n
  simp only [A250738, Nat.add_sub_cancel, A250738.P13844827981227177883.a, A250738.P2644938546744848395.a, A000225, A000225.P6535533121115206393.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250738

/-! ## A250738.P8398617131018018393

`2*(A316742(2*n)+(8/2)²)`
-/

namespace A250738.P8398617131018018393
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A316742 (2 * n) : ℚ) + ((8 : ℚ) / 2) ^ 2)

end

end A250738.P8398617131018018393

namespace A250738

/-- `2*(A316742(2*n)+(8/2)²)` -/
def P8398617131018018393.Spec : Prop :=
  ∀ n, P8398617131018018393.a n = (A250738 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8398617131018018393.correct : P8398617131018018393.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250738] [A250738.P8398617131018018393.a, A250738.P2644938546744848395.a] [A316742, A316742.P1027657054092603322.a]

end A250738

/-! ## A250738.P14539659640608895567

`record[A090988(n+2)+30]`
-/

namespace A250738.P14539659640608895567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090988 (n + 2) + 30

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250738.P14539659640608895567

namespace A250738

/-- `record[A090988(n+2)+30]` -/
def P14539659640608895567.Spec : Prop :=
  ∀ n, P14539659640608895567.a n = A250738 (n + 1)

end A250738

/-!
# A250739: Number of (n+1) X (5+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nonincreasing x(i,j)-x(i-1,j) in the j direction.

The programs for A250739, the canonical program `A250739.P17350480367599282162` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250739 has offset 1).

The definition of A250739 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250739.P17350480367599282162

`2^(n+2)+62`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250739

/-- `2^(n+2)+62` -/
def P17350480367599282162.Spec : Prop :=
  ∀ n, (P17350480367599282162.a n : ℤ) = A250739 (n + 1)

theorem P17350480367599282162.correct : P17350480367599282162.Spec := by
  intro n
  simp only [A250739, Nat.add_sub_cancel]

end A250739

/-! ## A250739.P3045168540338130454

`ogf((66-128x)/(1-3x+2x^2))`
-/

namespace A250739.P3045168540338130454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [66, -128] [1, -3, 2] n

end

end A250739.P3045168540338130454

namespace A250739

/-- `ogf((66-128x)/(1-3x+2x^2))` -/
def P3045168540338130454.Spec : Prop :=
  ∀ n, P3045168540338130454.a n = A250739 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3045168540338130454.correct : P3045168540338130454.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250739, Nat.add_sub_cancel, A250739.P3045168540338130454.a, A250739.P17350480367599282162.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250739

/-! ## A250739.P11515790889485522722

`3*a(n-1)-2*a(n-2)` with `a(0)=66, a(1)=70`
-/

namespace A250739.P11515790889485522722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [66, 70] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A250739.P11515790889485522722

namespace A250739

/-- `3*a(n-1)-2*a(n-2)` -/
def P11515790889485522722.Spec : Prop :=
  ∀ n, P11515790889485522722.a n = A250739 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P11515790889485522722.correct : P11515790889485522722.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A250739, Nat.add_sub_cancel, A250739.P11515790889485522722.a, A250739.P17350480367599282162.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A250739, Nat.add_sub_cancel, A250739.P11515790889485522722.a, A250739.P17350480367599282162.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250739

/-! ## A250739.P16642468485489817493

`2*(a(n-1)-31)` with `a(0)=66`
-/

namespace A250739.P16642468485489817493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [66] fun n a =>
  2 * (a (n - 1) - 31)

end

end A250739.P16642468485489817493

namespace A250739

/-- `2*(a(n-1)-31)` -/
def P16642468485489817493.Spec : Prop :=
  ∀ n, P16642468485489817493.a n = A250739 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P16642468485489817493.correct : P16642468485489817493.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A250739, Nat.add_sub_cancel, A250739.P16642468485489817493.a, A250739.P17350480367599282162.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A250739, Nat.add_sub_cancel, A250739.P16642468485489817493.a, A250739.P17350480367599282162.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250739

/-! ## A250739.P14134655938948213039

`record[A112032(n)+62]`
-/

namespace A250739.P14134655938948213039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112032 n + 62

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250739.P14134655938948213039

namespace A250739

/-- `record[A112032(n)+62]` -/
def P14134655938948213039.Spec : Prop :=
  ∀ n, P14134655938948213039.a n = A250739 (n + 1)

end A250739

/-! ## A250739.P5468537871630730771

`2*(A048578(n)+30)`
-/

namespace A250739.P5468537871630730771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A048578 n + 30)

end

end A250739.P5468537871630730771

namespace A250739

/-- `2*(A048578(n)+30)` -/
def P5468537871630730771.Spec : Prop :=
  ∀ n, P5468537871630730771.a n = A250739 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5468537871630730771.correct : P5468537871630730771.Spec := by
  intro n
  simp only [A250739, Nat.add_sub_cancel, A250739.P5468537871630730771.a, A250739.P17350480367599282162.a, A048578, A048578.P13686089786535013419.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250739

/-! ## A250739.P14023630958470309287

`2*(A126646(n)+32)`
-/

namespace A250739.P14023630958470309287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A126646 n + 32)

end

end A250739.P14023630958470309287

namespace A250739

/-- `2*(A126646(n)+32)` -/
def P14023630958470309287.Spec : Prop :=
  ∀ n, P14023630958470309287.a n = A250739 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14023630958470309287.correct : P14023630958470309287.Spec := by
  intro n
  simp only [A250739, Nat.add_sub_cancel, A250739.P14023630958470309287.a, A250739.P17350480367599282162.a, A126646, A126646.P3746310572697910447.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A250739

/-! ## A250739.P16714965888768771472

`2*(A000079(n+1)+31)`
-/

namespace A250739.P16714965888768771472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000079 (n + 1) + 31)

end

end A250739.P16714965888768771472

namespace A250739

/-- `2*(A000079(n+1)+31)` -/
def P16714965888768771472.Spec : Prop :=
  ∀ n, P16714965888768771472.a n = A250739 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16714965888768771472.correct : P16714965888768771472.Spec := by
  intro n
  simp only [A250739, Nat.add_sub_cancel, A250739.P16714965888768771472.a, A250739.P17350480367599282162.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250739

/-! ## A250739.P9411369011264310245

`2*(32+A000225(n+1))`
-/

namespace A250739.P9411369011264310245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (32 + A000225 (n + 1))

end

end A250739.P9411369011264310245

namespace A250739

/-- `2*(32+A000225(n+1))` -/
def P9411369011264310245.Spec : Prop :=
  ∀ n, P9411369011264310245.a n = A250739 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9411369011264310245.correct : P9411369011264310245.Spec := by
  intro n
  simp only [A250739, Nat.add_sub_cancel, A250739.P9411369011264310245.a, A250739.P17350480367599282162.a, A000225, A000225.P6535533121115206393.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250739

/-! ## A250739.P10370528750921741733

`Δ[A126646(n+1)+A304839(n+1)+n]`
-/

namespace A250739.P10370528750921741733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 (n + 1) + (A304839 (n + 1) + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250739.P10370528750921741733

namespace A250739

/-- `Δ[A126646(n+1)+A304839(n+1)+n]` -/
def P10370528750921741733.Spec : Prop :=
  ∀ n, P10370528750921741733.a n = A250739 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10370528750921741733.correct : P10370528750921741733.Spec := by
  intro n
  simp only [A250739, Nat.add_sub_cancel, A250739.P10370528750921741733.f1, A250739.P10370528750921741733.a, A250739.P17350480367599282162.a, A126646, A126646.P3746310572697910447.a, A304839, A304839.P5482341686792557767.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A250739

/-! ## A250739.P15918111715866813000

`Δ[Δ[A250775(n+1)-A250774(n+1)]]`
-/

namespace A250739.P15918111715866813000
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250775 (n + 1) - A250774 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250739.P15918111715866813000

namespace A250739

/-- `Δ[Δ[A250775(n+1)-A250774(n+1)]]` -/
def P15918111715866813000.Spec : Prop :=
  ∀ n, P15918111715866813000.a n = A250739 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15918111715866813000.correct : P15918111715866813000.Spec := by
  intro n
  simp only [A250739, Nat.add_sub_cancel, A250739.P15918111715866813000.f2, A250739.P15918111715866813000.f1, A250739.P15918111715866813000.a, A250739.P17350480367599282162.a, A250774, A250774.P12307096143092108397.a, A250775, A250775.P14904877870145572157.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250739

/-!
# A250740: Number of (n+1) X (6+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nonincreasing x(i,j)-x(i-1,j) in the j direction.

The programs for A250740, the canonical program `A250740.P12736213861167451840` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250740 has offset 1).

The definition of A250740 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250740.P12736213861167451840

`2^(n+2)+126`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250740

/-- `2^(n+2)+126` -/
def P12736213861167451840.Spec : Prop :=
  ∀ n, (P12736213861167451840.a n : ℤ) = A250740 (n + 1)

theorem P12736213861167451840.correct : P12736213861167451840.Spec := by
  intro n
  simp only [A250740, Nat.add_sub_cancel]

end A250740

/-! ## A250740.P16555762798901129499

`ogf((130-256x)/(1-3x+2x^2))`
-/

namespace A250740.P16555762798901129499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [130, -256] [1, -3, 2] n

end

end A250740.P16555762798901129499

namespace A250740

/-- `ogf((130-256x)/(1-3x+2x^2))` -/
def P16555762798901129499.Spec : Prop :=
  ∀ n, P16555762798901129499.a n = A250740 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16555762798901129499.correct : P16555762798901129499.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250740, Nat.add_sub_cancel, A250740.P16555762798901129499.a, A250740.P12736213861167451840.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250740

/-! ## A250740.P535145853772870222

`3*a(n-1)-2*a(n-2)` with `a(0)=130, a(1)=134`
-/

namespace A250740.P535145853772870222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [130, 134] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A250740.P535145853772870222

namespace A250740

/-- `3*a(n-1)-2*a(n-2)` -/
def P535145853772870222.Spec : Prop :=
  ∀ n, P535145853772870222.a n = A250740 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P535145853772870222.correct : P535145853772870222.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A250740, Nat.add_sub_cancel, A250740.P535145853772870222.a, A250740.P12736213861167451840.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A250740, Nat.add_sub_cancel, A250740.P535145853772870222.a, A250740.P12736213861167451840.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250740

/-! ## A250740.P7188170057663743658

`2*(A126646(n)+64)`
-/

namespace A250740.P7188170057663743658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A126646 n + 64)

end

end A250740.P7188170057663743658

namespace A250740

/-- `2*(A126646(n)+64)` -/
def P7188170057663743658.Spec : Prop :=
  ∀ n, P7188170057663743658.a n = A250740 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7188170057663743658.correct : P7188170057663743658.Spec := by
  intro n
  simp only [A250740, Nat.add_sub_cancel, A250740.P7188170057663743658.a, A250740.P12736213861167451840.a, A126646, A126646.P3746310572697910447.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A250740

/-! ## A250740.P8425182801553881853

`record[A329605(n+3)+126]`
-/

namespace A250740.P8425182801553881853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329605 (n + 3) + 126

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250740.P8425182801553881853

namespace A250740

/-- `record[A329605(n+3)+126]` -/
def P8425182801553881853.Spec : Prop :=
  ∀ n, P8425182801553881853.a n = A250740 (n + 1)

end A250740

/-! ## A250740.P10425397370454631874

`record[A290673(n+3)+127]`
-/

namespace A250740.P10425397370454631874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290673 (n + 3) + 127

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250740.P10425397370454631874

namespace A250740

/-- `record[A290673(n+3)+127]` -/
def P10425397370454631874.Spec : Prop :=
  ∀ n, P10425397370454631874.a n = A250740 (n + 1)

end A250740

/-! ## A250740.P2124372555933247456

`2*(A000079(n+1)+63)`
-/

namespace A250740.P2124372555933247456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000079 (n + 1) + 63)

end

end A250740.P2124372555933247456

namespace A250740

/-- `2*(A000079(n+1)+63)` -/
def P2124372555933247456.Spec : Prop :=
  ∀ n, P2124372555933247456.a n = A250740 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2124372555933247456.correct : P2124372555933247456.Spec := by
  intro n
  simp only [A250740, Nat.add_sub_cancel, A250740.P2124372555933247456.a, A250740.P12736213861167451840.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250740

/-! ## A250740.P5604603888391541098

`2*(A016116(2*(n+1))+63)`
-/

namespace A250740.P5604603888391541098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A016116 (2 * (n + 1)) + 63)

end

end A250740.P5604603888391541098

namespace A250740

/-- `2*(A016116(2*(n+1))+63)` -/
def P5604603888391541098.Spec : Prop :=
  ∀ n, P5604603888391541098.a n = A250740 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5604603888391541098.correct : P5604603888391541098.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250740] [A250740.P5604603888391541098.a, A250740.P12736213861167451840.a] [A016116, A016116.P661627231399665482.a]

end A250740

/-! ## A250740.P1279777066812261433

`record[A095121(A004736(n+1))+128]`
-/

namespace A250740.P1279777066812261433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 (A004736 (n + 1)).toNat + 128

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250740.P1279777066812261433

namespace A250740

/-- `record[A095121(A004736(n+1))+128]` -/
def P1279777066812261433.Spec : Prop :=
  ∀ n, P1279777066812261433.a n = A250740 (n + 1)

end A250740

/-!
# A250741: Number of (n+1) X (7+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nonincreasing x(i,j)-x(i-1,j) in the j direction.

The programs for A250741, the canonical program `A250741.P7840021969578787819` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250741 has offset 1).

The definition of A250741 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250741.P7840021969578787819

`2^(n+2)+254`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250741

/-- `2^(n+2)+254` -/
def P7840021969578787819.Spec : Prop :=
  ∀ n, (P7840021969578787819.a n : ℤ) = A250741 (n + 1)

theorem P7840021969578787819.correct : P7840021969578787819.Spec := by
  intro n
  simp only [A250741, Nat.add_sub_cancel]

end A250741

/-! ## A250741.P10601833527551996836

`ogf((258-512x)/(1-3x+2x^2))`
-/

namespace A250741.P10601833527551996836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [258, -512] [1, -3, 2] n

end

end A250741.P10601833527551996836

namespace A250741

/-- `ogf((258-512x)/(1-3x+2x^2))` -/
def P10601833527551996836.Spec : Prop :=
  ∀ n, P10601833527551996836.a n = A250741 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10601833527551996836.correct : P10601833527551996836.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250741, Nat.add_sub_cancel, A250741.P10601833527551996836.a, A250741.P7840021969578787819.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250741

/-! ## A250741.P13937089339438966944

`3*a(n-1)-2*a(n-2)` with `a(0)=258, a(1)=262`
-/

namespace A250741.P13937089339438966944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [258, 262] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A250741.P13937089339438966944

namespace A250741

/-- `3*a(n-1)-2*a(n-2)` -/
def P13937089339438966944.Spec : Prop :=
  ∀ n, P13937089339438966944.a n = A250741 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P13937089339438966944.correct : P13937089339438966944.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A250741, Nat.add_sub_cancel, A250741.P13937089339438966944.a, A250741.P7840021969578787819.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A250741, Nat.add_sub_cancel, A250741.P13937089339438966944.a, A250741.P7840021969578787819.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250741

/-! ## A250741.P14199855768618921066

`or(2, 4*∑[2*a(n-1)])` with `a(0)=64, a(1)=1`
-/

namespace A250741.P14199855768618921066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [64, 1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (4 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A250741.P14199855768618921066

namespace A250741

/-- `or(2, 4*∑[2*a(n-1)])` -/
def P14199855768618921066.Spec : Prop :=
  ∀ n, (P14199855768618921066.a n : ℤ) = A250741 (n + 1)

end A250741

/-! ## A250741.P11201110509180283447

`2*(A126646(n)+128)`
-/

namespace A250741.P11201110509180283447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A126646 n + 128)

end

end A250741.P11201110509180283447

namespace A250741

/-- `2*(A126646(n)+128)` -/
def P11201110509180283447.Spec : Prop :=
  ∀ n, P11201110509180283447.a n = A250741 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11201110509180283447.correct : P11201110509180283447.Spec := by
  intro n
  simp only [A250741, Nat.add_sub_cancel, A250741.P11201110509180283447.a, A250741.P7840021969578787819.a, A126646, A126646.P3746310572697910447.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A250741

/-! ## A250741.P14654914703170733857

`record[A290673(n+3)+255]`
-/

namespace A250741.P14654914703170733857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290673 (n + 3) + 255

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250741.P14654914703170733857

namespace A250741

/-- `record[A290673(n+3)+255]` -/
def P14654914703170733857.Spec : Prop :=
  ∀ n, P14654914703170733857.a n = A250741 (n + 1)

end A250741

/-! ## A250741.P6712017345345020258

`xor(1, A016116(2*(n+2))+255)`
-/

namespace A250741.P6712017345345020258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A016116 (2 * (n + 2)) + 255)

end

end A250741.P6712017345345020258

namespace A250741

/-- `xor(1, A016116(2*(n+2))+255)` -/
def P6712017345345020258.Spec : Prop :=
  ∀ n, P6712017345345020258.a n = A250741 (n + 1)

end A250741

/-! ## A250741.P11937010776478884488

`∑[(2-A000038(n))*a(n-1)]` with `a(0)=258, a(1)=4`
-/

namespace A250741.P11937010776478884488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [258, 4] fun n f1 =>
  (2 - A000038 n) * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250741.P11937010776478884488

namespace A250741

/-- `∑[(2-A000038(n))*a(n-1)]` -/
def P11937010776478884488.Spec : Prop :=
  ∀ n, P11937010776478884488.a n = A250741 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11937010776478884488.correct : P11937010776478884488.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250741] [A250741.P11937010776478884488.f1, A250741.P11937010776478884488.a, A250741.P7840021969578787819.a] [A000038, A000038.P13734959004655594922.a, A000007, A000007.P6599383543502402472.a]

end A250741

/-! ## A250741.P5760652512780923624

`record[A252754(2*n+5)+254]`
-/

namespace A250741.P5760652512780923624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252754 (2 * n + 5) + 254

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250741.P5760652512780923624

namespace A250741

/-- `record[A252754(2*n+5)+254]` -/
def P5760652512780923624.Spec : Prop :=
  ∀ n, P5760652512780923624.a n = A250741 (n + 1)

end A250741

/-!
# A250742: T(n,k) = Number of (n+1) X (k+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nonincreasing x(i,j)-x(i-1,j) in the j direction.

The programs for A250742, the canonical program `A250742.P4896605027334177933` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250742 has offset 1).

The definition of A250742 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1450 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250742.P9675885309375737486

`2^(col(n)+2)+2^(row(n)-col(n)+2)-2`
-/

namespace A250742.P9675885309375737486
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ (SequenceMachineLib.triCol n + 2) : ℚ) + (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 2 : ℤ) - 2

end

end A250742.P9675885309375737486

namespace A250742

/-- `2^(col(n)+2)+2^(row(n)-col(n)+2)-2` -/
def P9675885309375737486.Spec : Prop :=
  ∀ n, P9675885309375737486.a n = (A250742 (n + 1) : ℚ)

end A250742

/-! ## A250742.P4896605027334177933

`2*T(n-1,k)+2*T(n-1,k-1)-4*T(n-2,k-1)-2` with `a(0)=6`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250742

/-- `2*T(n-1,k)+2*T(n-1,k-1)-4*T(n-2,k-1)-2` -/
def P4896605027334177933.Spec : Prop :=
  ∀ n, P4896605027334177933.a n = A250742 (n + 1)

theorem P4896605027334177933.correct : P4896605027334177933.Spec := by
  intro n
  simp only [A250742, Nat.add_sub_cancel]

end A250742

/-! ## A250742.P4761126322035157508

`2+4*A131816(n)`
-/

namespace A250742.P4761126322035157508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + 4 * A131816 n

end

end A250742.P4761126322035157508

namespace A250742

/-- `2+4*A131816(n)` -/
def P4761126322035157508.Spec : Prop :=
  ∀ n, P4761126322035157508.a n = A250742 (n + 1)

end A250742

/-! ## A250742.P1730206583694333243

`4*A271709(n)-2`
-/

namespace A250742.P1730206583694333243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A271709 n - 2

end

end A250742.P1730206583694333243

namespace A250742

/-- `4*A271709(n)-2` -/
def P1730206583694333243.Spec : Prop :=
  ∀ n, P1730206583694333243.a n = A250742 (n + 1)

end A250742

/-! ## A250742.P13248678237986696536

`lcm(2, A271709(n)+A131816(n))`
-/

namespace A250742.P13248678237986696536
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A271709 n + A131816 n)

end

end A250742.P13248678237986696536

namespace A250742

/-- `lcm(2, A271709(n)+A131816(n))` -/
def P13248678237986696536.Spec : Prop :=
  ∀ n, (P13248678237986696536.a n : ℤ) = A250742 (n + 1)

end A250742

/-! ## A250742.P16842552345618977342

`A126646(A002260(n+1))+A126646(A004736(n+1))`
-/

namespace A250742.P16842552345618977342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 (A002260 (n + 1)).toNat + A126646 (A004736 (n + 1)).toNat

end

end A250742.P16842552345618977342

namespace A250742

/-- `A126646(A002260(n+1))+A126646(A004736(n+1))` -/
def P16842552345618977342.Spec : Prop :=
  ∀ n, P16842552345618977342.a n = A250742 (n + 1)

end A250742

/-! ## A250742.P11514254083934789176

`A130330(A007401(n+1))+A126646(A002260(n+1))`
-/

namespace A250742.P11514254083934789176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130330 (A007401 (n + 1)).toNat + A126646 (A002260 (n + 1)).toNat

end

end A250742.P11514254083934789176

namespace A250742

/-- `A130330(A007401(n+1))+A126646(A002260(n+1))` -/
def P11514254083934789176.Spec : Prop :=
  ∀ n, P11514254083934789176.a n = A250742 (n + 1)

end A250742

/-! ## A250742.P10422415429979292902

`4*A350770(n+1)+6`
-/

namespace A250742.P10422415429979292902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A350770 (n + 1) + 6

end

end A250742.P10422415429979292902

namespace A250742

/-- `4*A350770(n+1)+6` -/
def P10422415429979292902.Spec : Prop :=
  ∀ n, P10422415429979292902.a n = A250742 (n + 1)

end A250742

/-! ## A250742.P1988143809060407406

`A016825(A131816(n))`
-/

namespace A250742.P1988143809060407406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 (A131816 n).toNat

end

end A250742.P1988143809060407406

namespace A250742

/-- `A016825(A131816(n))` -/
def P1988143809060407406.Spec : Prop :=
  ∀ n, P1988143809060407406.a n = A250742 (n + 1)

end A250742

/-! ## A250742.P4741498992233458385

`A113127(A271709(n))`
-/

namespace A250742.P4741498992233458385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113127 (A271709 n).toNat

end

end A250742.P4741498992233458385

namespace A250742

/-- `A113127(A271709(n))` -/
def P4741498992233458385.Spec : Prop :=
  ∀ n, P4741498992233458385.a n = A250742 (n + 1)

end A250742

/-! ## A250742.P18131370900134769227

`A130824(A131816(n)+1)`
-/

namespace A250742.P18131370900134769227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130824 (A131816 n + 1).toNat

end

end A250742.P18131370900134769227

namespace A250742

/-- `A130824(A131816(n)+1)` -/
def P18131370900134769227.Spec : Prop :=
  ∀ n, P18131370900134769227.a n = A250742 (n + 1)

end A250742

/-! ## A250742.P4884738668188755069

`A111284(A131816(n)+2)`
-/

namespace A250742.P4884738668188755069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111284 (A131816 n + 2).toNat

end

end A250742.P4884738668188755069

namespace A250742

/-- `A111284(A131816(n)+2)` -/
def P4884738668188755069.Spec : Prop :=
  ∀ n, P4884738668188755069.a n = A250742 (n + 1)

end A250742

/-! ## A250742.P4121335849876671618

`A271709(n)+A016777(A271709(n)-1)`
-/

namespace A250742.P4121335849876671618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271709 n + A016777 (A271709 n - 1).toNat

end

end A250742.P4121335849876671618

namespace A250742

/-- `A271709(n)+A016777(A271709(n)-1)` -/
def P4121335849876671618.Spec : Prop :=
  ∀ n, P4121335849876671618.a n = A250742 (n + 1)

end A250742

/-!
# A250743: Numerator of the harmonic mean of the first n positive Fibonacci numbers.

The programs for A250743, there is no canonical definition to state claims against.
-/

/-! ## A250743.P9589873785968790265

`A110657(Δ[∏[A102730(n)]])`
-/

namespace A250743.P9589873785968790265
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102730 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110657 (f1 (n + 1) - f1 n).toNat

end

end A250743.P9589873785968790265

/-! ## A250743.P14229058896604143963

`A007947(A001142(n))*A383808(n)`
-/

namespace A250743.P14229058896604143963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A001142 n).toNat * A383808 n

end

end A250743.P14229058896604143963

/-!
# A250744: Denominator of the harmonic mean of the first n positive Fibonacci numbers.

The programs for A250744, there is no canonical definition to state claims against.
-/

/-! ## A250744.P9910103451310263171

`lcm(n+1, A059248(n+1))/(n+1)`
-/

namespace A250744.P9910103451310263171
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 1 : ℤ) (A059248 (n + 1)) : ℚ) / (n + 1 : ℚ)

end

end A250744.P9910103451310263171

/-! ## A250744.P5853325588889915321

`A059248(n+1)/gcd(A059247(n+1), A059248(n+1))`
-/

namespace A250744.P5853325588889915321
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059248 (n + 1) : ℚ) / (Int.gcd (A059247 (n + 1)) (A059248 (n + 1)) : ℚ)

end

end A250744.P5853325588889915321

/-! ## A250744.P15052327825105297745

`A000265(∏{p}[A059248(n+1), #])`
-/

namespace A250744.P15052327825105297745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059248 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A250744.P15052327825105297745

/-! ## A250744.P5085630409918268402

`∏{p}[A059248(n+1), A026741(#)]`
-/

namespace A250744.P5085630409918268402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059248 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A026741 p

end

end A250744.P5085630409918268402

/-!
# A250746: Start with a(0) = 0; then a(n) = smallest number > a(n-1) such that a(n) divides concat(a(n), a(n-1), ..., a(0)).

The programs for A250746, there is no canonical definition to state claims against.
-/

/-! ## A250746.P6491776826736101262

`eq[A247505(n), A323846(A058933(n+1))]`
-/

namespace A250746.P6491776826736101262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247505 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323846 (A058933 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A250746.P6491776826736101262

/-! ## A250746.P16706093542879766970

`eq[A126168(A096858(n+5)), A156144(2*n+5)]`
-/

namespace A250746.P16706093542879766970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126168 (A096858 (n + 5)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156144 (2 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A250746.P16706093542879766970

/-! ## A250746.P14735679818360918430

`eq[A302242(2*n+5), A397179(A064989(2*n+3))]`
-/

namespace A250746.P14735679818360918430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302242 (2 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397179 (A064989 (2 * n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A250746.P14735679818360918430

/-!
# A250748: Number of (n+1)X(n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250748, there is no canonical definition to state claims against.
-/

/-! ## A250748.P1511269942798267215

`A250755(∑[4*n]+1)`
-/

namespace A250748.P1511269942798267215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250755 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250748.P1511269942798267215

/-! ## A250748.P17140270365640335448

`record[A250755(Δ[A235355(n)])]`
-/

namespace A250748.P17140270365640335448
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250755 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250748.P17140270365640335448

/-! ## A250748.P18389981159504625448

`record[A250755(A178218(n+1))]`
-/

namespace A250748.P18389981159504625448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250755 (A178218 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250748.P18389981159504625448

/-!
# A250749: Number of (n+1) X (2+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250749, the canonical program `A250749.P8795832410189814382` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250749 has offset 1).

The definition of A250749 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 206 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250749.P6206451268015329115

`ogf((72-195x+126x^2)/(1-6x+11x^2-6x^3))`
-/

namespace A250749.P6206451268015329115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [72, -195, 126] [1, -6, 11, -6] n

end

end A250749.P6206451268015329115

namespace A250749

/-- `ogf((72-195x+126x^2)/(1-6x+11x^2-6x^3))` -/
def P6206451268015329115.Spec : Prop :=
  ∀ n, P6206451268015329115.a n = A250749 (n + 1)

end A250749

/-! ## A250749.P9100285704135790981

`(63*3^(n+1)-24*2^(n+1)+3)/2`
-/

namespace A250749.P9100285704135790981
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((63 * 3 ^ (n + 1) : ℤ) - (24 * 2 ^ (n + 1) : ℤ) + 3 : ℚ) / 2

end

end A250749.P9100285704135790981

namespace A250749

/-- `(63*3^(n+1)-24*2^(n+1)+3)/2` -/
def P9100285704135790981.Spec : Prop :=
  ∀ n, P9100285704135790981.a n = (A250749 (n + 1) : ℚ)

end A250749

/-! ## A250749.P3595182213224234341

`6*a(n-1)-11*a(n-2)+6*a(n-3)` with `a(0)=72, a(1)=237, a(2)=756`
-/

namespace A250749.P3595182213224234341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [72, 237, 756] fun n a =>
  6 * a (n - 1) - 11 * a (n - 2) + 6 * a (n - 3)

end

end A250749.P3595182213224234341

namespace A250749

/-- `6*a(n-1)-11*a(n-2)+6*a(n-3)` -/
def P3595182213224234341.Spec : Prop :=
  ∀ n, P3595182213224234341.a n = A250749 (n + 1)

end A250749

/-! ## A250749.P8795832410189814382

`A122695(n+5)+1`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A250749

/-- `A122695(n+5)+1` -/
def P8795832410189814382.Spec : Prop :=
  ∀ n, P8795832410189814382.a n = A250749 (n + 1)

theorem P8795832410189814382.correct : P8795832410189814382.Spec := by
  intro n
  simp only [A250749, Nat.add_sub_cancel]

end A250749

/-! ## A250749.P13835460464444659518

`A199109(3+n)-A052940(n+3)`
-/

namespace A250749.P13835460464444659518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199109 (3 + n) - A052940 (n + 3)

end

end A250749.P13835460464444659518

namespace A250749

/-- `A199109(3+n)-A052940(n+3)` -/
def P13835460464444659518.Spec : Prop :=
  ∀ n, P13835460464444659518.a n = A250749 (n + 1)

end A250749

/-! ## A250749.P3756611808875093220

`Δ[A108765(n+3)-A050488(n+3)]`
-/

namespace A250749.P3756611808875093220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108765 (n + 3) - A050488 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250749.P3756611808875093220

namespace A250749

/-- `Δ[A108765(n+3)-A050488(n+3)]` -/
def P3756611808875093220.Spec : Prop :=
  ∀ n, P3756611808875093220.a n = A250749 (n + 1)

end A250749

/-! ## A250749.P17733904992541731848

`A002783(n+3)+A002783(n+3)-A000392(n+4)`
-/

namespace A250749.P17733904992541731848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002783 (n + 3) + (A002783 (n + 3) - A000392 (n + 4))

end

end A250749.P17733904992541731848

namespace A250749

/-- `A002783(n+3)+A002783(n+3)-A000392(n+4)` -/
def P17733904992541731848.Spec : Prop :=
  ∀ n, P17733904992541731848.a n = A250749 (n + 1)

end A250749

/-! ## A250749.P6247732210910502529

`A000051(n+3)+A000392(n+6)-A000244(n+3)`
-/

namespace A250749.P6247732210910502529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (n + 3) + (A000392 (n + 6) - A000244 (n + 3))

end

end A250749.P6247732210910502529

namespace A250749

/-- `A000051(n+3)+A000392(n+6)-A000244(n+3)` -/
def P6247732210910502529.Spec : Prop :=
  ∀ n, P6247732210910502529.a n = A250749 (n + 1)

end A250749

/-! ## A250749.P12653572400011173598

`A000244(n+4)+A000392(n+4)-A000225(n+4)`
-/

namespace A250749.P12653572400011173598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (n + 4) + (A000392 (n + 4) - A000225 (n + 4))

end

end A250749.P12653572400011173598

namespace A250749

/-- `A000244(n+4)+A000392(n+4)-A000225(n+4)` -/
def P12653572400011173598.Spec : Prop :=
  ∀ n, P12653572400011173598.a n = A250749 (n + 1)

end A250749

/-! ## A250749.P1588875567539572838

`A000392(n+4)+A007051(n+4)+A000392(n+5)`
-/

namespace A250749.P1588875567539572838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000392 (n + 4) + (A007051 (n + 4) + A000392 (n + 5))

end

end A250749.P1588875567539572838

namespace A250749

/-- `A000392(n+4)+A007051(n+4)+A000392(n+5)` -/
def P1588875567539572838.Spec : Prop :=
  ∀ n, P1588875567539572838.a n = A250749 (n + 1)

end A250749

/-!
# A250750: Number of (n+1) X (3+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250750, the canonical program `A250750.P5781967349436499343` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250750 has offset 1).

The definition of A250750 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 205 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250750.P17626354888253879501

`ogf((129-351x+234x^2)/(1-6x+11x^2-6x^3))`
-/

namespace A250750.P17626354888253879501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [129, -351, 234] [1, -6, 11, -6] n

end

end A250750.P17626354888253879501

namespace A250750

/-- `ogf((129-351x+234x^2)/(1-6x+11x^2-6x^3))` -/
def P17626354888253879501.Spec : Prop :=
  ∀ n, P17626354888253879501.a n = A250750 (n + 1)

end A250750

/-! ## A250750.P5781967349436499343

`(114*3^(n+1)-48*2^(n+1)+12)/2`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250750

/-- `(114*3^(n+1)-48*2^(n+1)+12)/2` -/
def P5781967349436499343.Spec : Prop :=
  ∀ n, P5781967349436499343.a n = (A250750 (n + 1) : ℚ)

end A250750

/-! ## A250750.P17595131404532015018

`A250754(n+1)%(A250751(n+1)-A250753(n+1))`
-/

namespace A250750.P17595131404532015018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A250754 (n + 1)) (A250751 (n + 1) - A250753 (n + 1))

end

end A250750.P17595131404532015018

namespace A250750

/-- `A250754(n+1)%(A250751(n+1)-A250753(n+1))` -/
def P17595131404532015018.Spec : Prop :=
  ∀ n, P17595131404532015018.a n = A250750 (n + 1)

end A250750

/-! ## A250750.P1692615869076695054

`A250755(∑[3+n]+1)`
-/

namespace A250750.P1692615869076695054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250755 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250750.P1692615869076695054

namespace A250750

/-- `A250755(∑[3+n]+1)` -/
def P1692615869076695054.Spec : Prop :=
  ∀ n, P1692615869076695054.a n = A250750 (n + 1)

end A250750

/-! ## A250750.P7970188273794567445

`record[A250755(A198464(n+1))]`
-/

namespace A250750.P7970188273794567445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250755 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250750.P7970188273794567445

namespace A250750

/-- `record[A250755(A198464(n+1))]` -/
def P7970188273794567445.Spec : Prop :=
  ∀ n, P7970188273794567445.a n = A250750 (n + 1)

end A250750

/-!
# A250751: Number of (n+1) X (4+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250751, the canonical program `A250751.P8916526449828887815` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250751 has offset 1).

The definition of A250751 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 205 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250751.P11118995008658394071

`ogf((203-555x+378x^2)/(1-6x+11x^2-6x^3))`
-/

namespace A250751.P11118995008658394071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [203, -555, 378] [1, -6, 11, -6] n

end

end A250751.P11118995008658394071

namespace A250751

/-- `ogf((203-555x+378x^2)/(1-6x+11x^2-6x^3))` -/
def P11118995008658394071.Spec : Prop :=
  ∀ n, P11118995008658394071.a n = A250751 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P11118995008658394071.correct : P11118995008658394071.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250751, Nat.add_sub_cancel, A250751.P11118995008658394071.a, A250751.P8916526449828887815.a, A056182, A056182.P12278696812602532658.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [203, -555, 378] [1, -6, 11, -6] [1] [1, -6, 11, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A250751

/-! ## A250751.P626832652160132310

`(180*3^(n+1)-80*2^(n+1)+26)/2`
-/

namespace A250751.P626832652160132310
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((180 * 3 ^ (n + 1) : ℤ) - (80 * 2 ^ (n + 1) : ℤ) + 26 : ℚ) / 2

end

end A250751.P626832652160132310

namespace A250751

/-- `(180*3^(n+1)-80*2^(n+1)+26)/2` -/
def P626832652160132310.Spec : Prop :=
  ∀ n, P626832652160132310.a n = (A250751 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P626832652160132310.correct : P626832652160132310.Spec := by
  intro n
  simp only [A250751, Nat.add_sub_cancel, A250751.P626832652160132310.a, A250751.P8916526449828887815.a, A056182, A056182.P12278696812602532658.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A250751

/-! ## A250751.P8916526449828887815

`5*A056182(n+3)+13`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A250751

/-- `5*A056182(n+3)+13` -/
def P8916526449828887815.Spec : Prop :=
  ∀ n, P8916526449828887815.a n = A250751 (n + 1)

theorem P8916526449828887815.correct : P8916526449828887815.Spec := by
  intro n
  simp only [A250751, Nat.add_sub_cancel]

end A250751

/-! ## A250751.P9311691381173843744

`10*(A001047(3+n)+1)+3`
-/

namespace A250751.P9311691381173843744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * (A001047 (3 + n) + 1) + 3

end

end A250751.P9311691381173843744

namespace A250751

/-- `10*(A001047(3+n)+1)+3` -/
def P9311691381173843744.Spec : Prop :=
  ∀ n, P9311691381173843744.a n = A250751 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9311691381173843744.correct : P9311691381173843744.Spec := by
  intro n
  simp only [A250751, Nat.add_sub_cancel, A250751.P9311691381173843744.a, A250751.P8916526449828887815.a, A001047, A001047.P13659031121335709313.a, A056182, A056182.P12278696812602532658.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250751

/-! ## A250751.P3456965025033681851

`A250755(∑[n+4]+3)`
-/

namespace A250751.P3456965025033681851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250755 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A250751.P3456965025033681851

namespace A250751

/-- `A250755(∑[n+4]+3)` -/
def P3456965025033681851.Spec : Prop :=
  ∀ n, P3456965025033681851.a n = A250751 (n + 1)

end A250751

/-!
# A250752: Number of (n+1) X (5+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250752, the canonical program `A250752.P12853245527406702776` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250752 has offset 1).

The definition of A250752 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 204 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250752.P8335916432746818799

`ogf((294-807x+558x^2)/(1-6x+11x^2-6x^3))`
-/

namespace A250752.P8335916432746818799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [294, -807, 558] [1, -6, 11, -6] n

end

end A250752.P8335916432746818799

namespace A250752

/-- `ogf((294-807x+558x^2)/(1-6x+11x^2-6x^3))` -/
def P8335916432746818799.Spec : Prop :=
  ∀ n, P8335916432746818799.a n = A250752 (n + 1)

end A250752

/-! ## A250752.P12853245527406702776

`(261*3^(n+1)-120*2^(n+1)+45)/2`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250752

/-- `(261*3^(n+1)-120*2^(n+1)+45)/2` -/
def P12853245527406702776.Spec : Prop :=
  ∀ n, P12853245527406702776.a n = (A250752 (n + 1) : ℚ)

end A250752

/-! ## A250752.P12622699609643879560

`A250755(∑[n+5]+6)`
-/

namespace A250752.P12622699609643879560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250755 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A250752.P12622699609643879560

namespace A250752

/-- `A250755(∑[n+5]+6)` -/
def P12622699609643879560.Spec : Prop :=
  ∀ n, P12622699609643879560.a n = A250752 (n + 1)

end A250752

/-!
# A250753: Number of (n+1) X (6+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250753, the canonical program `A250753.P15052760425637825093` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250753 has offset 1).

The definition of A250753 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 204 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250753.P15052760425637825093

`(357*3^(n+1)-168*2^(n+1)+69)/2`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250753

/-- `(357*3^(n+1)-168*2^(n+1)+69)/2` -/
def P15052760425637825093.Spec : Prop :=
  ∀ n, P15052760425637825093.a n = (A250753 (n + 1) : ℚ)

end A250753

/-! ## A250753.P9951886711016844500

`A250755(∑[n+6]+10)`
-/

namespace A250753.P9951886711016844500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250755 (∑ j ∈ Finset.range (n + 1), f1 j + 10)

end

end A250753.P9951886711016844500

namespace A250753

/-- `A250755(∑[n+6]+10)` -/
def P9951886711016844500.Spec : Prop :=
  ∀ n, P9951886711016844500.a n = A250753 (n + 1)

end A250753

/-!
# A250754: Number of (n+1) X (7+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250754, the canonical program `A250754.P5653804530437022732` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250754 has offset 1).

The definition of A250754 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 203 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250754.P5653804530437022732

`(468*3^(n+1)-224*2^(n+1)+98)/2`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250754

/-- `(468*3^(n+1)-224*2^(n+1)+98)/2` -/
def P5653804530437022732.Spec : Prop :=
  ∀ n, P5653804530437022732.a n = (A250754 (n + 1) : ℚ)

end A250754

/-! ## A250754.P9866090730544422275

`A250755(A055999(n+4))`
-/

namespace A250754.P9866090730544422275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250755 (A055999 (n + 4)).toNat

end

end A250754.P9866090730544422275

namespace A250754

/-- `A250755(A055999(n+4))` -/
def P9866090730544422275.Spec : Prop :=
  ∀ n, P9866090730544422275.a n = A250754 (n + 1)

end A250754

/-!
# A250756: Number of (1+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250756, the canonical program `A250756.P6659073414006748716` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250756 has offset 1).

The definition of A250756 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250756.P6659073414006748716

`ogf((32-24x+9x^2)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250756

/-- `ogf((32-24x+9x^2)/(1-3x+3x^2-x^3))` -/
def P6659073414006748716.Spec : Prop :=
  ∀ n, P6659073414006748716.a n = A250756 (n + 1)

theorem P6659073414006748716.correct : P6659073414006748716.Spec := by
  intro n
  simp only [A250756, Nat.add_sub_cancel]

end A250756

/-! ## A250756.P8174367845642607842

`17/2*(n+1)²+29/2*(n+1)+9`
-/

namespace A250756.P8174367845642607842
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (17 : ℚ) / 2 * ((n + 1) ^ 2 : ℚ) + (29 : ℚ) / 2 * (n + 1 : ℚ) + 9

end

end A250756.P8174367845642607842

namespace A250756

/-- `17/2*(n+1)²+29/2*(n+1)+9` -/
def P8174367845642607842.Spec : Prop :=
  ∀ n, P8174367845642607842.a n = (A250756 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8174367845642607842.correct : P8174367845642607842.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250756, Nat.add_sub_cancel, A250756.P8174367845642607842.a, A250756.P6659073414006748716.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250756

/-! ## A250756.P4781754203419513437

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=32, a(1)=72, a(2)=129`
-/

namespace A250756.P4781754203419513437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [32, 72, 129] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A250756.P4781754203419513437

namespace A250756

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P4781754203419513437.Spec : Prop :=
  ∀ n, P4781754203419513437.a n = A250756 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4781754203419513437.correct : P4781754203419513437.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250756, Nat.add_sub_cancel, A250756.P4781754203419513437.a, A250756.P6659073414006748716.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250756

/-! ## A250756.P14585302463217742409

`∑[a(n-1)+17]` with `a(0)=32, a(1)=40`
-/

namespace A250756.P14585302463217742409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [32, 40] fun n f1 =>
  f1 (n - 1) + 17

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250756.P14585302463217742409

namespace A250756

/-- `∑[a(n-1)+17]` -/
def P14585302463217742409.Spec : Prop :=
  ∀ n, (P14585302463217742409.a n : ℤ) = A250756 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14585302463217742409.correct : P14585302463217742409.Spec := by
  sequence_tactic Tactics.keepers_merged [A250756] [A250756.P14585302463217742409.f1, A250756.P14585302463217742409.a, A250756.P6659073414006748716.a] []

end A250756

/-! ## A250756.P11276202863060912596

`Δ[A103145(n)+A102860(n+2)]`
-/

namespace A250756.P11276202863060912596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103145 n + A102860 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250756.P11276202863060912596

namespace A250756

/-- `Δ[A103145(n)+A102860(n+2)]` -/
def P11276202863060912596.Spec : Prop :=
  ∀ n, P11276202863060912596.a n = A250756 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P11276202863060912596.correct : P11276202863060912596.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250756, Nat.add_sub_cancel, A250756.P11276202863060912596.f1, A250756.P11276202863060912596.a, A250756.P6659073414006748716.a, A102860, A102860.P9705750326719857205.a, A103145, A103145.P16075610415504686204.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [32, -24, 9] [1, -3, 3, -1] [1, -4, 6, -4, 1] [1, -7, 21, -35, 35, -21, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega, show m + 10 - 2 = m + 8 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A250756

/-! ## A250756.P3592288963819003840

`Δ[A092185(n)+A005898(n+1)]`
-/

namespace A250756.P3592288963819003840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092185 n + A005898 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250756.P3592288963819003840

namespace A250756

/-- `Δ[A092185(n)+A005898(n+1)]` -/
def P3592288963819003840.Spec : Prop :=
  ∀ n, P3592288963819003840.a n = A250756 (n + 1)

end A250756

/-! ## A250756.P3119440077421761008

`Δ[A051662(n+1)+A050509(n)]`
-/

namespace A250756.P3119440077421761008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051662 (n + 1) + A050509 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250756.P3119440077421761008

namespace A250756

/-- `Δ[A051662(n+1)+A050509(n)]` -/
def P3119440077421761008.Spec : Prop :=
  ∀ n, P3119440077421761008.a n = A250756 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P3119440077421761008.correct : P3119440077421761008.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250756, Nat.add_sub_cancel, A250756.P3119440077421761008.f1, A250756.P3119440077421761008.a, A250756.P6659073414006748716.a, A050509, A050509.P15381801912782848536.a, A051662, A051662.P16896404761024474517.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [32, -24, 9] [1, -3, 3, -1] [1, -4, 6, -4, 1] [1, -7, 21, -35, 35, -21, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 5, 2] [1, -4, 6, -4, 1] [1, -3, 3, -1] [1, -7, 21, -35, 35, -21, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 5, 2] [1, -4, 6, -4, 1] [1, -3, 3, -1] [1, -7, 21, -35, 35, -21, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A250756

/-!
# A250757: Number of (2+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250757, the canonical program `A250757.P17124313586648198409` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250757 has offset 1).

The definition of A250757 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250757.P90230435192874354

`ogf((105-78x+27x^2)/(1-3x+3x^2-x^3))`
-/

namespace A250757.P90230435192874354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [105, -78, 27] [1, -3, 3, -1] n

end

end A250757.P90230435192874354

namespace A250757

/-- `ogf((105-78x+27x^2)/(1-3x+3x^2-x^3))` -/
def P90230435192874354.Spec : Prop :=
  ∀ n, P90230435192874354.a n = A250757 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P90230435192874354.correct : P90230435192874354.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250757, Nat.add_sub_cancel, A250757.P90230435192874354.a, A250757.P17124313586648198409.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250757

/-! ## A250757.P6863477956517073678

`27*(n+1)²+51*(n+1)+27`
-/

namespace A250757.P6863477956517073678
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  27 * (n + 1) ^ 2 + 51 * (n + 1) + 27

end

end A250757.P6863477956517073678

namespace A250757

/-- `27*(n+1)²+51*(n+1)+27` -/
def P6863477956517073678.Spec : Prop :=
  ∀ n, (P6863477956517073678.a n : ℤ) = A250757 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P6863477956517073678.correct : P6863477956517073678.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A250757, Nat.add_sub_cancel, A250757.P6863477956517073678.a, A250757.P17124313586648198409.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A250757, Nat.add_sub_cancel, A250757.P6863477956517073678.a, A250757.P17124313586648198409.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250757

/-! ## A250757.P17124313586648198409

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=105, a(1)=237, a(2)=423`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250757

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P17124313586648198409.Spec : Prop :=
  ∀ n, P17124313586648198409.a n = A250757 (n + 1)

theorem P17124313586648198409.correct : P17124313586648198409.Spec := by
  intro n
  simp only [A250757, Nat.add_sub_cancel]

end A250757

/-! ## A250757.P2721150520397522264

`Δ[((n+2)²+1)*3*A016777(n)]`
-/

namespace A250757.P2721150520397522264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 2 + 1 : ℤ) * (3 * A016777 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250757.P2721150520397522264

namespace A250757

/-- `Δ[((n+2)²+1)*3*A016777(n)]` -/
def P2721150520397522264.Spec : Prop :=
  ∀ n, P2721150520397522264.a n = A250757 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P2721150520397522264.correct : P2721150520397522264.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A250757, Nat.add_sub_cancel, A250757.P2721150520397522264.f1, A250757.P2721150520397522264.a, A250757.P17124313586648198409.a, A016777, A016777.P9931792138852554157.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A250757, Nat.add_sub_cancel, A250757.P2721150520397522264.f1, A250757.P2721150520397522264.a, A250757.P17124313586648198409.a, A016777, A016777.P9931792138852554157.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A250757

/-! ## A250757.P8812694849993707634

`Δ[A003215(n+1)*A016777(n+1)]`
-/

namespace A250757.P8812694849993707634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003215 (n + 1) * A016777 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250757.P8812694849993707634

namespace A250757

/-- `Δ[A003215(n+1)*A016777(n+1)]` -/
def P8812694849993707634.Spec : Prop :=
  ∀ n, P8812694849993707634.a n = A250757 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P8812694849993707634.correct : P8812694849993707634.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A250757, Nat.add_sub_cancel, A250757.P8812694849993707634.f1, A250757.P8812694849993707634.a, A250757.P17124313586648198409.a, A003215, A003215.P5851317289441473820.a, A016777, A016777.P9931792138852554157.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A250757, Nat.add_sub_cancel, A250757.P8812694849993707634.f1, A250757.P8812694849993707634.a, A250757.P17124313586648198409.a, A003215, A003215.P5851317289441473820.a, A016777, A016777.P9931792138852554157.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A250757

/-! ## A250757.P3311327005509752187

`Δ[3*A226450(n+2)]`
-/

namespace A250757.P3311327005509752187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A226450 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250757.P3311327005509752187

namespace A250757

/-- `Δ[3*A226450(n+2)]` -/
def P3311327005509752187.Spec : Prop :=
  ∀ n, P3311327005509752187.a n = A250757 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P3311327005509752187.correct : P3311327005509752187.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A250757, Nat.add_sub_cancel, A250757.P3311327005509752187.f1, A250757.P3311327005509752187.a, A250757.P17124313586648198409.a, A226450, A226450.P15708609786639552732.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A250757, Nat.add_sub_cancel, A250757.P3311327005509752187.f1, A250757.P3311327005509752187.a, A250757.P17124313586648198409.a, A226450, A226450.P15708609786639552732.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A250757

/-! ## A250757.P14437537158727086354

`Δ[3*(n+1)*A056105(n+2)]`
-/

namespace A250757.P14437537158727086354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * (n + 1) : ℤ) * A056105 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250757.P14437537158727086354

namespace A250757

/-- `Δ[3*(n+1)*A056105(n+2)]` -/
def P14437537158727086354.Spec : Prop :=
  ∀ n, P14437537158727086354.a n = A250757 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P14437537158727086354.correct : P14437537158727086354.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A250757, Nat.add_sub_cancel, A250757.P14437537158727086354.f1, A250757.P14437537158727086354.a, A250757.P17124313586648198409.a, A056105, A056105.P6848475420530033714.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A250757, Nat.add_sub_cancel, A250757.P14437537158727086354.f1, A250757.P14437537158727086354.a, A250757.P17124313586648198409.a, A056105, A056105.P6848475420530033714.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A250757

/-! ## A250757.P2116381992632022165

`Δ[Δ[A001318(2*n+1)]*A003215(n+1)]`
-/

namespace A250757.P2116381992632022165
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * A003215 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250757.P2116381992632022165

namespace A250757

/-- `Δ[Δ[A001318(2*n+1)]*A003215(n+1)]` -/
def P2116381992632022165.Spec : Prop :=
  ∀ n, P2116381992632022165.a n = A250757 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2116381992632022165.correct : P2116381992632022165.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250757] [A250757.P2116381992632022165.f2, A250757.P2116381992632022165.f1, A250757.P2116381992632022165.a, A250757.P17124313586648198409.a] [A001318, A001318.P1703379608458692801.a, A003215, A003215.P5851317289441473820.a]

end A250757

/-! ## A250757.P176087780656267741

`Δ[A192736(3*n+4)]`
-/

namespace A250757.P176087780656267741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192736 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250757.P176087780656267741

namespace A250757

/-- `Δ[A192736(3*n+4)]` -/
def P176087780656267741.Spec : Prop :=
  ∀ n, P176087780656267741.a n = A250757 (n + 1)

end A250757

/-!
# A250758: Number of (3+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250758, the canonical program `A250758.P1813629752524972964` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250758 has offset 1).

The definition of A250758 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250758.P943889307633684226

`ogf((332-240x+81x^2)/(1-3x+3x^2-x^3))`
-/

namespace A250758.P943889307633684226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [332, -240, 81] [1, -3, 3, -1] n

end

end A250758.P943889307633684226

namespace A250758

/-- `ogf((332-240x+81x^2)/(1-3x+3x^2-x^3))` -/
def P943889307633684226.Spec : Prop :=
  ∀ n, P943889307633684226.a n = A250758 (n + 1)

end A250758

/-! ## A250758.P1813629752524972964

`173/2*(n+1)²+329/2*(n+1)+81`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250758

/-- `173/2*(n+1)²+329/2*(n+1)+81` -/
def P1813629752524972964.Spec : Prop :=
  ∀ n, P1813629752524972964.a n = (A250758 (n + 1) : ℚ)

end A250758

/-! ## A250758.P5944384373564285406

`A250755(∑[n+2]+4)`
-/

namespace A250758.P5944384373564285406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250755 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250758.P5944384373564285406

namespace A250758

/-- `A250755(∑[n+2]+4)` -/
def P5944384373564285406.Spec : Prop :=
  ∀ n, P5944384373564285406.a n = A250758 (n + 1)

end A250758

/-!
# A250759: Number of (4+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250759, the canonical program `A250759.P15217952855537019018` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250759 has offset 1).

The definition of A250759 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250759.P15217952855537019018

`273*(n+1)²+513*(n+1)+243`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250759

/-- `273*(n+1)²+513*(n+1)+243` -/
def P15217952855537019018.Spec : Prop :=
  ∀ n, (P15217952855537019018.a n : ℤ) = A250759 (n + 1)

theorem P15217952855537019018.correct : P15217952855537019018.Spec := by
  intro n
  simp only [A250759, Nat.add_sub_cancel]

end A250759

/-! ## A250759.P13736844680298792924

`A250755(∑[n+3]+7)`
-/

namespace A250759.P13736844680298792924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250755 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A250759.P13736844680298792924

namespace A250759

/-- `A250755(∑[n+3]+7)` -/
def P13736844680298792924.Spec : Prop :=
  ∀ n, P13736844680298792924.a n = A250759 (n + 1)

end A250759

/-!
# A250760: Number of (5+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250760, there is no canonical definition to state claims against.
-/

/-! ## A250760.P6353577981705055937

`A250755(∑[n+4]+11)`
-/

namespace A250760.P6353577981705055937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250755 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A250760.P6353577981705055937

/-!
# A250761: Number of (6+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250761, there is no canonical definition to state claims against.
-/

/-! ## A250761.P9838491227987610645

`A250755(A166136(n+4))`
-/

namespace A250761.P9838491227987610645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250755 (A166136 (n + 4)).toNat

end

end A250761.P9838491227987610645

/-!
# A250762: Number of (7+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250762, there is no canonical definition to state claims against.
-/

/-! ## A250762.P5788666316583792074

`A250755(∑[n+6]+22)`
-/

namespace A250762.P5788666316583792074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250755 (∑ j ∈ Finset.range (n + 1), f1 j + 22)

end

end A250762.P5788666316583792074

/-!
# A250763: Number of (n+1)X(n+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250763, there is no canonical definition to state claims against.
-/

/-! ## A250763.P12341798385475756888

`A250769(∑[4*n]+1)`
-/

namespace A250763.P12341798385475756888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250769 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250763.P12341798385475756888

/-!
# A250764: Number of (n+1) X (3+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250764, the canonical program `A250764.P13357156074516246930` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250764 has offset 1).

The definition of A250764 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 328 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250764.P12052217835565743472

`ogf((35-78x+41x^2)/(1-4x+5x^2-2x^3))`
-/

namespace A250764.P12052217835565743472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [35, -78, 41] [1, -4, 5, -2] n

end

end A250764.P12052217835565743472

namespace A250764

/-- `ogf((35-78x+41x^2)/(1-4x+5x^2-2x^3))` -/
def P12052217835565743472.Spec : Prop :=
  ∀ n, P12052217835565743472.a n = A250764 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12052217835565743472.correct : P12052217835565743472.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250764, Nat.add_sub_cancel, A250764.P12052217835565743472.a, A250764.P13357156074516246930.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250764

/-! ## A250764.P10411743373665859807

`25*2^n+2*(n+1)+8`
-/

namespace A250764.P10411743373665859807
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  25 * 2 ^ n + 2 * (n + 1) + 8

end

end A250764.P10411743373665859807

namespace A250764

/-- `25*2^n+2*(n+1)+8` -/
def P10411743373665859807.Spec : Prop :=
  ∀ n, (P10411743373665859807.a n : ℤ) = A250764 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P10411743373665859807.correct : P10411743373665859807.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A250764, Nat.add_sub_cancel, A250764.P10411743373665859807.a, A250764.P13357156074516246930.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A250764, Nat.add_sub_cancel, A250764.P10411743373665859807.a, A250764.P13357156074516246930.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250764

/-! ## A250764.P10673160434712343836

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=35, a(1)=62, a(2)=114`
-/

namespace A250764.P10673160434712343836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [35, 62, 114] fun n a =>
  4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)

end

end A250764.P10673160434712343836

namespace A250764

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)` -/
def P10673160434712343836.Spec : Prop :=
  ∀ n, P10673160434712343836.a n = A250764 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10673160434712343836.correct : P10673160434712343836.Spec := by
  sequence_tactic Tactics.keepers_merged [A250764] [A250764.P10673160434712343836.a, A250764.P13357156074516246930.a] []

end A250764

/-! ## A250764.P13357156074516246930

`2*(a(n-1)-(n+3))` with `a(0)=35`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250764

/-- `2*(a(n-1)-(n+3))` -/
def P13357156074516246930.Spec : Prop :=
  ∀ n, P13357156074516246930.a n = A250764 (n + 1)

theorem P13357156074516246930.correct : P13357156074516246930.Spec := by
  intro n
  simp only [A250764, Nat.add_sub_cancel]

end A250764

/-! ## A250764.P9313493018450843225

`2*(a(n-1)-3-n)` with `a(0)=35`
-/

namespace A250764.P9313493018450843225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [35] fun n a =>
  2 * (a (n - 1) - 3 - (n : ℤ))

end

end A250764.P9313493018450843225

namespace A250764

/-- `2*(a(n-1)-3-n)` -/
def P9313493018450843225.Spec : Prop :=
  ∀ n, P9313493018450843225.a n = A250764 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P9313493018450843225.correct : P9313493018450843225.Spec := by
  intro n
  simp only [A250764, Nat.add_sub_cancel, A250764.P9313493018450843225.a, A250764.P13357156074516246930.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A250764

/-! ## A250764.P10718076729116738771

`Δ[A250777(n+1)+A028569(n)]`
-/

namespace A250764.P10718076729116738771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250777 (n + 1) + A028569 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250764.P10718076729116738771

namespace A250764

/-- `Δ[A250777(n+1)+A028569(n)]` -/
def P10718076729116738771.Spec : Prop :=
  ∀ n, P10718076729116738771.a n = A250764 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P10718076729116738771.correct : P10718076729116738771.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A250764, Nat.add_sub_cancel, A250764.P10718076729116738771.f1, A250764.P10718076729116738771.a, A250764.P13357156074516246930.a, A028569, A028569.P13869279125010986353.a, A250777, A250777.P17477242451036941458.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A250764, Nat.add_sub_cancel, A250764.P10718076729116738771.f1, A250764.P10718076729116738771.a, A250764.P13357156074516246930.a, A028569, A028569.P13869279125010986353.a, A250777, A250777.P17477242451036941458.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A250764

/-!
# A250765: Number of (n+1) X (4+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250765, the canonical program `A250765.P12194201720444158958` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250765 has offset 1).

The definition of A250765 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 328 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250765.P4585080357637238529

`ogf((68-158x+80x^2)/(1-4x+5x^2-2x^3))`
-/

namespace A250765.P4585080357637238529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [68, -158, 80] [1, -4, 5, -2] n

end

end A250765.P4585080357637238529

namespace A250765

/-- `ogf((68-158x+80x^2)/(1-4x+5x^2-2x^3))` -/
def P4585080357637238529.Spec : Prop :=
  ∀ n, P4585080357637238529.a n = A250765 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4585080357637238529.correct : P4585080357637238529.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250765, Nat.add_sub_cancel, A250765.P4585080357637238529.a, A250765.P12194201720444158958.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250765

/-! ## A250765.P12194201720444158958

`36*2^n+10*(n+1)+22`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250765

/-- `36*2^n+10*(n+1)+22` -/
def P12194201720444158958.Spec : Prop :=
  ∀ n, (P12194201720444158958.a n : ℤ) = A250765 (n + 1)

theorem P12194201720444158958.correct : P12194201720444158958.Spec := by
  intro n
  simp only [A250765, Nat.add_sub_cancel]

end A250765

/-! ## A250765.P14519865524001504081

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=68, a(1)=114, a(2)=196`
-/

namespace A250765.P14519865524001504081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [68, 114, 196] fun n a =>
  4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)

end

end A250765.P14519865524001504081

namespace A250765

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)` -/
def P14519865524001504081.Spec : Prop :=
  ∀ n, P14519865524001504081.a n = A250765 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P14519865524001504081.correct : P14519865524001504081.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A250765, Nat.add_sub_cancel, A250765.P14519865524001504081.a, A250765.P12194201720444158958.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A250765, Nat.add_sub_cancel, A250765.P14519865524001504081.a, A250765.P12194201720444158958.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250765

/-! ## A250765.P6159605205721139401

`A250769(∑[n]+or(1, 4*n)+6)`
-/

namespace A250765.P6159605205721139401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250769 (∑ j ∈ Finset.range (n + 1), f1 j + Nat.lor 1 (4 * n) + 6)

end

end A250765.P6159605205721139401

namespace A250765

/-- `A250769(∑[n]+or(1, 4*n)+6)` -/
def P6159605205721139401.Spec : Prop :=
  ∀ n, P6159605205721139401.a n = A250765 (n + 1)

end A250765

/-!
# A250766: Number of (n+1) X (5+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250766, the canonical program `A250766.P17093485705429607255` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250766 has offset 1).

The definition of A250766 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 327 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250766.P12530474674724589931

`ogf((133-318x+153x^2)/(1-4x+5x^2-2x^3))`
-/

namespace A250766.P12530474674724589931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [133, -318, 153] [1, -4, 5, -2] n

end

end A250766.P12530474674724589931

namespace A250766

/-- `ogf((133-318x+153x^2)/(1-4x+5x^2-2x^3))` -/
def P12530474674724589931.Spec : Prop :=
  ∀ n, P12530474674724589931.a n = A250766 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12530474674724589931.correct : P12530474674724589931.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250766, Nat.add_sub_cancel, A250766.P12530474674724589931.a, A250766.P17093485705429607255.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250766

/-! ## A250766.P17093485705429607255

`49*2^n+32*(n+1)+52`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250766

/-- `49*2^n+32*(n+1)+52` -/
def P17093485705429607255.Spec : Prop :=
  ∀ n, (P17093485705429607255.a n : ℤ) = A250766 (n + 1)

theorem P17093485705429607255.correct : P17093485705429607255.Spec := by
  intro n
  simp only [A250766, Nat.add_sub_cancel]

end A250766

/-! ## A250766.P16674730647680412731

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=133, a(1)=214, a(2)=344`
-/

namespace A250766.P16674730647680412731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [133, 214, 344] fun n a =>
  4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)

end

end A250766.P16674730647680412731

namespace A250766

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)` -/
def P16674730647680412731.Spec : Prop :=
  ∀ n, P16674730647680412731.a n = A250766 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P16674730647680412731.correct : P16674730647680412731.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A250766, Nat.add_sub_cancel, A250766.P16674730647680412731.a, A250766.P17093485705429607255.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A250766, Nat.add_sub_cancel, A250766.P16674730647680412731.a, A250766.P17093485705429607255.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250766

/-! ## A250766.P16954512903712353467

`A250769(∑[n+5]+6)`
-/

namespace A250766.P16954512903712353467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250769 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A250766.P16954512903712353467

namespace A250766

/-- `A250769(∑[n+5]+6)` -/
def P16954512903712353467.Spec : Prop :=
  ∀ n, P16954512903712353467.a n = A250766 (n + 1)

end A250766

/-!
# A250767: Number of (n+1) X (6+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250767, the canonical program `A250767.P17888380499696649817` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250767 has offset 1).

The definition of A250767 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 327 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250767.P17888380499696649817

`ogf((262-638x+292x^2)/(1-4x+5x^2-2x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250767

/-- `ogf((262-638x+292x^2)/(1-4x+5x^2-2x^3))` -/
def P17888380499696649817.Spec : Prop :=
  ∀ n, P17888380499696649817.a n = A250767 (n + 1)

theorem P17888380499696649817.correct : P17888380499696649817.Spec := by
  intro n
  simp only [A250767, Nat.add_sub_cancel]

end A250767

/-! ## A250767.P7715521530717182210

`64*2^n+84*(n+1)+114`
-/

namespace A250767.P7715521530717182210
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  64 * 2 ^ n + 84 * (n + 1) + 114

end

end A250767.P7715521530717182210

namespace A250767

/-- `64*2^n+84*(n+1)+114` -/
def P7715521530717182210.Spec : Prop :=
  ∀ n, (P7715521530717182210.a n : ℤ) = A250767 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7715521530717182210.correct : P7715521530717182210.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250767, Nat.add_sub_cancel, A250767.P7715521530717182210.a, A250767.P17888380499696649817.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250767

/-! ## A250767.P2393486083102235038

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=262, a(1)=410, a(2)=622`
-/

namespace A250767.P2393486083102235038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [262, 410, 622] fun n a =>
  4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)

end

end A250767.P2393486083102235038

namespace A250767

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)` -/
def P2393486083102235038.Spec : Prop :=
  ∀ n, P2393486083102235038.a n = A250767 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2393486083102235038.correct : P2393486083102235038.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250767, Nat.add_sub_cancel, A250767.P2393486083102235038.a, A250767.P17888380499696649817.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250767

/-! ## A250767.P9039504867121459607

`A250769(A052905(n+3))`
-/

namespace A250767.P9039504867121459607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250769 (A052905 (n + 3)).toNat

end

end A250767.P9039504867121459607

namespace A250767

/-- `A250769(A052905(n+3))` -/
def P9039504867121459607.Spec : Prop :=
  ∀ n, P9039504867121459607.a n = A250767 (n + 1)

end A250767

/-!
# A250768: Number of (n+1) X (7+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250768, the canonical program `A250768.P13792721307174129848` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250768 has offset 1).

The definition of A250768 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250768.P13792721307174129848

`81*2^n+198*(n+1)+240`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250768

/-- `81*2^n+198*(n+1)+240` -/
def P13792721307174129848.Spec : Prop :=
  ∀ n, (P13792721307174129848.a n : ℤ) = A250768 (n + 1)

theorem P13792721307174129848.correct : P13792721307174129848.Spec := by
  intro n
  simp only [A250768, Nat.add_sub_cancel]

end A250768

/-! ## A250768.P12562686258841127079

`A250769(A055999(n+4))`
-/

namespace A250768.P12562686258841127079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250769 (A055999 (n + 4)).toNat

end

end A250768.P12562686258841127079

namespace A250768

/-- `A250769(A055999(n+4))` -/
def P12562686258841127079.Spec : Prop :=
  ∀ n, P12562686258841127079.a n = A250768 (n + 1)

end A250768

/-!
# A250770: Number of (2+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250770, the canonical program `A250770.P4608771336325040219` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250770 has offset 1).

The definition of A250770 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 329 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250770.P4608771336325040219

`ogf((18-38x+16x^2)/(1-4x+5x^2-2x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250770

/-- `ogf((18-38x+16x^2)/(1-4x+5x^2-2x^3))` -/
def P4608771336325040219.Spec : Prop :=
  ∀ n, P4608771336325040219.a n = A250770 (n + 1)

theorem P4608771336325040219.correct : P4608771336325040219.Spec := by
  intro n
  simp only [A250770, Nat.add_sub_cancel]

end A250770

/-! ## A250770.P16587589757222536262

`12*2^n+4*(n+1)+2`
-/

namespace A250770.P16587589757222536262
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * 2 ^ n + 4 * (n + 1) + 2

end

end A250770.P16587589757222536262

namespace A250770

/-- `12*2^n+4*(n+1)+2` -/
def P16587589757222536262.Spec : Prop :=
  ∀ n, (P16587589757222536262.a n : ℤ) = A250770 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16587589757222536262.correct : P16587589757222536262.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250770, Nat.add_sub_cancel, A250770.P16587589757222536262.a, A250770.P4608771336325040219.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250770

/-! ## A250770.P7316163297182749114

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=18, a(1)=34, a(2)=62`
-/

namespace A250770.P7316163297182749114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [18, 34, 62] fun n a =>
  4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)

end

end A250770.P7316163297182749114

namespace A250770

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)` -/
def P7316163297182749114.Spec : Prop :=
  ∀ n, P7316163297182749114.a n = A250770 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7316163297182749114.correct : P7316163297182749114.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250770, Nat.add_sub_cancel, A250770.P7316163297182749114.a, A250770.P4608771336325040219.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250770

/-! ## A250770.P1816739917855559077

`2*(a(n-1)-2*n+1)` with `a(0)=18`
-/

namespace A250770.P1816739917855559077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [18] fun n a =>
  2 * (a (n - 1) - (2 * n : ℤ) + 1)

end

end A250770.P1816739917855559077

namespace A250770

/-- `2*(a(n-1)-2*n+1)` -/
def P1816739917855559077.Spec : Prop :=
  ∀ n, P1816739917855559077.a n = A250770 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1816739917855559077.correct : P1816739917855559077.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250770, Nat.add_sub_cancel, A250770.P1816739917855559077.a, A250770.P4608771336325040219.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250770

/-! ## A250770.P13579891803493533580

`2*(A381790(n+1)+3)`
-/

namespace A250770.P13579891803493533580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A381790 (n + 1) + 3)

end

end A250770.P13579891803493533580

namespace A250770

/-- `2*(A381790(n+1)+3)` -/
def P13579891803493533580.Spec : Prop :=
  ∀ n, P13579891803493533580.a n = A250770 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13579891803493533580.correct : P13579891803493533580.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250770, Nat.add_sub_cancel, A250770.P13579891803493533580.a, A250770.P4608771336325040219.a, A381790, A381790.P16872906337044102897.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [18, -38, 16] [1, -4, 5, -2] [1] [1, -4, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A250770

/-! ## A250770.P16757752524727331660

`2*(∑[A007283(n)+2]+4)`
-/

namespace A250770.P16757752524727331660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250770.P16757752524727331660

namespace A250770

/-- `2*(∑[A007283(n)+2]+4)` -/
def P16757752524727331660.Spec : Prop :=
  ∀ n, P16757752524727331660.a n = A250770 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16757752524727331660.correct : P16757752524727331660.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250770] [A250770.P16757752524727331660.f1, A250770.P16757752524727331660.a, A250770.P4608771336325040219.a] [A007283, A007283.P7218590649391847614.a]

end A250770

/-! ## A250770.P12804834700446703006

`2*(A007283(n+1)+A005408(n+1))`
-/

namespace A250770.P12804834700446703006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A007283 (n + 1) + A005408 (n + 1))

end

end A250770.P12804834700446703006

namespace A250770

/-- `2*(A007283(n+1)+A005408(n+1))` -/
def P12804834700446703006.Spec : Prop :=
  ∀ n, P12804834700446703006.a n = A250770 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12804834700446703006.correct : P12804834700446703006.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250770] [A250770.P12804834700446703006.a, A250770.P4608771336325040219.a] [A005408, A005408.P17437947328870227736.a, A007283, A007283.P7218590649391847614.a]

end A250770

/-!
# A250771: Number of (3+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250771, the canonical program `A250771.P14598735092237578230` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250771 has offset 1).

The definition of A250771 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 329 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250771.P14598735092237578230

`16*2^n+(n+1)²+11*(n+1)+8`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250771

/-- `16*2^n+(n+1)²+11*(n+1)+8` -/
def P14598735092237578230.Spec : Prop :=
  ∀ n, (P14598735092237578230.a n : ℤ) = A250771 (n + 1)

theorem P14598735092237578230.correct : P14598735092237578230.Spec := by
  intro n
  simp only [A250771, Nat.add_sub_cancel]

end A250771

/-! ## A250771.P6573221260355813137

`ogf((36-114x+108x^2-32x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A250771.P6573221260355813137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [36, -114, 108, -32] [1, -5, 9, -7, 2] n

end

end A250771.P6573221260355813137

namespace A250771

/-- `ogf((36-114x+108x^2-32x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P6573221260355813137.Spec : Prop :=
  ∀ n, P6573221260355813137.a n = A250771 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6573221260355813137.correct : P6573221260355813137.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250771, Nat.add_sub_cancel, A250771.P6573221260355813137.a, A250771.P14598735092237578230.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250771

/-! ## A250771.P16362233176608533216

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=36, a(1)=66, a(2)=114, a(3)=196`
-/

namespace A250771.P16362233176608533216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [36, 66, 114, 196] fun n a =>
  5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4)

end

end A250771.P16362233176608533216

namespace A250771

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P16362233176608533216.Spec : Prop :=
  ∀ n, P16362233176608533216.a n = A250771 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P16362233176608533216.correct : P16362233176608533216.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A250771, Nat.add_sub_cancel, A250771.P16362233176608533216.a, A250771.P14598735092237578230.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A250771, Nat.add_sub_cancel, A250771.P16362233176608533216.a, A250771.P14598735092237578230.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250771

/-! ## A250771.P12502226916008036304

`A250769(∑[1+a(n-1)])` with `a(0)=6, a(1)=3`
-/

namespace A250771.P12502226916008036304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 3] fun n f1 =>
  1 + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250769 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250771.P12502226916008036304

namespace A250771

/-- `A250769(∑[1+a(n-1)])` -/
def P12502226916008036304.Spec : Prop :=
  ∀ n, P12502226916008036304.a n = A250771 (n + 1)

end A250771

/-!
# A250772: Number of (4+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250772, the canonical program `A250772.P12980680831821456109` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250772 has offset 1).

The definition of A250772 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 328 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250772.P3927378049933464143

`ogf((72-230x+214x^2-64x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A250772.P3927378049933464143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [72, -230, 214, -64] [1, -5, 9, -7, 2] n

end

end A250772.P3927378049933464143

namespace A250772

/-- `ogf((72-230x+214x^2-64x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P3927378049933464143.Spec : Prop :=
  ∀ n, P3927378049933464143.a n = A250772 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3927378049933464143.correct : P3927378049933464143.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250772, Nat.add_sub_cancel, A250772.P3927378049933464143.a, A250772.P12980680831821456109.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250772

/-! ## A250772.P12980680831821456109

`20*2^n+4*(n+1)²+26*(n+1)+22`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250772

/-- `20*2^n+4*(n+1)²+26*(n+1)+22` -/
def P12980680831821456109.Spec : Prop :=
  ∀ n, (P12980680831821456109.a n : ℤ) = A250772 (n + 1)

theorem P12980680831821456109.correct : P12980680831821456109.Spec := by
  intro n
  simp only [A250772, Nat.add_sub_cancel]

end A250772

/-! ## A250772.P13970248020339746977

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=72, a(1)=130, a(2)=216, a(3)=350`
-/

namespace A250772.P13970248020339746977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [72, 130, 216, 350] fun n a =>
  5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4)

end

end A250772.P13970248020339746977

namespace A250772

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P13970248020339746977.Spec : Prop :=
  ∀ n, P13970248020339746977.a n = A250772 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P13970248020339746977.correct : P13970248020339746977.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A250772, Nat.add_sub_cancel, A250772.P13970248020339746977.a, A250772.P12980680831821456109.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A250772, Nat.add_sub_cancel, A250772.P13970248020339746977.a, A250772.P12980680831821456109.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250772

/-! ## A250772.P2330896695654601443

`A250769(∑[n+3]+7)`
-/

namespace A250772.P2330896695654601443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250769 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A250772.P2330896695654601443

namespace A250772

/-- `A250769(∑[n+3]+7)` -/
def P2330896695654601443.Spec : Prop :=
  ∀ n, P2330896695654601443.a n = A250772 (n + 1)

end A250772

/-!
# A250773: Number of (5+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250773, the canonical program `A250773.P16906098203670606465` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250773 has offset 1).

The definition of A250773 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 328 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250773.P4485817287213139012

`ogf((144-462x+424x^2-128x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A250773.P4485817287213139012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [144, -462, 424, -128] [1, -5, 9, -7, 2] n

end

end A250773.P4485817287213139012

namespace A250773

/-- `ogf((144-462x+424x^2-128x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P4485817287213139012.Spec : Prop :=
  ∀ n, P4485817287213139012.a n = A250773 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4485817287213139012.correct : P4485817287213139012.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250773, Nat.add_sub_cancel, A250773.P4485817287213139012.a, A250773.P16906098203670606465.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250773

/-! ## A250773.P16906098203670606465

`24*2^n+11*(n+1)²+57*(n+1)+52`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250773

/-- `24*2^n+11*(n+1)²+57*(n+1)+52` -/
def P16906098203670606465.Spec : Prop :=
  ∀ n, (P16906098203670606465.a n : ℤ) = A250773 (n + 1)

theorem P16906098203670606465.correct : P16906098203670606465.Spec := by
  intro n
  simp only [A250773, Nat.add_sub_cancel]

end A250773

/-! ## A250773.P3702750337172800603

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=144, a(1)=258, a(2)=418, a(3)=648`
-/

namespace A250773.P3702750337172800603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [144, 258, 418, 648] fun n a =>
  5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4)

end

end A250773.P3702750337172800603

namespace A250773

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P3702750337172800603.Spec : Prop :=
  ∀ n, P3702750337172800603.a n = A250773 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P3702750337172800603.correct : P3702750337172800603.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A250773, Nat.add_sub_cancel, A250773.P3702750337172800603.a, A250773.P16906098203670606465.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A250773, Nat.add_sub_cancel, A250773.P3702750337172800603.a, A250773.P16906098203670606465.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250773

/-! ## A250773.P5335885088316063186

`A250769(∑[n+4]+11)`
-/

namespace A250773.P5335885088316063186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250769 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A250773.P5335885088316063186

namespace A250773

/-- `A250769(∑[n+4]+11)` -/
def P5335885088316063186.Spec : Prop :=
  ∀ n, P5335885088316063186.a n = A250773 (n + 1)

end A250773

/-!
# A250774: Number of (6+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250774, the canonical program `A250774.P12307096143092108397` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250774 has offset 1).

The definition of A250774 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 328 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250774.P12307096143092108397

`28*2^n+26*(n+1)²+120*(n+1)+114`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250774

/-- `28*2^n+26*(n+1)²+120*(n+1)+114` -/
def P12307096143092108397.Spec : Prop :=
  ∀ n, (P12307096143092108397.a n : ℤ) = A250774 (n + 1)

theorem P12307096143092108397.correct : P12307096143092108397.Spec := by
  intro n
  simp only [A250774, Nat.add_sub_cancel]

end A250774

/-! ## A250774.P388432054843863464

`ogf((288-926x+842x^2-256x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A250774.P388432054843863464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [288, -926, 842, -256] [1, -5, 9, -7, 2] n

end

end A250774.P388432054843863464

namespace A250774

/-- `ogf((288-926x+842x^2-256x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P388432054843863464.Spec : Prop :=
  ∀ n, P388432054843863464.a n = A250774 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P388432054843863464.correct : P388432054843863464.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250774, Nat.add_sub_cancel, A250774.P388432054843863464.a, A250774.P12307096143092108397.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250774

/-! ## A250774.P13505509255218029875

`A250769(∑[n+5]+16)`
-/

namespace A250774.P13505509255218029875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250769 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A250774.P13505509255218029875

namespace A250774

/-- `A250769(∑[n+5]+16)` -/
def P13505509255218029875.Spec : Prop :=
  ∀ n, P13505509255218029875.a n = A250774 (n + 1)

end A250774

/-!
# A250775: Number of (7+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250775, the canonical program `A250775.P14904877870145572157` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250775 has offset 1).

The definition of A250775 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 328 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250775.P14904877870145572157

`32*2^n+57*(n+1)²+247*(n+1)+240`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250775

/-- `32*2^n+57*(n+1)²+247*(n+1)+240` -/
def P14904877870145572157.Spec : Prop :=
  ∀ n, (P14904877870145572157.a n : ℤ) = A250775 (n + 1)

theorem P14904877870145572157.correct : P14904877870145572157.Spec := by
  intro n
  simp only [A250775, Nat.add_sub_cancel]

end A250775

/-! ## A250775.P1119703231374564300

`A250769(A056119(n)+28)`
-/

namespace A250775.P1119703231374564300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250769 (A056119 n + 28).toNat

end

end A250775.P1119703231374564300

namespace A250775

/-- `A250769(A056119(n)+28)` -/
def P1119703231374564300.Spec : Prop :=
  ∀ n, P1119703231374564300.a n = A250775 (n + 1)

end A250775

/-!
# A250776: Number of (n+1)X(n+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250776, there is no canonical definition to state claims against.
-/

/-! ## A250776.P2298566818975130672

`A250783(∑[4*n]+1)`
-/

namespace A250776.P2298566818975130672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250783 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250776.P2298566818975130672

/-! ## A250776.P15098343109049086674

`record[A250783(Δ[A235355(n)])]`
-/

namespace A250776.P15098343109049086674
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250783 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250776.P15098343109049086674

/-! ## A250776.P3563218743955611927

`record[gcd(A114327(n), A250783(n+1))]`
-/

namespace A250776.P3563218743955611927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A250783 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250776.P3563218743955611927

/-!
# A250777: Number of (n+1) X (2+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250777, the canonical program `A250777.P17477242451036941458` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250777 has offset 1).

The definition of A250777 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 328 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250777.P17477242451036941458

`25*2^n-4`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250777

/-- `25*2^n-4` -/
def P17477242451036941458.Spec : Prop :=
  ∀ n, P17477242451036941458.a n = A250777 (n + 1)

theorem P17477242451036941458.correct : P17477242451036941458.Spec := by
  intro n
  simp only [A250777, Nat.add_sub_cancel]

end A250777

/-! ## A250777.P5468469006739728570

`ogf((21-17x)/(1-3x+2x^2))`
-/

namespace A250777.P5468469006739728570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [21, -17] [1, -3, 2] n

end

end A250777.P5468469006739728570

namespace A250777

/-- `ogf((21-17x)/(1-3x+2x^2))` -/
def P5468469006739728570.Spec : Prop :=
  ∀ n, P5468469006739728570.a n = A250777 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5468469006739728570.correct : P5468469006739728570.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250777, Nat.add_sub_cancel, A250777.P5468469006739728570.a, A250777.P17477242451036941458.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250777

/-! ## A250777.P2411134724210573496

`3*a(n-1)-2*a(n-2)` with `a(0)=21, a(1)=46`
-/

namespace A250777.P2411134724210573496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [21, 46] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A250777.P2411134724210573496

namespace A250777

/-- `3*a(n-1)-2*a(n-2)` -/
def P2411134724210573496.Spec : Prop :=
  ∀ n, P2411134724210573496.a n = A250777 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P2411134724210573496.correct : P2411134724210573496.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A250777, Nat.add_sub_cancel, A250777.P2411134724210573496.a, A250777.P17477242451036941458.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A250777, Nat.add_sub_cancel, A250777.P2411134724210573496.a, A250777.P17477242451036941458.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250777

/-! ## A250777.P12866636878920988379

`2*(2+a(n-1))` with `a(0)=21`
-/

namespace A250777.P12866636878920988379
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [21] fun n a =>
  2 * (2 + a (n - 1))

end

end A250777.P12866636878920988379

namespace A250777

/-- `2*(2+a(n-1))` -/
def P12866636878920988379.Spec : Prop :=
  ∀ n, (P12866636878920988379.a n : ℤ) = A250777 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P12866636878920988379.correct : P12866636878920988379.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A250777, Nat.add_sub_cancel, A250777.P12866636878920988379.a, A250777.P17477242451036941458.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A250777, Nat.add_sub_cancel, A250777.P12866636878920988379.a, A250777.P17477242451036941458.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250777

/-! ## A250777.P4247564420220358896

`∑[2*a(n-1)]` with `a(0)=21, a(1)=25`
-/

namespace A250777.P4247564420220358896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [21, 25] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A250777.P4247564420220358896

namespace A250777

/-- `∑[2*a(n-1)]` -/
def P4247564420220358896.Spec : Prop :=
  ∀ n, (P4247564420220358896.a n : ℤ) = A250777 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4247564420220358896.correct : P4247564420220358896.Spec := by
  sequence_tactic Tactics.keepers_merged [A250777] [A250777.P4247564420220358896.f1, A250777.P4247564420220358896.a, A250777.P17477242451036941458.a] []

end A250777

/-! ## A250777.P18365418526285081310

`floor(a(n-1)+4+a(n-1))` with `a(0)=21`

`floor` is left out, it is the identity on integers.
-/

namespace A250777.P18365418526285081310
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [21] fun n a =>
  a (n - 1) + 4 + a (n - 1)

end

end A250777.P18365418526285081310

namespace A250777

/-- `floor(a(n-1)+4+a(n-1))` -/
def P18365418526285081310.Spec : Prop :=
  ∀ n, (P18365418526285081310.a n : ℤ) = A250777 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P18365418526285081310.correct : P18365418526285081310.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A250777, Nat.add_sub_cancel, A250777.P18365418526285081310.a, A250777.P17477242451036941458.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A250777, Nat.add_sub_cancel, A250777.P18365418526285081310.a, A250777.P17477242451036941458.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A250777

/-! ## A250777.P14089039080096151449

`Δ[A139698(n+1)-4*n]`
-/

namespace A250777.P14089039080096151449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139698 (n + 1) - (4 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A250777.P14089039080096151449

namespace A250777

/-- `Δ[A139698(n+1)-4*n]` -/
def P14089039080096151449.Spec : Prop :=
  ∀ n, P14089039080096151449.a n = A250777 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14089039080096151449.correct : P14089039080096151449.Spec := by
  intro n
  simp only [A250777, Nat.add_sub_cancel, A250777.P14089039080096151449.f1, A250777.P14089039080096151449.a, A250777.P17477242451036941458.a, A139698, A139698.P268275234337463081.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A250777

/-!
# A250778: Number of (n+1) X (3+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250778, the canonical program `A250778.P17096547743305432885` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250778 has offset 1).

The definition of A250778 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 327 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250778.P17096547743305432885

`ogf((46-78x+36x^2)/(1-4x+5x^2-2x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250778

/-- `ogf((46-78x+36x^2)/(1-4x+5x^2-2x^3))` -/
def P17096547743305432885.Spec : Prop :=
  ∀ n, P17096547743305432885.a n = A250778 (n + 1)

theorem P17096547743305432885.correct : P17096547743305432885.Spec := by
  intro n
  simp only [A250778, Nat.add_sub_cancel]

end A250778

/-! ## A250778.P7494989311769254019

`2^(5+n+1)-4*(n+1)-14`
-/

namespace A250778.P7494989311769254019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (5 + (n + 1)) : ℤ) - (4 * (n + 1) : ℤ) - 14

end

end A250778.P7494989311769254019

namespace A250778

/-- `2^(5+n+1)-4*(n+1)-14` -/
def P7494989311769254019.Spec : Prop :=
  ∀ n, P7494989311769254019.a n = A250778 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7494989311769254019.correct : P7494989311769254019.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250778, Nat.add_sub_cancel, A250778.P7494989311769254019.a, A250778.P17096547743305432885.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250778

/-! ## A250778.P14632779277578189675

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=46, a(1)=106, a(2)=230`
-/

namespace A250778.P14632779277578189675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [46, 106, 230] fun n a =>
  4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)

end

end A250778.P14632779277578189675

namespace A250778

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)` -/
def P14632779277578189675.Spec : Prop :=
  ∀ n, P14632779277578189675.a n = A250778 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14632779277578189675.correct : P14632779277578189675.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250778, Nat.add_sub_cancel, A250778.P14632779277578189675.a, A250778.P17096547743305432885.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250778

/-! ## A250778.P10805372700570665514

`2*a(n-1)+4*(n+1)+6` with `a(0)=46`
-/

namespace A250778.P10805372700570665514
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [46] fun n a =>
  2 * a (n - 1) + 4 * (n + 1) + 6

end

end A250778.P10805372700570665514

namespace A250778

/-- `2*a(n-1)+4*(n+1)+6` -/
def P10805372700570665514.Spec : Prop :=
  ∀ n, (P10805372700570665514.a n : ℤ) = A250778 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10805372700570665514.correct : P10805372700570665514.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250778, Nat.add_sub_cancel, A250778.P10805372700570665514.a, A250778.P17096547743305432885.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250778

/-! ## A250778.P6160971537836181810

`2*A183155(n+4)`
-/

namespace A250778.P6160971537836181810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A183155 (n + 4)

end

end A250778.P6160971537836181810

namespace A250778

/-- `2*A183155(n+4)` -/
def P6160971537836181810.Spec : Prop :=
  ∀ n, P6160971537836181810.a n = A250778 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P6160971537836181810.correct : P6160971537836181810.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250778, Nat.add_sub_cancel, A250778.P6160971537836181810.a, A250778.P17096547743305432885.a, A183155, A183155.P5859391603233512906.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [46, -78, 36] [1, -4, 5, -2] [1] [1, -4, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A250778

/-! ## A250778.P16767114802396729041

`2*A244331(n+5)`
-/

namespace A250778.P16767114802396729041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A244331 (n + 5)

end

end A250778.P16767114802396729041

namespace A250778

/-- `2*A244331(n+5)` -/
def P16767114802396729041.Spec : Prop :=
  ∀ n, P16767114802396729041.a n = A250778 (n + 1)

end A250778

/-! ## A250778.P14135556459534169978

`2*(A249453(n+4)+n+1)`
-/

namespace A250778.P14135556459534169978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A249453 (n + 4) + (n + 1 : ℤ))

end

end A250778.P14135556459534169978

namespace A250778

/-- `2*(A249453(n+4)+n+1)` -/
def P14135556459534169978.Spec : Prop :=
  ∀ n, P14135556459534169978.a n = A250778 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14135556459534169978.correct : P14135556459534169978.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250778] [A250778.P14135556459534169978.a, A250778.P17096547743305432885.a] [A249453, A249453.P3257533466448353477.a]

end A250778

/-! ## A250778.P629811026660293220

`2*(A159741(n+2)-(2*n+1))`
-/

namespace A250778.P629811026660293220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A159741 (n + 2) - (2 * n + 1 : ℤ))

end

end A250778.P629811026660293220

namespace A250778

/-- `2*(A159741(n+2)-(2*n+1))` -/
def P629811026660293220.Spec : Prop :=
  ∀ n, P629811026660293220.a n = A250778 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P629811026660293220.correct : P629811026660293220.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250778, Nat.add_sub_cancel, A250778.P629811026660293220.a, A250778.P17096547743305432885.a, A159741, A159741.P12178551765370653186.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [46, -78, 36] [1, -4, 5, -2] [1] [1, -4, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A250778

/-!
# A250779: Number of (n+1) X (4+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250779, the canonical program `A250779.P1775016149594318534` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250779 has offset 1).

The definition of A250779 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 324 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250779.P1775016149594318534

`ogf((99-356x+492x^2-304x^3+73x^4)/(1-6x+14x^2-16x^3+9x^4-2x^5))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250779

/-- `ogf((99-356x+492x^2-304x^3+73x^4)/(1-6x+14x^2-16x^3+9x^4-2x^5))` -/
def P1775016149594318534.Spec : Prop :=
  ∀ n, P1775016149594318534.a n = A250779 (n + 1)

theorem P1775016149594318534.correct : P1775016149594318534.Spec := by
  intro n
  simp only [A250779, Nat.add_sub_cancel]

end A250779

/-! ## A250779.P10715236552041036832

`A250783(∑[n+4]+3)`
-/

namespace A250779.P10715236552041036832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250783 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A250779.P10715236552041036832

namespace A250779

/-- `A250783(∑[n+4]+3)` -/
def P10715236552041036832.Spec : Prop :=
  ∀ n, P10715236552041036832.a n = A250779 (n + 1)

end A250779

/-!
# A250780: Number of (n+1) X (5+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250780, there is no canonical definition to state claims against.
-/

/-! ## A250780.P1840255366499893437

`A250783(∑[n+5]+6)`
-/

namespace A250780.P1840255366499893437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250783 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A250780.P1840255366499893437

/-!
# A250781: Number of (n+1) X (6+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250781, there is no canonical definition to state claims against.
-/

/-! ## A250781.P465879136021408650

`A250783(A052905(n+3))`
-/

namespace A250781.P465879136021408650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250783 (A052905 (n + 3)).toNat

end

end A250781.P465879136021408650

/-!
# A250782: Number of (n+1) X (7+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250782, there is no canonical definition to state claims against.
-/

/-! ## A250782.P16755517853366175126

`A250783(A055999(n+4))`
-/

namespace A250782.P16755517853366175126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250783 (A055999 (n + 4)).toNat

end

end A250782.P16755517853366175126

/-!
# A250784: Number of (2+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250784, the canonical program `A250784.P7071197143879259351` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250784 has offset 1).

The definition of A250784 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250784.P11462739628995888131

`ogf((18-26x-6x^2+16x^3)/(1-4x+4x^2+x^3-2x^4))`
-/

namespace A250784.P11462739628995888131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [18, -26, -6, 16] [1, -4, 4, 1, -2] n

end

end A250784.P11462739628995888131

namespace A250784

/-- `ogf((18-26x-6x^2+16x^3)/(1-4x+4x^2+x^3-2x^4))` -/
def P11462739628995888131.Spec : Prop :=
  ∀ n, P11462739628995888131.a n = A250784 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11462739628995888131.correct : P11462739628995888131.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250784, Nat.add_sub_cancel, A250784.P11462739628995888131.a, A250784.P7071197143879259351.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250784

/-! ## A250784.P7071197143879259351

`4*a(n-1)-4*a(n-2)-a(n-3)+2*a(n-4)` with `a(0)=18, a(1)=46, a(2)=106, a(3)=238`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250784

/-- `4*a(n-1)-4*a(n-2)-a(n-3)+2*a(n-4)` -/
def P7071197143879259351.Spec : Prop :=
  ∀ n, P7071197143879259351.a n = A250784 (n + 1)

theorem P7071197143879259351.correct : P7071197143879259351.Spec := by
  intro n
  simp only [A250784, Nat.add_sub_cancel]

end A250784

/-! ## A250784.P11530302426251672055

`A250783(∑[n+1]+2)`
-/

namespace A250784.P11530302426251672055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250783 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A250784.P11530302426251672055

namespace A250784

/-- `A250783(∑[n+1]+2)` -/
def P11530302426251672055.Spec : Prop :=
  ∀ n, P11530302426251672055.a n = A250784 (n + 1)

end A250784

/-!
# A250785: Number of (3+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250785, the canonical program `A250785.P4263617442944453930` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250785 has offset 1).

The definition of A250785 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 325 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250785.P4263617442944453930

`ogf((36-84x+38x^2+44x^3-32x^4)/(1-5x+8x^2-3x^3-3x^4+2x^5))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250785

/-- `ogf((36-84x+38x^2+44x^3-32x^4)/(1-5x+8x^2-3x^3-3x^4+2x^5))` -/
def P4263617442944453930.Spec : Prop :=
  ∀ n, P4263617442944453930.a n = A250785 (n + 1)

theorem P4263617442944453930.correct : P4263617442944453930.Spec := by
  intro n
  simp only [A250785, Nat.add_sub_cancel]

end A250785

/-! ## A250785.P10961739526313573778

`A250783(∑[n+2]+4)`
-/

namespace A250785.P10961739526313573778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250783 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250785.P10961739526313573778

namespace A250785

/-- `A250783(∑[n+2]+4)` -/
def P10961739526313573778.Spec : Prop :=
  ∀ n, P10961739526313573778.a n = A250785 (n + 1)

end A250785

/-!
# A250786: Number of (4+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250786, the canonical program `A250786.P15220327272436683655` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250786 has offset 1).

The definition of A250786 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 324 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250786.P15220327272436683655

`ogf((72-164x+6x^2+258x^3-146x^4-86x^5+64x^6)/(1-5x+7x^2+2x^3-11x^4+5x^5+3x^6-2x^7))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250786

/-- `ogf((72-164x+6x^2+258x^3-146x^4-86x^5+64x^6)/(1-5x+7x^2+2x^3-11x^4+5x^5+3x^6-2x^7))` -/
def P15220327272436683655.Spec : Prop :=
  ∀ n, P15220327272436683655.a n = A250786 (n + 1)

theorem P15220327272436683655.correct : P15220327272436683655.Spec := by
  intro n
  simp only [A250786, Nat.add_sub_cancel]

end A250786

/-! ## A250786.P14145528231952636646

`A250783(∑[n+3]+7)`
-/

namespace A250786.P14145528231952636646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250783 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A250786.P14145528231952636646

namespace A250786

/-- `A250783(∑[n+3]+7)` -/
def P14145528231952636646.Spec : Prop :=
  ∀ n, P14145528231952636646.a n = A250786 (n + 1)

end A250786

/-!
# A250787: Number of (5+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250787, the canonical program `A250787.P9053983725125111098` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250787 has offset 1).

The definition of A250787 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 321 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250787.P9053983725125111098

`ogf((144-468x+342x^2+518x^3-840x^4+140x^5+296x^6-128x^7)/(1-6x+12x^2-5x^3-13x^4+16x^5-2x^6-5x^7+2x^8))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250787

/-- `ogf((144-468x+342x^2+518x^3-840x^4+140x^5+296x^6-128x^7)/(1-6x+12x^2-5x^3-13x^4+16x^5-2x^6-5x^7+2x^8))` -/
def P9053983725125111098.Spec : Prop :=
  ∀ n, P9053983725125111098.a n = A250787 (n + 1)

theorem P9053983725125111098.correct : P9053983725125111098.Spec := by
  intro n
  simp only [A250787, Nat.add_sub_cancel]

end A250787

/-! ## A250787.P4313331962168121856

`A250783(∑[n+4]+11)`
-/

namespace A250787.P4313331962168121856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250783 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A250787.P4313331962168121856

namespace A250787

/-- `A250783(∑[n+4]+11)` -/
def P4313331962168121856.Spec : Prop :=
  ∀ n, P4313331962168121856.a n = A250787 (n + 1)

end A250787

/-!
# A250788: Number of (6+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250788, there is no canonical definition to state claims against.
-/

/-! ## A250788.P15579381669299574203

`A250783(∑[n+5]+16)`
-/

namespace A250788.P15579381669299574203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250783 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A250788.P15579381669299574203

/-!
# A250789: Number of (7+1) X (n+1) 0..1 arrays with nondecreasing x(i,j)+x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250789, there is no canonical definition to state claims against.
-/

/-! ## A250789.P16162735982798851498

`A250783(A167487(n+5))`
-/

namespace A250789.P16162735982798851498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250783 (A167487 (n + 5)).toNat

end

end A250789.P16162735982798851498

/-!
# A250790: Number of (n+1)X(n+1) 0..1 arrays with nondecreasing min(x(i,j),x(i,j-1)) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250790, there is no canonical definition to state claims against.
-/

/-! ## A250790.P5556034605771159979

`A250797(∑[4*n]+1)`
-/

namespace A250790.P5556034605771159979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250790.P5556034605771159979

/-! ## A250790.P3643946182960043421

`record[A250797(Δ[A235355(n)])]`
-/

namespace A250790.P3643946182960043421
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250790.P3643946182960043421

/-! ## A250790.P16559545954763187131

`record[A003982(n)*A250797(n+1)]`
-/

namespace A250790.P16559545954763187131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A250797 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250790.P16559545954763187131

/-! ## A250790.P3397388607298665698

`record[A214505(n)*A250797(n+1)]`
-/

namespace A250790.P3397388607298665698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214505 n * A250797 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250790.P3397388607298665698

/-!
# A250791: Number of (n+1) X (2+1) 0..1 arrays with nondecreasing min(x(i,j),x(i,j-1)) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250791, the canonical program `A250791.P7129204390112644737` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250791 has offset 1).

The definition of A250791 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 226 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250791.P13937788968631569365

`ogf((24-30x-12x^2+16x^3)/(1-4x+3x^2+2x^3-2x^4))`
-/

namespace A250791.P13937788968631569365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [24, -30, -12, 16] [1, -4, 3, 2, -2] n

end

end A250791.P13937788968631569365

namespace A250791

/-- `ogf((24-30x-12x^2+16x^3)/(1-4x+3x^2+2x^3-2x^4))` -/
def P13937788968631569365.Spec : Prop :=
  ∀ n, P13937788968631569365.a n = A250791 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13937788968631569365.correct : P13937788968631569365.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250791, Nat.add_sub_cancel, A250791.P13937788968631569365.a, A250791.P7129204390112644737.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250791

/-! ## A250791.P7129204390112644737

`4*a(n-1)-3*a(n-2)-2*a(n-3)+2*a(n-4)` with `a(0)=24, a(1)=66, a(2)=180, a(3)=490`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250791

/-- `4*a(n-1)-3*a(n-2)-2*a(n-3)+2*a(n-4)` -/
def P7129204390112644737.Spec : Prop :=
  ∀ n, P7129204390112644737.a n = A250791 (n + 1)

theorem P7129204390112644737.correct : P7129204390112644737.Spec := by
  intro n
  simp only [A250791, Nat.add_sub_cancel]

end A250791

/-! ## A250791.P17771176600606277237

`A250797(∑[n+2])`
-/

namespace A250791.P17771176600606277237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250791.P17771176600606277237

namespace A250791

/-- `A250797(∑[n+2])` -/
def P17771176600606277237.Spec : Prop :=
  ∀ n, P17771176600606277237.a n = A250791 (n + 1)

end A250791

/-! ## A250791.P14589710648451961557

`record[A250797(A101881(n)+1)]`
-/

namespace A250791.P14589710648451961557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (A101881 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250791.P14589710648451961557

namespace A250791

/-- `record[A250797(A101881(n)+1)]` -/
def P14589710648451961557.Spec : Prop :=
  ∀ n, P14589710648451961557.a n = A250791 (n + 1)

end A250791

/-! ## A250791.P15333119146077741775

`record[A250797(A000096(A286552(n)))]`
-/

namespace A250791.P15333119146077741775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (A000096 (A286552 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250791.P15333119146077741775

namespace A250791

/-- `record[A250797(A000096(A286552(n)))]` -/
def P15333119146077741775.Spec : Prop :=
  ∀ n, P15333119146077741775.a n = A250791 (n + 1)

end A250791

/-!
# A250792: Number of (n+1) X (3+1) 0..1 arrays with nondecreasing min(x(i,j),x(i,j-1)) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250792, the canonical program `A250792.P17388913802021146058` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250792 has offset 1).

The definition of A250792 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 206 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250792.P17388913802021146058

`ogf((54-162x+50x^2+158x^3-96x^4)/(1-6x+10x^2-11x^4+6x^5))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250792

/-- `ogf((54-162x+50x^2+158x^3-96x^4)/(1-6x+10x^2-11x^4+6x^5))` -/
def P17388913802021146058.Spec : Prop :=
  ∀ n, P17388913802021146058.a n = A250792 (n + 1)

theorem P17388913802021146058.correct : P17388913802021146058.Spec := by
  intro n
  simp only [A250792, Nat.add_sub_cancel]

end A250792

/-! ## A250792.P9560171943162124176

`A250797(∑[n+3]+1)`
-/

namespace A250792.P9560171943162124176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250792.P9560171943162124176

namespace A250792

/-- `A250797(∑[n+3]+1)` -/
def P9560171943162124176.Spec : Prop :=
  ∀ n, P9560171943162124176.a n = A250792 (n + 1)

end A250792

/-!
# A250793: Number of (n+1) X (4+1) 0..1 arrays with nondecreasing min(x(i,j),x(i,j-1)) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250793, there is no canonical definition to state claims against.
-/

/-! ## A250793.P13946456550219342666

`A250797(A141214(n+1))`
-/

namespace A250793.P13946456550219342666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (A141214 (n + 1)).toNat

end

end A250793.P13946456550219342666

/-!
# A250794: Number of (n+1) X (5+1) 0..1 arrays with nondecreasing min(x(i,j),x(i,j-1)) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250794, there is no canonical definition to state claims against.
-/

/-! ## A250794.P7382736645638572587

`A250797(∑[n+5]+6)`
-/

namespace A250794.P7382736645638572587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A250794.P7382736645638572587

/-!
# A250795: Number of (n+1) X (6+1) 0..1 arrays with nondecreasing min(x(i,j), x(i,j-1)) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250795, there is no canonical definition to state claims against.
-/

/-! ## A250795.P7166707804385882637

`A250797(A052905(n+3))`
-/

namespace A250795.P7166707804385882637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (A052905 (n + 3)).toNat

end

end A250795.P7166707804385882637

/-!
# A250796: Number of (n+1)X(7+1) 0..1 arrays with nondecreasing min(x(i,j),x(i,j-1)) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250796, there is no canonical definition to state claims against.
-/

/-! ## A250796.P3326979024105637710

`A250797(A055999(n+4))`
-/

namespace A250796.P3326979024105637710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (A055999 (n + 4)).toNat

end

end A250796.P3326979024105637710

/-!
# A250798: Number of (1+1) X (n+1) 0..1 arrays with nondecreasing min(x(i,j),x(i,j-1)) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250798, the canonical program `A250798.P2164197667263413643` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250798 has offset 1).

The definition of A250798 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 328 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250798.P13120957668286577208

`ogf((10-6x-8x^2)/(1-3x+x^2+2x^3))`
-/

namespace A250798.P13120957668286577208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, -6, -8] [1, -3, 1, 2] n

end

end A250798.P13120957668286577208

namespace A250798

/-- `ogf((10-6x-8x^2)/(1-3x+x^2+2x^3))` -/
def P13120957668286577208.Spec : Prop :=
  ∀ n, P13120957668286577208.a n = A250798 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13120957668286577208.correct : P13120957668286577208.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250798, Nat.add_sub_cancel, A250798.P13120957668286577208.a, A250798.P2164197667263413643.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250798

/-! ## A250798.P2164197667263413643

`3*a(n-1)-a(n-2)-2*a(n-3)` with `a(0)=10, a(1)=24, a(2)=54`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250798

/-- `3*a(n-1)-a(n-2)-2*a(n-3)` -/
def P2164197667263413643.Spec : Prop :=
  ∀ n, P2164197667263413643.a n = A250798 (n + 1)

theorem P2164197667263413643.correct : P2164197667263413643.Spec := by
  intro n
  simp only [A250798, Nat.add_sub_cancel]

end A250798

/-! ## A250798.P17642590923613976576

`A316528(2+n)`
-/

namespace A250798.P17642590923613976576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316528 (2 + n)

end

end A250798.P17642590923613976576

namespace A250798

/-- `A316528(2+n)` -/
def P17642590923613976576.Spec : Prop :=
  ∀ n, P17642590923613976576.a n = A250798 (n + 1)

end A250798

/-! ## A250798.P5837275041574270475

`2*A116712(n+3)`
-/

namespace A250798.P5837275041574270475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A116712 (n + 3)

end

end A250798.P5837275041574270475

namespace A250798

/-- `2*A116712(n+3)` -/
def P5837275041574270475.Spec : Prop :=
  ∀ n, P5837275041574270475.a n = A250798 (n + 1)

end A250798

/-! ## A250798.P13940835671754663850

`record[A316528(abs(2-n))]`
-/

namespace A250798.P13940835671754663850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316528 |2 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250798.P13940835671754663850

namespace A250798

/-- `record[A316528(abs(2-n))]` -/
def P13940835671754663850.Spec : Prop :=
  ∀ n, P13940835671754663850.a n = A250798 (n + 1)

end A250798

/-! ## A250798.P18331975111670919943

`2*(A000045(n+2)+a(n-1))` with `a(0)=10`
-/

namespace A250798.P18331975111670919943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10] fun n a =>
  2 * (A000045 (n + 2) + a (n - 1))

end

end A250798.P18331975111670919943

namespace A250798

/-- `2*(A000045(n+2)+a(n-1))` -/
def P18331975111670919943.Spec : Prop :=
  ∀ n, P18331975111670919943.a n = A250798 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18331975111670919943.correct : P18331975111670919943.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250798] [A250798.P18331975111670919943.a, A250798.P2164197667263413643.a] [A000045, A000045.P11838749114346432762.a]

end A250798

/-! ## A250798.P12297795159781343936

`a(n-1)+A078642(n)+a(n-1)` with `a(0)=10`
-/

namespace A250798.P12297795159781343936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10] fun n a =>
  a (n - 1) + (A078642 n + a (n - 1))

end

end A250798.P12297795159781343936

namespace A250798

/-- `a(n-1)+A078642(n)+a(n-1)` -/
def P12297795159781343936.Spec : Prop :=
  ∀ n, P12297795159781343936.a n = A250798 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12297795159781343936.correct : P12297795159781343936.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250798] [A250798.P12297795159781343936.a, A250798.P2164197667263413643.a] [A078642, A078642.P10542729900721948604.a]

end A250798

/-! ## A250798.P11739185682257602730

`A316937(n)+A005009(n)`
-/

namespace A250798.P11739185682257602730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316937 n + A005009 n

end

end A250798.P11739185682257602730

namespace A250798

/-- `A316937(n)+A005009(n)` -/
def P11739185682257602730.Spec : Prop :=
  ∀ n, P11739185682257602730.a n = A250798 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11739185682257602730.correct : P11739185682257602730.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250798] [A250798.P11739185682257602730.a, A250798.P2164197667263413643.a] [A005009, A005009.P8684826204732919887.a, A316937, A316937.P16112328070206874310.a]

end A250798

/-! ## A250798.P17124222730152008880

`A027973(n+2)+A008466(n+2)`
-/

namespace A250798.P17124222730152008880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027973 (n + 2) + A008466 (n + 2)

end

end A250798.P17124222730152008880

namespace A250798

/-- `A027973(n+2)+A008466(n+2)` -/
def P17124222730152008880.Spec : Prop :=
  ∀ n, P17124222730152008880.a n = A250798 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17124222730152008880.correct : P17124222730152008880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250798] [A250798.P17124222730152008880.a, A250798.P2164197667263413643.a] [A008466, A008466.P13225017953189168160.a, A027973, A027973.P9190684312944023140.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A250798

/-! ## A250798.P11456698389665370479

`A099166(n+2)+A000045(n+2)`
-/

namespace A250798.P11456698389665370479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099166 (n + 2) + A000045 (n + 2)

end

end A250798.P11456698389665370479

namespace A250798

/-- `A099166(n+2)+A000045(n+2)` -/
def P11456698389665370479.Spec : Prop :=
  ∀ n, P11456698389665370479.a n = A250798 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11456698389665370479.correct : P11456698389665370479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250798] [A250798.P11456698389665370479.a, A250798.P2164197667263413643.a] [A000045, A000045.P11838749114346432762.a, A099166, A099166.P15336408133151037206.a]

end A250798

/-! ## A250798.P12317158542642182683

`A020714(n+2)-A090991(n+2)`
-/

namespace A250798.P12317158542642182683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020714 (n + 2) - A090991 (n + 2)

end

end A250798.P12317158542642182683

namespace A250798

/-- `A020714(n+2)-A090991(n+2)` -/
def P12317158542642182683.Spec : Prop :=
  ∀ n, P12317158542642182683.a n = A250798 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12317158542642182683.correct : P12317158542642182683.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250798] [A250798.P12317158542642182683.a, A250798.P2164197667263413643.a] [A020714, A020714.P4672987561035728998.a, A090991, A090991.P7596988342963813071.a]

end A250798

/-! ## A250798.P12766326883381016317

`A104004(n+2)+A008466(n+3)`
-/

namespace A250798.P12766326883381016317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104004 (n + 2) + A008466 (n + 3)

end

end A250798.P12766326883381016317

namespace A250798

/-- `A104004(n+2)+A008466(n+3)` -/
def P12766326883381016317.Spec : Prop :=
  ∀ n, P12766326883381016317.a n = A250798 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12766326883381016317.correct : P12766326883381016317.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250798] [A250798.P12766326883381016317.a, A250798.P2164197667263413643.a] [A008466, A008466.P13225017953189168160.a, A104004, A104004.P7340394545924989123.a, A000045, A000045.P11838749114346432762.a]

end A250798

/-! ## A250798.P4186306402346672210

`A175657(n+2)+A167821(n+3)`
-/

namespace A250798.P4186306402346672210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175657 (n + 2) + A167821 (n + 3)

end

end A250798.P4186306402346672210

namespace A250798

/-- `A175657(n+2)+A167821(n+3)` -/
def P4186306402346672210.Spec : Prop :=
  ∀ n, P4186306402346672210.a n = A250798 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4186306402346672210.correct : P4186306402346672210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250798] [A250798.P4186306402346672210.a, A250798.P2164197667263413643.a] [A167821, A167821.P7964156617973824438.a, A175657, A175657.P3585163308065695257.a, A000045, A000045.P11838749114346432762.a, A008466, A008466.P13225017953189168160.a]

end A250798

/-! ## A250798.P13590777337567367672

`A175661(n+2)-A227200(n+2)`
-/

namespace A250798.P13590777337567367672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175661 (n + 2) - A227200 (n + 2)

end

end A250798.P13590777337567367672

namespace A250798

/-- `A175661(n+2)-A227200(n+2)` -/
def P13590777337567367672.Spec : Prop :=
  ∀ n, P13590777337567367672.a n = A250798 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13590777337567367672.correct : P13590777337567367672.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250798] [A250798.P13590777337567367672.a, A250798.P2164197667263413643.a] [A175661, A175661.P8072801347838773586.a, A227200, A227200.P9264526407839763535.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A250798

/-! ## A250798.P13442010419369203055

`A167821(n+4)+A000079(n+2)`
-/

namespace A250798.P13442010419369203055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167821 (n + 4) + A000079 (n + 2)

end

end A250798.P13442010419369203055

namespace A250798

/-- `A167821(n+4)+A000079(n+2)` -/
def P13442010419369203055.Spec : Prop :=
  ∀ n, P13442010419369203055.a n = A250798 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13442010419369203055.correct : P13442010419369203055.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250798] [A250798.P13442010419369203055.a, A250798.P2164197667263413643.a] [A000079, A000079.P10855139691139572931.a, A167821, A167821.P7964156617973824438.a, A008466, A008466.P13225017953189168160.a, A000045, A000045.P11838749114346432762.a]

end A250798

/-! ## A250798.P12335773642009993674

`A175660(n+3)-A104004(n+2)`
-/

namespace A250798.P12335773642009993674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175660 (n + 3) - A104004 (n + 2)

end

end A250798.P12335773642009993674

namespace A250798

/-- `A175660(n+3)-A104004(n+2)` -/
def P12335773642009993674.Spec : Prop :=
  ∀ n, P12335773642009993674.a n = A250798 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12335773642009993674.correct : P12335773642009993674.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250798] [A250798.P12335773642009993674.a, A250798.P2164197667263413643.a] [A104004, A104004.P7340394545924989123.a, A175660, A175660.P12416501163198751155.a, A000045, A000045.P11838749114346432762.a]

end A250798

/-! ## A250798.P17027352769850262705

`A074878(n+4)-A000079(n+2)`
-/

namespace A250798.P17027352769850262705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074878 (n + 4) - A000079 (n + 2)

end

end A250798.P17027352769850262705

namespace A250798

/-- `A074878(n+4)-A000079(n+2)` -/
def P17027352769850262705.Spec : Prop :=
  ∀ n, P17027352769850262705.a n = A250798 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17027352769850262705.correct : P17027352769850262705.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250798] [A250798.P17027352769850262705.a, A250798.P2164197667263413643.a] [A000079, A000079.P10855139691139572931.a, A074878, A074878.P3728918960059039724.a]

end A250798

/-! ## A250798.P7538593958712179788

`2*(A099036(n+1)+A027973(n+1))`
-/

namespace A250798.P7538593958712179788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A099036 (n + 1) + A027973 (n + 1))

end

end A250798.P7538593958712179788

namespace A250798

/-- `2*(A099036(n+1)+A027973(n+1))` -/
def P7538593958712179788.Spec : Prop :=
  ∀ n, P7538593958712179788.a n = A250798 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7538593958712179788.correct : P7538593958712179788.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250798] [A250798.P7538593958712179788.a, A250798.P2164197667263413643.a] [A027973, A027973.P9190684312944023140.a, A099036, A099036.P3170140726151309437.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A250798

/-! ## A250798.P2668099936450223051

`2*(A020714(n+1)-A020701(n+1))`
-/

namespace A250798.P2668099936450223051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A020714 (n + 1) - A020701 (n + 1))

end

end A250798.P2668099936450223051

namespace A250798

/-- `2*(A020714(n+1)-A020701(n+1))` -/
def P2668099936450223051.Spec : Prop :=
  ∀ n, P2668099936450223051.a n = A250798 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2668099936450223051.correct : P2668099936450223051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250798] [A250798.P2668099936450223051.a, A250798.P2164197667263413643.a] [A020701, A020701.P3023773977330208485.a, A020714, A020714.P4672987561035728998.a]

end A250798

/-! ## A250798.P13705836130927008028

`A027973(n+1)+A175661(n+1)+A175661(n)`
-/

namespace A250798.P13705836130927008028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027973 (n + 1) + (A175661 (n + 1) + A175661 n)

end

end A250798.P13705836130927008028

namespace A250798

/-- `A027973(n+1)+A175661(n+1)+A175661(n)` -/
def P13705836130927008028.Spec : Prop :=
  ∀ n, P13705836130927008028.a n = A250798 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13705836130927008028.correct : P13705836130927008028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A250798] [A250798.P13705836130927008028.a, A250798.P2164197667263413643.a] [A027973, A027973.P9190684312944023140.a, A175661, A175661.P8072801347838773586.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A250798

/-!
# A250799: Number of (2+1) X (n+1) 0..1 arrays with nondecreasing min(x(i,j),x(i,j-1)) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250799, the canonical program `A250799.P6081854670383327626` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250799 has offset 1).

The definition of A250799 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 325 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250799.P4205084594712428499

`ogf((24-30x-6x^2+16x^3)/(1-4x+4x^2+x^3-2x^4))`
-/

namespace A250799.P4205084594712428499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [24, -30, -6, 16] [1, -4, 4, 1, -2] n

end

end A250799.P4205084594712428499

namespace A250799

/-- `ogf((24-30x-6x^2+16x^3)/(1-4x+4x^2+x^3-2x^4))` -/
def P4205084594712428499.Spec : Prop :=
  ∀ n, P4205084594712428499.a n = A250799 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4205084594712428499.correct : P4205084594712428499.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250799, Nat.add_sub_cancel, A250799.P4205084594712428499.a, A250799.P6081854670383327626.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250799

/-! ## A250799.P6081854670383327626

`4*a(n-1)-4*a(n-2)-a(n-3)+2*a(n-4)` with `a(0)=24, a(1)=66, a(2)=162, a(3)=376`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250799

/-- `4*a(n-1)-4*a(n-2)-a(n-3)+2*a(n-4)` -/
def P6081854670383327626.Spec : Prop :=
  ∀ n, P6081854670383327626.a n = A250799 (n + 1)

theorem P6081854670383327626.correct : P6081854670383327626.Spec := by
  intro n
  simp only [A250799, Nat.add_sub_cancel]

end A250799

/-! ## A250799.P6569714120871572191

`A250797(∑[n+1]+2)`
-/

namespace A250799.P6569714120871572191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A250799.P6569714120871572191

namespace A250799

/-- `A250797(∑[n+1]+2)` -/
def P6569714120871572191.Spec : Prop :=
  ∀ n, P6569714120871572191.a n = A250799 (n + 1)

end A250799

/-! ## A250799.P6387586943460145022

`record[A250797(A278504(n+1)+2)]`
-/

namespace A250799.P6387586943460145022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (A278504 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250799.P6387586943460145022

namespace A250799

/-- `record[A250797(A278504(n+1)+2)]` -/
def P6387586943460145022.Spec : Prop :=
  ∀ n, P6387586943460145022.a n = A250799 (n + 1)

end A250799

/-! ## A250799.P16857988762483815797

`record[A250797(2-A271439(n)+n)]`
-/

namespace A250799.P16857988762483815797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (2 - A271439 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250799.P16857988762483815797

namespace A250799

/-- `record[A250797(2-A271439(n)+n)]` -/
def P16857988762483815797.Spec : Prop :=
  ∀ n, P16857988762483815797.a n = A250799 (n + 1)

end A250799

