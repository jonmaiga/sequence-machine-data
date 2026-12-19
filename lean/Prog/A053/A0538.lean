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
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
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
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A053800: Number of basis partitions of n+25 with Durfee square size 5.

The programs for A053800, the canonical program `A053800.P13951810941336330139` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053800 has offset 0).

The definition of A053800 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053800.P13951810941336330139

`2*A091773(n)-A053798(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053800

/-- `2*A091773(n)-A053798(n)` -/
def P13951810941336330139.Spec : Prop :=
  ∀ n, P13951810941336330139.a n = A053800 n

theorem P13951810941336330139.correct : P13951810941336330139.Spec := by
  intro n
  simp only [A053800]

end A053800

/-! ## A053800.P17742799475082518365

`2*A091774(n)-A053801(n)`
-/

namespace A053800.P17742799475082518365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A091774 n - A053801 n

end

end A053800.P17742799475082518365

namespace A053800

/-- `2*A091774(n)-A053801(n)` -/
def P17742799475082518365.Spec : Prop :=
  ∀ n, P17742799475082518365.a n = A053800 n

/-- Found by the tactic `unfold_references`. -/
theorem P17742799475082518365.correct : P17742799475082518365.Spec := by
  intro n
  simp only [A053800, Nat.add_sub_cancel, A053800.P17742799475082518365.a, A053800.P13951810941336330139.a, A053798, A053798.P11153064998320663042.f2, A053798.P11153064998320663042.f1, A053798.P11153064998320663042.a, A053801, A053801.P5026300318195477411.a, A091773, A091773.P1107591591830585545.a, A091774, A091774.P7652338289506438050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053800

/-! ## A053800.P9031068021168387551

`record[A316723(A055999(n))]`
-/

namespace A053800.P9031068021168387551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316723 (A055999 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053800.P9031068021168387551

namespace A053800

/-- `record[A316723(A055999(n))]` -/
def P9031068021168387551.Spec : Prop :=
  ∀ n, P9031068021168387551.a n = A053800 n

end A053800

/-! ## A053800.P5059340274969980615

`A316723(A055999(n+3))`
-/

namespace A053800.P5059340274969980615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316723 (A055999 (n + 3)).toNat

end

end A053800.P5059340274969980615

namespace A053800

/-- `A316723(A055999(n+3))` -/
def P5059340274969980615.Spec : Prop :=
  ∀ n, P5059340274969980615.a n = A053800 n

end A053800

/-! ## A053800.P10040484844652483943

`record[A316723(A052905(n)-1)]`
-/

namespace A053800.P10040484844652483943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316723 (A052905 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053800.P10040484844652483943

namespace A053800

/-- `record[A316723(A052905(n)-1)]` -/
def P10040484844652483943.Spec : Prop :=
  ∀ n, P10040484844652483943.a n = A053800 n

end A053800

/-! ## A053800.P7000749435606045174

`record[A316723(A055998(n)+n)]`
-/

namespace A053800.P7000749435606045174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316723 (A055998 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053800.P7000749435606045174

namespace A053800

/-- `record[A316723(A055998(n)+n)]` -/
def P7000749435606045174.Spec : Prop :=
  ∀ n, P7000749435606045174.a n = A053800 n

end A053800

/-! ## A053800.P8528894894491948927

`record[A316723(A093561(A055998(n)))]`
-/

namespace A053800.P8528894894491948927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316723 (A093561 (A055998 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053800.P8528894894491948927

namespace A053800

/-- `record[A316723(A093561(A055998(n)))]` -/
def P8528894894491948927.Spec : Prop :=
  ∀ n, P8528894894491948927.a n = A053800 n

end A053800

/-! ## A053800.P14701740252108714057

`record[A316723(A095666(A133263(n)))]`
-/

namespace A053800.P14701740252108714057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316723 (A095666 (A133263 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053800.P14701740252108714057

namespace A053800

/-- `record[A316723(A095666(A133263(n)))]` -/
def P14701740252108714057.Spec : Prop :=
  ∀ n, P14701740252108714057.a n = A053800 n

end A053800

/-!
# A053801: Number of basis partitions of n+36 with Durfee square size 6.

The programs for A053801, the canonical program `A053801.P5026300318195477411` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053801 has offset 0).

The definition of A053801 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053801.P5026300318195477411

`2*A091774(n)-A053800(n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A053801

/-- `2*A091774(n)-A053800(n)` -/
def P5026300318195477411.Spec : Prop :=
  ∀ n, P5026300318195477411.a n = A053801 n

theorem P5026300318195477411.correct : P5026300318195477411.Spec := by
  intro n
  simp only [A053801]

end A053801

/-! ## A053801.P10699208847808387300

`A316723(A056121(n)+21)`
-/

namespace A053801.P10699208847808387300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316723 (A056121 n + 21).toNat

end

end A053801.P10699208847808387300

namespace A053801

/-- `A316723(A056121(n)+21)` -/
def P10699208847808387300.Spec : Prop :=
  ∀ n, P10699208847808387300.a n = A053801 n

end A053801

/-! ## A053801.P13278992807407291118

`record[A316723(A155212(n)+1)]`
-/

namespace A053801.P13278992807407291118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316723 (A155212 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053801.P13278992807407291118

namespace A053801

/-- `record[A316723(A155212(n)+1)]` -/
def P13278992807407291118.Spec : Prop :=
  ∀ n, P13278992807407291118.a n = A053801 n

end A053801

/-! ## A053801.P7673590340129145678

`record[A316723(A055998(n+2)-4)]`
-/

namespace A053801.P7673590340129145678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316723 (A055998 (n + 2) - 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053801.P7673590340129145678

namespace A053801

/-- `record[A316723(A055998(n+2)-4)]` -/
def P7673590340129145678.Spec : Prop :=
  ∀ n, P7673590340129145678.a n = A053801 n

end A053801

/-! ## A053801.P10433527113822422883

`record[A316723(A007401(A052905(n)))]`
-/

namespace A053801.P10433527113822422883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316723 (A007401 (A052905 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053801.P10433527113822422883

namespace A053801

/-- `record[A316723(A007401(A052905(n)))]` -/
def P10433527113822422883.Spec : Prop :=
  ∀ n, P10433527113822422883.a n = A053801 n

end A053801

/-!
# A053802: Number of basis partitions of n+49 with Durfee square size 7.

The programs for A053802, there is no canonical definition to state claims against.
-/

/-! ## A053802.P15277301992994088868

`A316723(A155212(4+n))`
-/

namespace A053802.P15277301992994088868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316723 (A155212 (4 + n)).toNat

end

end A053802.P15277301992994088868

/-! ## A053802.P15140388263776388886

`A229219(A206604(n+1))`
-/

namespace A053802.P15140388263776388886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229219 (A206604 (n + 1)).toNat

end

end A053802.P15140388263776388886

/-! ## A053802.P2366620412414484342

`A116939(A048499(n))`
-/

namespace A053802.P2366620412414484342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116939 (A048499 n).toNat

end

end A053802.P2366620412414484342

/-! ## A053802.P13072047438490319280

`A111654(A277212(n))`
-/

namespace A053802.P13072047438490319280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111654 (A277212 n).toNat

end

end A053802.P13072047438490319280

/-!
# A053805: Expansion of (1 + x)^12 / (1 - x)^13.

The programs for A053805, the canonical program `A053805.P2188720576023365537` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053805 has offset 0).

The definition of A053805 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053805.P2188720576023365537

`∑[A035707(n)]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053805

/-- `∑[A035707(n)]` -/
def P2188720576023365537.Spec : Prop :=
  ∀ n, P2188720576023365537.a n = A053805 n

theorem P2188720576023365537.correct : P2188720576023365537.Spec := by
  intro n
  simp only [A053805]

end A053805

/-! ## A053805.P1471513796748853536

`A035708(n)-a(n-1)` with `a(0)=1`
-/

namespace A053805.P1471513796748853536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A035708 n - a (n - 1)

end

end A053805.P1471513796748853536

namespace A053805

/-- `A035708(n)-a(n-1)` -/
def P1471513796748853536.Spec : Prop :=
  ∀ n, P1471513796748853536.a n = A053805 n

end A053805

/-! ## A053805.P11851277686140343590

`A240876(n)+A035606(n)`
-/

namespace A053805.P11851277686140343590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240876 n + A035606 n

end

end A053805.P11851277686140343590

namespace A053805

/-- `A240876(n)+A035606(n)` -/
def P11851277686140343590.Spec : Prop :=
  ∀ n, P11851277686140343590.a n = A053805 n

end A053805

/-! ## A053805.P16120695947467414072

`A035606(n)+∑[A035706(n)]`
-/

namespace A053805.P16120695947467414072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035706 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035606 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053805.P16120695947467414072

namespace A053805

/-- `A035606(n)+∑[A035706(n)]` -/
def P16120695947467414072.Spec : Prop :=
  ∀ n, P16120695947467414072.a n = A053805 n

end A053805

/-! ## A053805.P5405930357061738238

`abs(∑[A033999(n)*A035708(n)])`
-/

namespace A053805.P5405930357061738238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A035708 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A053805.P5405930357061738238

namespace A053805

/-- `abs(∑[A033999(n)*A035708(n)])` -/
def P5405930357061738238.Spec : Prop :=
  ∀ n, P5405930357061738238.a n = A053805 n

end A053805

/-! ## A053805.P6316048937286284879

`(A035606(n+1)+A035606(n))/2`
-/

namespace A053805.P6316048937286284879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A035606 (n + 1) + A035606 n : ℚ) / 2

end

end A053805.P6316048937286284879

namespace A053805

/-- `(A035606(n+1)+A035606(n))/2` -/
def P6316048937286284879.Spec : Prop :=
  ∀ n, P6316048937286284879.a n = (A053805 n : ℚ)

end A053805

/-!
# A053806: Numbers where a gap begins in the sequence of squarefree numbers (A005117).

The programs for A053806, the canonical program `A053806.P2914688566939015278` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053806 has offset 1).

The definition of A053806 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A373415, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A053806.P2914688566939015278

`A373415(n+1)+1`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A053806

/-- `A373415(n+1)+1` -/
def P2914688566939015278.Spec : Prop :=
  ∀ n, P2914688566939015278.a n = A053806 (n + 1)

theorem P2914688566939015278.correct : P2914688566939015278.Spec := by
  intro n
  simp only [A053806, Nat.add_sub_cancel]

end A053806

/-! ## A053806.P12046481188297214749

`comp[n-A008966(n+1)]+2`
-/

namespace A053806.P12046481188297214749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A008966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A053806.P12046481188297214749

namespace A053806

/-- `comp[n-A008966(n+1)]+2` -/
def P12046481188297214749.Spec : Prop :=
  ∀ n, (P12046481188297214749.a n : ℤ) = A053806 (n + 1)

end A053806

/-! ## A053806.P8294359429613463375

`comp[n-A008683(n+1)²]+2`
-/

namespace A053806.P8294359429613463375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A008683 (n + 1) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A053806.P8294359429613463375

namespace A053806

/-- `comp[n-A008683(n+1)²]+2` -/
def P8294359429613463375.Spec : Prop :=
  ∀ n, (P8294359429613463375.a n : ℤ) = A053806 (n + 1)

end A053806

/-! ## A053806.P11547202329311978254

`eq[2, gcd(a(n-1)+1, A008683(n))]` with `a(0)=0`
-/

namespace A053806.P11547202329311978254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  Int.gcd (f2 (n - 1) + 1 : ℤ) (A008683 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A053806.P11547202329311978254

namespace A053806

/-- `eq[2, gcd(a(n-1)+1, A008683(n))]` -/
def P11547202329311978254.Spec : Prop :=
  ∀ n, (P11547202329311978254.a n : ℤ) = A053806 (n + 1)

end A053806

/-! ## A053806.P15317369093811089524

`A005117(A375930(n+1))+1`
-/

namespace A053806.P15317369093811089524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (A375930 (n + 1)).toNat + 1

end

end A053806.P15317369093811089524

namespace A053806

/-- `A005117(A375930(n+1))+1` -/
def P15317369093811089524.Spec : Prop :=
  ∀ n, P15317369093811089524.a n = A053806 (n + 1)

end A053806

/-! ## A053806.P14803387866247427655

`A120992(n+1)+A072284(n+1)`
-/

namespace A053806.P14803387866247427655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120992 (n + 1) + A072284 (n + 1)

end

end A053806.P14803387866247427655

namespace A053806

/-- `A120992(n+1)+A072284(n+1)` -/
def P14803387866247427655.Spec : Prop :=
  ∀ n, P14803387866247427655.a n = A053806 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14803387866247427655.correct : P14803387866247427655.Spec := by
  intro n
  simp only [A053806, Nat.add_sub_cancel, A053806.P14803387866247427655.a, A053806.P2914688566939015278.a, A072284, A072284.P10214590110291181418.f1, A072284.P10214590110291181418.a, A120992, A120992.P11139390425260994503.a, A373415, A373415.P15935449717397456572.a, A007913, A007913.P8131970495124731496.a, A070321, A070321.P7130479332265893626.a, A105570, A105570.P2580365927554311039.f1, A105570.P2580365927554311039.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053806

/-! ## A053806.P561888929921815490

`eq[A008683(n+1), A105570(n)]+1`
-/

namespace A053806.P561888929921815490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A053806.P561888929921815490

namespace A053806

/-- `eq[A008683(n+1), A105570(n)]+1` -/
def P561888929921815490.Spec : Prop :=
  ∀ n, (P561888929921815490.a n : ℤ) = A053806 (n + 1)

end A053806

/-! ## A053806.P5288676077300844423

`eq[A008966(n+1), A105570(n)]+1`
-/

namespace A053806.P5288676077300844423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A053806.P5288676077300844423

namespace A053806

/-- `eq[A008966(n+1), A105570(n)]+1` -/
def P5288676077300844423.Spec : Prop :=
  ∀ n, (P5288676077300844423.a n : ℤ) = A053806 (n + 1)

end A053806

/-! ## A053806.P7567836478009475928

`lt[A007424(n+1), A007424(n+2)]+2`
-/

namespace A053806.P7567836478009475928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007424 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007424 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 2

end

end A053806.P7567836478009475928

namespace A053806

/-- `lt[A007424(n+1), A007424(n+2)]+2` -/
def P7567836478009475928.Spec : Prop :=
  ∀ n, (P7567836478009475928.a n : ℤ) = A053806 (n + 1)

end A053806

/-! ## A053806.P18419438000120119081

`lt[A008966(n+2), A008966(n+1)]+2`
-/

namespace A053806.P18419438000120119081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 2

end

end A053806.P18419438000120119081

namespace A053806

/-- `lt[A008966(n+2), A008966(n+1)]+2` -/
def P18419438000120119081.Spec : Prop :=
  ∀ n, (P18419438000120119081.a n : ℤ) = A053806 (n + 1)

end A053806

/-! ## A053806.P5470582851069519396

`A072284(n+2)-A053797(n+1)`
-/

namespace A053806.P5470582851069519396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072284 (n + 2) - A053797 (n + 1)

end

end A053806.P5470582851069519396

namespace A053806

/-- `A072284(n+2)-A053797(n+1)` -/
def P5470582851069519396.Spec : Prop :=
  ∀ n, P5470582851069519396.a n = A053806 (n + 1)

end A053806

/-! ## A053806.P11383852537430594408

`eq[1, A378619(n+1)]+1`
-/

namespace A053806.P11383852537430594408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378619 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A053806.P11383852537430594408

namespace A053806

/-- `eq[1, A378619(n+1)]+1` -/
def P11383852537430594408.Spec : Prop :=
  ∀ n, (P11383852537430594408.a n : ℤ) = A053806 (n + 1)

end A053806

/-! ## A053806.P7925456994008053331

`record[∏{p}[lt[A007913(n+2), n]+1, #]]+1`
-/

namespace A053806.P7925456994008053331
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 2)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j < (f4 j : ℤ)) n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A053806.P7925456994008053331

namespace A053806

/-- `record[∏{p}[lt[A007913(n+2), n]+1, #]]+1` -/
def P7925456994008053331.Spec : Prop :=
  ∀ n, (P7925456994008053331.a n : ℤ) = A053806 (n + 1)

end A053806

/-! ## A053806.P9021852414422968656

`eq[A055615(n+1), A105570(n)]+1`
-/

namespace A053806.P9021852414422968656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055615 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A053806.P9021852414422968656

namespace A053806

/-- `eq[A055615(n+1), A105570(n)]+1` -/
def P9021852414422968656.Spec : Prop :=
  ∀ n, (P9021852414422968656.a n : ℤ) = A053806 (n + 1)

end A053806

/-! ## A053806.P9140855540960652057

`A162902(2*(1+n))`
-/

namespace A053806.P9140855540960652057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162902 (2 * (1 + n))

end

end A053806.P9140855540960652057

namespace A053806

/-- `A162902(2*(1+n))` -/
def P9140855540960652057.Spec : Prop :=
  ∀ n, P9140855540960652057.a n = A053806 (n + 1)

end A053806

/-! ## A053806.P4574787756767108811

`filter[A162902(n+2), A087049(#)]`
-/

namespace A053806.P4574787756767108811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162902 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A053806.P4574787756767108811

namespace A053806

/-- `filter[A162902(n+2), A087049(#)]` -/
def P4574787756767108811.Spec : Prop :=
  ∀ n, P4574787756767108811.a n = A053806 (n + 1)

end A053806

/-! ## A053806.P16092243817334819982

`∩[A013929(n+1), A162902(n+1)]`
-/

namespace A053806.P16092243817334819982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162902 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053806.P16092243817334819982

namespace A053806

/-- `∩[A013929(n+1), A162902(n+1)]` -/
def P16092243817334819982.Spec : Prop :=
  ∀ n, (P16092243817334819982.a n : ℤ) = A053806 (n + 1)

end A053806

/-! ## A053806.P14952561016596287096

`lt[A105570(n), A064727(n+1)]+1`
-/

namespace A053806.P14952561016596287096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064727 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A053806.P14952561016596287096

namespace A053806

/-- `lt[A105570(n), A064727(n+1)]+1` -/
def P14952561016596287096.Spec : Prop :=
  ∀ n, (P14952561016596287096.a n : ℤ) = A053806 (n + 1)

end A053806

/-! ## A053806.P3476240388858653689

`eq[2, A285718(1+n)]`
-/

namespace A053806.P3476240388858653689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285718 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A053806.P3476240388858653689

namespace A053806

/-- `eq[2, A285718(1+n)]` -/
def P3476240388858653689.Spec : Prop :=
  ∀ n, (P3476240388858653689.a n : ℤ) = A053806 (n + 1)

end A053806

/-! ## A053806.P2268394616556584354

`eq[1, A365196(n)]+2`
-/

namespace A053806.P2268394616556584354
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365196 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A053806.P2268394616556584354

namespace A053806

/-- `eq[1, A365196(n)]+2` -/
def P2268394616556584354.Spec : Prop :=
  ∀ n, (P2268394616556584354.a n : ℤ) = A053806 (n + 1)

end A053806

/-!
# A053807: a(n) = Sum_{k=1..n, n mod k = 1} k^2.

The programs for A053807, the canonical program `A053807.P8279996099446650601` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053807 has offset 1).

The definition of A053807 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053807.P8279996099446650601

`∑{d}[n, (#%#²)²]`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A053807

/-- `∑{d}[n, (#%#²)²]` -/
def P8279996099446650601.Spec : Prop :=
  ∀ n, (P8279996099446650601.a n : ℤ) = A053807 (n + 1)

theorem P8279996099446650601.correct : P8279996099446650601.Spec := by
  intro n
  simp only [A053807, Nat.add_sub_cancel]

end A053807

/-! ## A053807.P11685781813403218913

`∑{d}[n, #²-C(#, n)]`
-/

namespace A053807.P11685781813403218913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((d ^ 2 : ℤ) - (Nat.choose d n : ℤ))

end

end A053807.P11685781813403218913

namespace A053807

/-- `∑{d}[n, #²-C(#, n)]` -/
def P11685781813403218913.Spec : Prop :=
  ∀ n, P11685781813403218913.a n = A053807 (n + 1)

end A053807

/-! ## A053807.P8479662877880138151

`∑{d}[round(sqrt(n²+1)), #²]-1`
-/

namespace A053807.P8479662877880138151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ 2 : ℕ) : ℤ) - 1

end

end A053807.P8479662877880138151

namespace A053807

/-- `∑{d}[round(sqrt(n²+1)), #²]-1` -/
def P8479662877880138151.Spec : Prop :=
  ∀ n, P8479662877880138151.a n = A053807 (n + 1)

end A053807

/-! ## A053807.P17952544344214540431

`∑{d}[n, A087156(#)²]`
-/

namespace A053807.P17952544344214540431
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A087156 d ^ 2

end

end A053807.P17952544344214540431

namespace A053807

/-- `∑{d}[n, A087156(#)²]` -/
def P17952544344214540431.Spec : Prop :=
  ∀ n, P17952544344214540431.a n = A053807 (n + 1)

end A053807

/-! ## A053807.P1932678697657474124

`A057428(n)+∑{d}[n, #²]`
-/

namespace A053807.P1932678697657474124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + ((∑ d ∈ Nat.divisors (f1 n), d ^ 2 : ℕ) : ℤ)

end

end A053807.P1932678697657474124

namespace A053807

/-- `A057428(n)+∑{d}[n, #²]` -/
def P1932678697657474124.Spec : Prop :=
  ∀ n, P1932678697657474124.a n = A053807 (n + 1)

end A053807

/-! ## A053807.P17866659352972959762

`A001157(A028310(n))-1`
-/

namespace A053807.P17866659352972959762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001157 (A028310 n).toNat - 1

end

end A053807.P17866659352972959762

namespace A053807

/-- `A001157(A028310(n))-1` -/
def P17866659352972959762.Spec : Prop :=
  ∀ n, P17866659352972959762.a n = A053807 (n + 1)

end A053807

/-! ## A053807.P12673333960497627973

`A001157(A000007(n)+n)-1`
-/

namespace A053807.P12673333960497627973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001157 (A000007 n + (n : ℤ)).toNat - 1

end

end A053807.P12673333960497627973

namespace A053807

/-- `A001157(A000007(n)+n)-1` -/
def P12673333960497627973.Spec : Prop :=
  ∀ n, P12673333960497627973.a n = A053807 (n + 1)

end A053807

/-! ## A053807.P8878284504261665430

`A001157(A004277(n)-n)-1`
-/

namespace A053807.P8878284504261665430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001157 (A004277 n - (n : ℤ)).toNat - 1

end

end A053807.P8878284504261665430

namespace A053807

/-- `A001157(A004277(n)-n)-1` -/
def P8878284504261665430.Spec : Prop :=
  ∀ n, P8878284504261665430.a n = A053807 (n + 1)

end A053807

/-! ## A053807.P18383167068177905879

`∑{d}[n, A000290(A000096(#)%A000217(#))]`
-/

namespace A053807.P18383167068177905879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000290 (Int.tmod (A000096 d) (A000217 d)).toNat

end

end A053807.P18383167068177905879

namespace A053807

/-- `∑{d}[n, A000290(A000096(#)%A000217(#))]` -/
def P18383167068177905879.Spec : Prop :=
  ∀ n, P18383167068177905879.a n = A053807 (n + 1)

end A053807

/-! ## A053807.P5562267706354452388

`∑{d}[n, A105570(#²)]`
-/

namespace A053807.P5562267706354452388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A105570 (d ^ 2)

end

end A053807.P5562267706354452388

namespace A053807

/-- `∑{d}[n, A105570(#²)]` -/
def P5562267706354452388.Spec : Prop :=
  ∀ n, P5562267706354452388.a n = A053807 (n + 1)

end A053807

/-! ## A053807.P9477875978943983821

`A008683(A247650(n))+∑{d}[n, #²]-1`
-/

namespace A053807.P9477875978943983821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A247650 n).toNat + (((∑ d ∈ Nat.divisors (f1 n), d ^ 2 : ℕ) : ℤ) - 1)

end

end A053807.P9477875978943983821

namespace A053807

/-- `A008683(A247650(n))+∑{d}[n, #²]-1` -/
def P9477875978943983821.Spec : Prop :=
  ∀ n, P9477875978943983821.a n = A053807 (n + 1)

end A053807

/-! ## A053807.P15085546349365771202

`A071326(A253909(n))`
-/

namespace A053807.P15085546349365771202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071326 (A253909 n).toNat

end

end A053807.P15085546349365771202

namespace A053807

/-- `A071326(A253909(n))` -/
def P15085546349365771202.Spec : Prop :=
  ∀ n, P15085546349365771202.a n = A053807 (n + 1)

end A053807

/-! ## A053807.P15787755784616316663

`∑{d}[n, A087156(#²)]`
-/

namespace A053807.P15787755784616316663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A087156 (d ^ 2)

end

end A053807.P15787755784616316663

namespace A053807

/-- `∑{d}[n, A087156(#²)]` -/
def P15787755784616316663.Spec : Prop :=
  ∀ n, P15787755784616316663.a n = A053807 (n + 1)

end A053807

/-!
# A053808: Partial sums of A001891.

The programs for A053808, the canonical program `A053808.P4399199294801208470` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053808 has offset 0).

The definition of A053808 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A053808.P4399199294801208470

`a(n-1)+a(n-2)+(n+1)²` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A053808

/-- `a(n-1)+a(n-2)+(n+1)²` -/
def P4399199294801208470.Spec : Prop :=
  ∀ n, (P4399199294801208470.a n : ℤ) = A053808 n

theorem P4399199294801208470.correct : P4399199294801208470.Spec := by
  intro n
  simp only [A053808]

end A053808

/-! ## A053808.P3804570925444574047

`A000045(n+8)-(n²+8*n+20)`
-/

namespace A053808.P3804570925444574047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 8) - (n ^ 2 + 8 * n + 20 : ℤ)

end

end A053808.P3804570925444574047

namespace A053808

/-- `A000045(n+8)-(n²+8*n+20)` -/
def P3804570925444574047.Spec : Prop :=
  ∀ n, P3804570925444574047.a n = A053808 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3804570925444574047.correct : P3804570925444574047.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053808] [A053808.P3804570925444574047.a, A053808.P4399199294801208470.a] [A000045, A000045.P11838749114346432762.a]

end A053808

/-! ## A053808.P394607815718369543

`ogf((1+x)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A053808.P394607815718369543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -4, 5, -1, -2, 1] n

end

end A053808.P394607815718369543

namespace A053808

/-- `ogf((1+x)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P394607815718369543.Spec : Prop :=
  ∀ n, P394607815718369543.a n = A053808 n

/-- Found by the tactic `generating_function`. -/
theorem P394607815718369543.correct : P394607815718369543.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A053808, Nat.add_sub_cancel, A053808.P394607815718369543.a, A053808.P4399199294801208470.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A053808

/-! ## A053808.P10770031412202422051

`∑[∑[ogf((1+x)/(1-2x+x^3))]]`
-/

namespace A053808.P10770031412202422051
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -2, 0, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053808.P10770031412202422051

namespace A053808

/-- `∑[∑[ogf((1+x)/(1-2x+x^3))]]` -/
def P10770031412202422051.Spec : Prop :=
  ∀ n, P10770031412202422051.a n = A053808 n

end A053808

/-! ## A053808.P15497416405599009325

`∑[∑[floor(ϕ*(a(n-1)+1))]]` with `a(0)=1`
-/

namespace A053808.P15497416405599009325
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  ⌊Real.goldenRatio * (f2 (n - 1) + 1 : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053808.P15497416405599009325

namespace A053808

/-- `∑[∑[floor(ϕ*(a(n-1)+1))]]` -/
def P15497416405599009325.Spec : Prop :=
  ∀ n, P15497416405599009325.a n = A053808 n

end A053808

/-! ## A053808.P18271547280599582108

`∑[∑[∑[a(n-1)+a(n-2)]]]` with `a(0)=1, a(1)=2`
-/

namespace A053808.P18271547280599582108
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f3 =>
  f3 (n - 1) + f3 (n - 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053808.P18271547280599582108

namespace A053808

/-- `∑[∑[∑[a(n-1)+a(n-2)]]]` -/
def P18271547280599582108.Spec : Prop :=
  ∀ n, (P18271547280599582108.a n : ℤ) = A053808 n

end A053808

/-! ## A053808.P7735411766818918787

`A163250(n+2)`
-/

namespace A053808.P7735411766818918787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163250 (n + 2)

end

end A053808.P7735411766818918787

namespace A053808

/-- `A163250(n+2)` -/
def P7735411766818918787.Spec : Prop :=
  ∀ n, P7735411766818918787.a n = A053808 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7735411766818918787.correct : P7735411766818918787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053808] [A053808.P7735411766818918787.a, A053808.P4399199294801208470.a] [A163250, A163250.P709852108617925705.a, A000045, A000045.P11838749114346432762.a]

end A053808

/-! ## A053808.P5680371340439690180

`∑[A001891(n+1)]`
-/

namespace A053808.P5680371340439690180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053808.P5680371340439690180

namespace A053808

/-- `∑[A001891(n+1)]` -/
def P5680371340439690180.Spec : Prop :=
  ∀ n, P5680371340439690180.a n = A053808 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5680371340439690180.correct : P5680371340439690180.Spec := by
  sequence_tactic Tactics.window7_closers_references [A053808] [A053808.P5680371340439690180.f1, A053808.P5680371340439690180.a, A053808.P4399199294801208470.a] [A001891, A001891.P1203612219658713837.a]

end A053808

/-! ## A053808.P9304769527592494284

`record[A163250(abs(2-n))]`
-/

namespace A053808.P9304769527592494284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163250 |2 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053808.P9304769527592494284

namespace A053808

/-- `record[A163250(abs(2-n))]` -/
def P9304769527592494284.Spec : Prop :=
  ∀ n, P9304769527592494284.a n = A053808 n

end A053808

/-! ## A053808.P6996948417402211864

`∑[∑[A001911(n+1)]]`
-/

namespace A053808.P6996948417402211864
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053808.P6996948417402211864

namespace A053808

/-- `∑[∑[A001911(n+1)]]` -/
def P6996948417402211864.Spec : Prop :=
  ∀ n, P6996948417402211864.a n = A053808 n

end A053808

/-! ## A053808.P10434183321941846349

`∑[∑[A020701(n)-2]]`
-/

namespace A053808.P10434183321941846349
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 n - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053808.P10434183321941846349

namespace A053808

/-- `∑[∑[A020701(n)-2]]` -/
def P10434183321941846349.Spec : Prop :=
  ∀ n, P10434183321941846349.a n = A053808 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10434183321941846349.correct : P10434183321941846349.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053808] [A053808.P10434183321941846349.f2, A053808.P10434183321941846349.f1, A053808.P10434183321941846349.a, A053808.P4399199294801208470.a] [A020701, A020701.P3023773977330208485.a]

end A053808

/-! ## A053808.P16883305057379326896

`∑[∑[A355019(2*n)]]`
-/

namespace A053808.P16883305057379326896
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355019 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053808.P16883305057379326896

namespace A053808

/-- `∑[∑[A355019(2*n)]]` -/
def P16883305057379326896.Spec : Prop :=
  ∀ n, P16883305057379326896.a n = A053808 n

end A053808

/-! ## A053808.P3879478581474438301

`∑[∑[∑[A000045(n+2)]]]`
-/

namespace A053808.P3879478581474438301
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053808.P3879478581474438301

namespace A053808

/-- `∑[∑[∑[A000045(n+2)]]]` -/
def P3879478581474438301.Spec : Prop :=
  ∀ n, P3879478581474438301.a n = A053808 n

end A053808

/-! ## A053808.P14697652284699230101

`∑[∑[∑[A212804(n+3)]]]`
-/

namespace A053808.P14697652284699230101
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053808.P14697652284699230101

namespace A053808

/-- `∑[∑[∑[A212804(n+3)]]]` -/
def P14697652284699230101.Spec : Prop :=
  ∀ n, P14697652284699230101.a n = A053808 n

end A053808

/-! ## A053808.P8729650116538800939

`∑[∑[∑[A324969(n+3)]]]`
-/

namespace A053808.P8729650116538800939
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324969 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053808.P8729650116538800939

namespace A053808

/-- `∑[∑[∑[A324969(n+3)]]]` -/
def P8729650116538800939.Spec : Prop :=
  ∀ n, P8729650116538800939.a n = A053808 n

end A053808

/-! ## A053808.P8979520082904792858

`∑[∑[∑[A096748(2*n)]]]`
-/

namespace A053808.P8979520082904792858
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096748 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053808.P8979520082904792858

namespace A053808

/-- `∑[∑[∑[A096748(2*n)]]]` -/
def P8979520082904792858.Spec : Prop :=
  ∀ n, P8979520082904792858.a n = A053808 n

end A053808

/-! ## A053808.P329619128282307671

`∑[∑[A020695(n+1)-2]]`
-/

namespace A053808.P329619128282307671
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 (n + 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053808.P329619128282307671

namespace A053808

/-- `∑[∑[A020695(n+1)-2]]` -/
def P329619128282307671.Spec : Prop :=
  ∀ n, P329619128282307671.a n = A053808 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P329619128282307671.correct : P329619128282307671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053808] [A053808.P329619128282307671.f2, A053808.P329619128282307671.f1, A053808.P329619128282307671.a, A053808.P4399199294801208470.a] [A020695, A020695.P5292720263086745780.a]

end A053808

/-! ## A053808.P9705838659328118452

`∑[∑[A006327(n+4)+1]]`
-/

namespace A053808.P9705838659328118452
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006327 (n + 4) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053808.P9705838659328118452

namespace A053808

/-- `∑[∑[A006327(n+4)+1]]` -/
def P9705838659328118452.Spec : Prop :=
  ∀ n, P9705838659328118452.a n = A053808 n

end A053808

/-! ## A053808.P7594483010199387256

`∑[∑[A071679(n+2)-2]]`
-/

namespace A053808.P7594483010199387256
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071679 (n + 2) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053808.P7594483010199387256

namespace A053808

/-- `∑[∑[A071679(n+2)-2]]` -/
def P7594483010199387256.Spec : Prop :=
  ∀ n, P7594483010199387256.a n = A053808 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7594483010199387256.correct : P7594483010199387256.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053808] [A053808.P7594483010199387256.f2, A053808.P7594483010199387256.f1, A053808.P7594483010199387256.a, A053808.P4399199294801208470.a] [A071679, A071679.P9681515211929280395.a]

end A053808

/-! ## A053808.P6009163614119804667

`∑[∑[A226538(2*n+1)]]`
-/

namespace A053808.P6009163614119804667
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226538 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053808.P6009163614119804667

namespace A053808

/-- `∑[∑[A226538(2*n+1)]]` -/
def P6009163614119804667.Spec : Prop :=
  ∀ n, P6009163614119804667.a n = A053808 n

end A053808

/-!
# A053809: Second partial sums of A001891.

The programs for A053809, the canonical program `A053809.P12844977744863733651` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053809 has offset 0).

The definition of A053809 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A053809.P12844977744863733651

`a(n-1)+a(n-2)+(2*n+3)*C(n+2, 2)/3` with `a(0)=1, a(1)=6`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A053809

/-- `a(n-1)+a(n-2)+(2*n+3)*C(n+2, 2)/3` -/
def P12844977744863733651.Spec : Prop :=
  ∀ n, P12844977744863733651.a n = (A053809 n : ℚ)

end A053809

/-! ## A053809.P12150198494974452904

`A000045(n+10)-(2*n^3+27*n²+145*n+324)/6`
-/

namespace A053809.P12150198494974452904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 10) : ℚ) - (2 * n ^ 3 + 27 * n ^ 2 + 145 * n + 324 : ℚ) / 6

end

end A053809.P12150198494974452904

namespace A053809

/-- `A000045(n+10)-(2*n^3+27*n²+145*n+324)/6` -/
def P12150198494974452904.Spec : Prop :=
  ∀ n, P12150198494974452904.a n = (A053809 n : ℚ)

end A053809

/-! ## A053809.P7799087792037333460

`ogf((1+x)/(1-5x+9x^2-6x^3-x^4+3x^5-x^6))`
-/

namespace A053809.P7799087792037333460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -5, 9, -6, -1, 3, -1] n

end

end A053809.P7799087792037333460

namespace A053809

/-- `ogf((1+x)/(1-5x+9x^2-6x^3-x^4+3x^5-x^6))` -/
def P7799087792037333460.Spec : Prop :=
  ∀ n, P7799087792037333460.a n = A053809 n

end A053809

/-! ## A053809.P9391640125867969335

`∑[∑[∑[ogf((1+x)/(1-2x+x^3))]]]`
-/

namespace A053809.P9391640125867969335
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -2, 0, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053809.P9391640125867969335

namespace A053809

/-- `∑[∑[∑[ogf((1+x)/(1-2x+x^3))]]]` -/
def P9391640125867969335.Spec : Prop :=
  ∀ n, P9391640125867969335.a n = A053809 n

end A053809

/-! ## A053809.P4690573664122324179

`∑[∑[∑[∑[a(n-1)+a(n-2)]]]]` with `a(0)=1, a(1)=2`
-/

namespace A053809.P4690573664122324179
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f4 =>
  f4 (n - 1) + f4 (n - 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053809.P4690573664122324179

namespace A053809

/-- `∑[∑[∑[∑[a(n-1)+a(n-2)]]]]` -/
def P4690573664122324179.Spec : Prop :=
  ∀ n, (P4690573664122324179.a n : ℤ) = A053809 n

end A053809

/-! ## A053809.P3279824770238877020

`∑[A053808(n)]`
-/

namespace A053809.P3279824770238877020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053808 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053809.P3279824770238877020

namespace A053809

/-- `∑[A053808(n)]` -/
def P3279824770238877020.Spec : Prop :=
  ∀ n, P3279824770238877020.a n = A053809 n

end A053809

/-! ## A053809.P3758816438630849273

`∑[A163250(n+2)]`
-/

namespace A053809.P3758816438630849273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163250 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053809.P3758816438630849273

namespace A053809

/-- `∑[A163250(n+2)]` -/
def P3758816438630849273.Spec : Prop :=
  ∀ n, P3758816438630849273.a n = A053809 n

end A053809

/-! ## A053809.P7659227186980986797

`∑[∑[A001891(n+1)]]`
-/

namespace A053809.P7659227186980986797
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053809.P7659227186980986797

namespace A053809

/-- `∑[∑[A001891(n+1)]]` -/
def P7659227186980986797.Spec : Prop :=
  ∀ n, P7659227186980986797.a n = A053809 n

end A053809

/-! ## A053809.P6970204913169692869

`∑[∑[∑[A001911(n+1)]]]`
-/

namespace A053809.P6970204913169692869
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053809.P6970204913169692869

namespace A053809

/-- `∑[∑[∑[A001911(n+1)]]]` -/
def P6970204913169692869.Spec : Prop :=
  ∀ n, P6970204913169692869.a n = A053809 n

end A053809

/-! ## A053809.P5377063448171761016

`∑[∑[∑[∑[A000045(n+2)]]]]`
-/

namespace A053809.P5377063448171761016
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053809.P5377063448171761016

namespace A053809

/-- `∑[∑[∑[∑[A000045(n+2)]]]]` -/
def P5377063448171761016.Spec : Prop :=
  ∀ n, P5377063448171761016.a n = A053809 n

end A053809

/-! ## A053809.P2665013219459835945

`∑[∑[∑[A226538(2*n+1)]]]`
-/

namespace A053809.P2665013219459835945
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226538 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053809.P2665013219459835945

namespace A053809

/-- `∑[∑[∑[A226538(2*n+1)]]]` -/
def P2665013219459835945.Spec : Prop :=
  ∀ n, P2665013219459835945.a n = A053809 n

end A053809

/-! ## A053809.P16029458114097849941

`∑[A023652(n+2)-(n+2)²]`
-/

namespace A053809.P16029458114097849941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023652 (n + 2) - ((n + 2) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053809.P16029458114097849941

namespace A053809

/-- `∑[A023652(n+2)-(n+2)²]` -/
def P16029458114097849941.Spec : Prop :=
  ∀ n, P16029458114097849941.a n = A053809 n

end A053809

/-! ## A053809.P8222010449397166678

`A014166(n+1)+A014166(n)`
-/

namespace A053809.P8222010449397166678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014166 (n + 1) + A014166 n

end

end A053809.P8222010449397166678

namespace A053809

/-- `A014166(n+1)+A014166(n)` -/
def P8222010449397166678.Spec : Prop :=
  ∀ n, P8222010449397166678.a n = A053809 n

end A053809

/-! ## A053809.P725946197408627913

`∑[A014162(n+1)+A014162(n)]`
-/

namespace A053809.P725946197408627913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014162 (n + 1) + A014162 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053809.P725946197408627913

namespace A053809

/-- `∑[A014162(n+1)+A014162(n)]` -/
def P725946197408627913.Spec : Prop :=
  ∀ n, P725946197408627913.a n = A053809 n

end A053809

/-! ## A053809.P11145017744773933336

`A054469(n+1)-(A054469(n)+A053808(n+1))`
-/

namespace A053809.P11145017744773933336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054469 (n + 1) - (A054469 n + A053808 (n + 1))

end

end A053809.P11145017744773933336

namespace A053809

/-- `A054469(n+1)-(A054469(n)+A053808(n+1))` -/
def P11145017744773933336.Spec : Prop :=
  ∀ n, P11145017744773933336.a n = A053809 n

end A053809

/-! ## A053809.P2776332029230213625

`∑[A213566(∑[n]+1)]`
-/

namespace A053809.P2776332029230213625
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213566 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053809.P2776332029230213625

namespace A053809

/-- `∑[A213566(∑[n]+1)]` -/
def P2776332029230213625.Spec : Prop :=
  ∀ n, P2776332029230213625.a n = A053809 n

end A053809

/-! ## A053809.P4251980541175871367

`∑[A213590(∑[n]+1)]`
-/

namespace A053809.P4251980541175871367
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213590 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A053809.P4251980541175871367

namespace A053809

/-- `∑[A213590(∑[n]+1)]` -/
def P4251980541175871367.Spec : Prop :=
  ∀ n, P4251980541175871367.a n = A053809 n

end A053809

/-!
# A053810: Numbers of the form p^e where both p and e are prime numbers.

The programs for A053810, there is no canonical definition to state claims against.
-/

/-! ## A053810.P451233847884361468

`A053811(n+1)^A053812(n+1)`
-/

namespace A053810.P451233847884361468
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053811 (n + 1) : ℚ) ^ (A053812 (n + 1) : ℤ)

end

end A053810.P451233847884361468

/-! ## A053810.P2136673444478812756

`A053811(n+1)^p?[A025477(n+1)]`
-/

namespace A053810.P2136673444478812756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025477 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053811 (n + 1) : ℚ) ^ (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℤ)

end

end A053810.P2136673444478812756

/-! ## A053810.P11111200618585808644

`A062780(n)+a(n-1)` with `a(0)=4`
-/

namespace A053810.P11111200618585808644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A062780 n + a (n - 1)

end

end A053810.P11111200618585808644

/-! ## A053810.P10822159758771699696

`∩[A025475(n+1), A093771(n+1)]`
-/

namespace A053810.P10822159758771699696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053810.P10822159758771699696

/-! ## A053810.P14536903302170358847

`∩[A073540(n+1), A093771(n+1)]`
-/

namespace A053810.P14536903302170358847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053810.P14536903302170358847

/-! ## A053810.P7119888613921160827

`∩[A093771(n+1), A134612(n+1)]`
-/

namespace A053810.P7119888613921160827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093771 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134612 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053810.P7119888613921160827

/-! ## A053810.P5438002392418208651

`∩[A093771(n+1), A246547(n+1)]`
-/

namespace A053810.P5438002392418208651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093771 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053810.P5438002392418208651

/-! ## A053810.P11162301995765426834

`A053811(n+1)^p?[A076399(n+1)]`
-/

namespace A053810.P11162301995765426834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076399 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053811 (n + 1) : ℚ) ^ (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℤ)

end

end A053810.P11162301995765426834

/-! ## A053810.P3787547434586372694

`A053811(n+1)^p?[A025479(n+1)*A076398(n+1)]`
-/

namespace A053810.P3787547434586372694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025479 (n + 1) * A076398 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053811 (n + 1) : ℚ) ^ (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℤ)

end

end A053810.P3787547434586372694

/-! ## A053810.P3587717396817379931

`∩[A056166(n+1), A134612(n+1)]`
-/

namespace A053810.P3587717396817379931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056166 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134612 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053810.P3587717396817379931

/-! ## A053810.P7523961710488017205

`∩[A056166(n+1), A246547(n+1)]`
-/

namespace A053810.P7523961710488017205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056166 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053810.P7523961710488017205

/-! ## A053810.P7063904466163222861

`∩[A056166(n+1), A306531(n+1)]`
-/

namespace A053810.P7063904466163222861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056166 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306531 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053810.P7063904466163222861

/-! ## A053810.P10353866293020159489

`∩[A056166(n+1), A119492(n+1)]`
-/

namespace A053810.P10353866293020159489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056166 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119492 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053810.P10353866293020159489

/-! ## A053810.P11610432424552840276

`∩[A093771(n+1), A119492(n+1)]`
-/

namespace A053810.P11610432424552840276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093771 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119492 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053810.P11610432424552840276

/-! ## A053810.P6106060954526241996

`∩[A001597(n+1), A114129(n+1)]`
-/

namespace A053810.P6106060954526241996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114129 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053810.P6106060954526241996

/-! ## A053810.P2849303864405220203

`∩[A025475(n+1), A114129(n+1)]`
-/

namespace A053810.P2849303864405220203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114129 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053810.P2849303864405220203

/-! ## A053810.P7406790594593337490

`∩[A072777(n+1), A114129(n+1)]`
-/

namespace A053810.P7406790594593337490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072777 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114129 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053810.P7406790594593337490

/-! ## A053810.P6520984873394697267

`∩[A076292(n+1), A114129(n+1)]`
-/

namespace A053810.P6520984873394697267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076292 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114129 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053810.P6520984873394697267

/-! ## A053810.P9424399828814957538

`∩[A093771(n+1), A114129(n+1)]`
-/

namespace A053810.P9424399828814957538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093771 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114129 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053810.P9424399828814957538

/-!
# A053811: Primes (in order) occurring in A053810.

The programs for A053811, there is no canonical definition to state claims against.
-/

/-! ## A053811.P15524328111089098588

`A053810(n+1)^(1/A053812(n+1))`
-/

namespace A053811.P15524328111089098588
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053810 (n + 1) : ℝ) ^ (1 / (A053812 (n + 1) : ℚ) : ℝ)

end

end A053811.P15524328111089098588

/-! ## A053811.P7389440581083622210

`A006530(A053810(n+1))`
-/

namespace A053811.P7389440581083622210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A053810 (n + 1)).toNat

end

end A053811.P7389440581083622210

/-! ## A053811.P17453286343273275959

`A020639(A053810(n+1))`
-/

namespace A053811.P17453286343273275959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A053810 (n + 1)).toNat

end

end A053811.P17453286343273275959

/-! ## A053811.P15774868214272224210

`root(A053810(n+1), A053812(n+1))`
-/

namespace A053811.P15774868214272224210
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053810 (n + 1) : ℝ) ^ (1 / (A053812 (n + 1) : ℝ))

end

end A053811.P15774868214272224210

/-! ## A053811.P5850158809906742543

`p?[A072813(n+1)]`
-/

namespace A053811.P5850158809906742543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072813 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053811.P5850158809906742543

/-! ## A053811.P9723678630648910938

`p?[A395562(n+1)]`
-/

namespace A053811.P9723678630648910938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395562 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053811.P9723678630648910938

/-! ## A053811.P12974815263265514687

`filter[A072813(n+1), A010051(#)]`
-/

namespace A053811.P12974815263265514687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072813 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A053811.P12974815263265514687

/-! ## A053811.P15368786915930521217

`filter[A395562(n+1), A010051(#)]`
-/

namespace A053811.P15368786915930521217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395562 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A053811.P15368786915930521217

/-! ## A053811.P1432474398952141015

`filter[A395562(n+1), A069513(#)]`
-/

namespace A053811.P1432474398952141015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395562 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A053811.P1432474398952141015

/-! ## A053811.P18374733083087945712

`filter[A395562(n+1), A302777(#)]`
-/

namespace A053811.P18374733083087945712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395562 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A302777 (f1 j).toNat = 1) n)

end

end A053811.P18374733083087945712

/-! ## A053811.P7545104680115629618

`filter[A395562(n+1), A353817(#)]`
-/

namespace A053811.P7545104680115629618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395562 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353817 (f1 j).toNat = 1) n)

end

end A053811.P7545104680115629618

/-! ## A053811.P2786530212718465684

`filter[A072813(n+2), A080339(#)]`
-/

namespace A053811.P2786530212718465684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072813 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A053811.P2786530212718465684

/-! ## A053811.P2640586796187418738

`filter[A395562(n+2), A010055(#)]`
-/

namespace A053811.P2640586796187418738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395562 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A053811.P2640586796187418738

/-! ## A053811.P9999764092341945090

`filter[A395562(n+2), A080339(#)]`
-/

namespace A053811.P9999764092341945090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395562 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A053811.P9999764092341945090

/-! ## A053811.P15417700109967758730

`filter[A395562(n+2), A174897(#)]`
-/

namespace A053811.P15417700109967758730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395562 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A053811.P15417700109967758730

/-! ## A053811.P11474059821910370391

`filter[A395562(n+2), A345950(#)]`
-/

namespace A053811.P11474059821910370391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395562 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A053811.P11474059821910370391

/-! ## A053811.P12349426856839166062

`filter[A395562(n+2), A355937(#)]`
-/

namespace A053811.P12349426856839166062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395562 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355937 (f1 j).toNat = 1) n)

end

end A053811.P12349426856839166062

/-! ## A053811.P17845185518074133850

`root(A053810(n+1), p?[A076399(n+1)])`
-/

namespace A053811.P17845185518074133850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076399 (n + 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053810 (n + 1) : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A053811.P17845185518074133850

/-! ## A053811.P12248185022359186124

`p?[A001222(A025479(n+1))*A025478(n+1)]`
-/

namespace A053811.P12248185022359186124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A025479 (n + 1)).toNat * A025478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053811.P12248185022359186124

/-! ## A053811.P18344648437601815855

`p?[A025478(n+1)*A107286(A076399(n+1))]`
-/

namespace A053811.P18344648437601815855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025478 (n + 1) * A107286 (A076399 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053811.P18344648437601815855

/-!
# A053812: Exponents occurring in A053810.

The programs for A053812, there is no canonical definition to state claims against.
-/

/-! ## A053812.P7031513173805594308

`log(A053810(n+1))/log(A053811(n+1))`
-/

namespace A053812.P7031513173805594308
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A053810 (n + 1) : ℝ) / Real.log (A053811 (n + 1) : ℝ)

end

end A053812.P7031513173805594308

/-! ## A053812.P1038272151920958269

`A001222(A053810(n+1))`
-/

namespace A053812.P1038272151920958269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A053810 (n + 1)).toNat

end

end A053812.P1038272151920958269

/-! ## A053812.P2078967359222172615

`val(A053810(n+1), A053811(n+1))`
-/

namespace A053812.P2078967359222172615
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A053810 (n + 1)).toNat (A053811 (n + 1)).toNat

end

end A053812.P2078967359222172615

/-! ## A053812.P3430266217849044242

`p?[A025477(n+1)]`
-/

namespace A053812.P3430266217849044242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025477 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053812.P3430266217849044242

/-! ## A053812.P15286709989416058658

`filter[A025477(n+2), A010051(#)]`
-/

namespace A053812.P15286709989416058658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025477 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A053812.P15286709989416058658

/-! ## A053812.P8930323539065027577

`filter[A025477(n+2), A080339(#)]`
-/

namespace A053812.P8930323539065027577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025477 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A053812.P8930323539065027577

/-! ## A053812.P7470857424948735723

`p?[A076399(n+1)]`
-/

namespace A053812.P7470857424948735723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076399 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053812.P7470857424948735723

/-! ## A053812.P15056488772922200605

`p?[A076400(n+1)-1]`
-/

namespace A053812.P15056488772922200605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076400 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053812.P15056488772922200605

/-! ## A053812.P14594919851635542521

`filter[A076399(n+2), A010051(#)]`
-/

namespace A053812.P14594919851635542521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076399 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A053812.P14594919851635542521

/-! ## A053812.P579332990902805119

`filter[A076399(n+2), A080339(#)]`
-/

namespace A053812.P579332990902805119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076399 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A053812.P579332990902805119

/-! ## A053812.P9067630377782032728

`filter[A076399(n+2), A252233(#)]`
-/

namespace A053812.P9067630377782032728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076399 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A252233 (f1 j).toNat = 1) n)

end

end A053812.P9067630377782032728

/-! ## A053812.P16592259595492406998

`filter[A076399(n+2), A358751(#)]`
-/

namespace A053812.P16592259595492406998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076399 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A053812.P16592259595492406998

/-! ## A053812.P7086542334223161764

`p?[A025479(n+1)*A076398(n+1)]`
-/

namespace A053812.P7086542334223161764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025479 (n + 1) * A076398 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053812.P7086542334223161764

/-! ## A053812.P14318880126352118668

`p?[A001222(A025478(n+1))*A025479(n+1)]`
-/

namespace A053812.P14318880126352118668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A025478 (n + 1)).toNat * A025479 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053812.P14318880126352118668

/-! ## A053812.P10343603336256564541

`p?[A370328(n+1)]`
-/

namespace A053812.P10343603336256564541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370328 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053812.P10343603336256564541

/-! ## A053812.P17571529862626816482

`filter[A370328(n+1), A010051(#)]`
-/

namespace A053812.P17571529862626816482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370328 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A053812.P17571529862626816482

/-! ## A053812.P1260907471766393409

`filter[A370328(n+2), A080339(#)]`
-/

namespace A053812.P1260907471766393409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370328 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A053812.P1260907471766393409

/-! ## A053812.P8514626335858841884

`∑{e}[A053810(n+1), #]`
-/

namespace A053812.P8514626335858841884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053810 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A053812.P8514626335858841884

/-! ## A053812.P12746471116257042314

`p?[∑{e}[A076292(n+1), #]]`
-/

namespace A053812.P12746471116257042314
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076292 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A053812.P12746471116257042314

/-!
# A053813: Numbers which are an integral multiple of the sum of their proper divisors: prime and perfect numbers.

The programs for A053813, the canonical program `A053813.P7251305670303798114` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053813 has offset 1).

The definition of A053813 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9596 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053813.P8052608369778090549

`A066190(1+n)/2`
-/

namespace A053813.P8052608369778090549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066190 (1 + n) : ℚ) / 2

end

end A053813.P8052608369778090549

namespace A053813

/-- `A066190(1+n)/2` -/
def P8052608369778090549.Spec : Prop :=
  ∀ n, P8052608369778090549.a n = (A053813 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8052608369778090549.correct : P8052608369778090549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053813] [A053813.P8052608369778090549.a, A053813.P7251305670303798114.f1, A053813.P7251305670303798114.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A066190, A066190.P14350641075084876655.a]

end A053813

/-! ## A053813.P7251305670303798114

`record[gcd(n, 2-A000203(n+1))+1]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053813

/-- `record[gcd(n, 2-A000203(n+1))+1]` -/
def P7251305670303798114.Spec : Prop :=
  ∀ n, (P7251305670303798114.a n : ℤ) = A053813 (n + 1)

theorem P7251305670303798114.correct : P7251305670303798114.Spec := by
  intro n
  simp only [A053813, Nat.add_sub_cancel]

end A053813

/-! ## A053813.P15264121849670646396

`filter[A145739(n+1), A374128(#)]`
-/

namespace A053813.P15264121849670646396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145739 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374128 (f1 j).toNat = 1) n)

end

end A053813.P15264121849670646396

namespace A053813

/-- `filter[A145739(n+1), A374128(#)]` -/
def P15264121849670646396.Spec : Prop :=
  ∀ n, P15264121849670646396.a n = A053813 (n + 1)

end A053813

/-! ## A053813.P17477245375574102667

`filter[A205523(n+1), A374128(#)]`
-/

namespace A053813.P17477245375574102667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205523 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374128 (f1 j).toNat = 1) n)

end

end A053813.P17477245375574102667

namespace A053813

/-- `filter[A205523(n+1), A374128(#)]` -/
def P17477245375574102667.Spec : Prop :=
  ∀ n, P17477245375574102667.a n = A053813 (n + 1)

end A053813

/-! ## A053813.P18193080209456011138

`filter[floor((9*(n+1)-1)/8), A323153(#)]`
-/

namespace A053813.P18193080209456011138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((9 * (n + 1) : ℤ) - 1 : ℚ) / 8⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A053813.P18193080209456011138

namespace A053813

/-- `filter[floor((9*(n+1)-1)/8), A323153(#)]` -/
def P18193080209456011138.Spec : Prop :=
  ∀ n, P18193080209456011138.a n = A053813 (n + 1)

end A053813

/-! ## A053813.P315786377806888009

`filter[A053577(n+1), A323152(#)]`
-/

namespace A053813.P315786377806888009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053577 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A053813.P315786377806888009

namespace A053813

/-- `filter[A053577(n+1), A323152(#)]` -/
def P315786377806888009.Spec : Prop :=
  ∀ n, P315786377806888009.a n = A053813 (n + 1)

end A053813

/-! ## A053813.P2035572095566267347

`filter[A045745(n+2), A323152(#)]`
-/

namespace A053813.P2035572095566267347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045745 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A053813.P2035572095566267347

namespace A053813

/-- `filter[A045745(n+2), A323152(#)]` -/
def P2035572095566267347.Spec : Prop :=
  ∀ n, P2035572095566267347.a n = A053813 (n + 1)

end A053813

/-! ## A053813.P12223636547179220806

`filter[A063752(n+2), A323152(#)]`
-/

namespace A053813.P12223636547179220806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063752 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A053813.P12223636547179220806

namespace A053813

/-- `filter[A063752(n+2), A323152(#)]` -/
def P12223636547179220806.Spec : Prop :=
  ∀ n, P12223636547179220806.a n = A053813 (n + 1)

end A053813

/-! ## A053813.P11324452098128243120

`filter[A072303(n+2), A323152(#)]`
-/

namespace A053813.P11324452098128243120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072303 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A053813.P11324452098128243120

namespace A053813

/-- `filter[A072303(n+2), A323152(#)]` -/
def P11324452098128243120.Spec : Prop :=
  ∀ n, P11324452098128243120.a n = A053813 (n + 1)

end A053813

/-! ## A053813.P14154370666751493730

`filter[A145739(n+2), A323152(#)]`
-/

namespace A053813.P14154370666751493730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145739 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A053813.P14154370666751493730

namespace A053813

/-- `filter[A145739(n+2), A323152(#)]` -/
def P14154370666751493730.Spec : Prop :=
  ∀ n, P14154370666751493730.a n = A053813 (n + 1)

end A053813

/-! ## A053813.P9973729961139987851

`record[2*n+3-A325818(n+1)]`
-/

namespace A053813.P9973729961139987851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 3 : ℤ) - A325818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053813.P9973729961139987851

namespace A053813

/-- `record[2*n+3-A325818(n+1)]` -/
def P9973729961139987851.Spec : Prop :=
  ∀ n, P9973729961139987851.a n = A053813 (n + 1)

end A053813

/-! ## A053813.P2707081700177158910

`record[n+2-A325969(n+1)]`
-/

namespace A053813.P2707081700177158910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A325969 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053813.P2707081700177158910

namespace A053813

/-- `record[n+2-A325969(n+1)]` -/
def P2707081700177158910.Spec : Prop :=
  ∀ n, P2707081700177158910.a n = A053813 (n + 1)

end A053813

/-! ## A053813.P14440916164660017611

`record[gcd(A324546(n+1), n)]+1`
-/

namespace A053813.P14440916164660017611
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A324546 (n + 1)) (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A053813.P14440916164660017611

namespace A053813

/-- `record[gcd(A324546(n+1), n)]+1` -/
def P14440916164660017611.Spec : Prop :=
  ∀ n, (P14440916164660017611.a n : ℤ) = A053813 (n + 1)

end A053813

/-! ## A053813.P5120206842722383860

`filter[A027855(n+1), A323152(#)]`
-/

namespace A053813.P5120206842722383860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027855 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A053813.P5120206842722383860

namespace A053813

/-- `filter[A027855(n+1), A323152(#)]` -/
def P5120206842722383860.Spec : Prop :=
  ∀ n, P5120206842722383860.a n = A053813 (n + 1)

end A053813

/-! ## A053813.P1263028819207170149

`record[gcd(n+1, A048050(n+2))+1]`
-/

namespace A053813.P1263028819207170149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A048050 (n + 2)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053813.P1263028819207170149

namespace A053813

/-- `record[gcd(n+1, A048050(n+2))+1]` -/
def P1263028819207170149.Spec : Prop :=
  ∀ n, (P1263028819207170149.a n : ℤ) = A053813 (n + 1)

end A053813

/-! ## A053813.P7924444665619872711

`∩[A027855(n+1), A166070(n+1)]`
-/

namespace A053813.P7924444665619872711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027855 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166070 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053813.P7924444665619872711

namespace A053813

/-- `∩[A027855(n+1), A166070(n+1)]` -/
def P7924444665619872711.Spec : Prop :=
  ∀ n, (P7924444665619872711.a n : ℤ) = A053813 (n + 1)

end A053813

/-! ## A053813.P595596623103701324

`∩[A053577(n+1), A166070(n+1)]`
-/

namespace A053813.P595596623103701324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053577 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166070 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053813.P595596623103701324

namespace A053813

/-- `∩[A053577(n+1), A166070(n+1)]` -/
def P595596623103701324.Spec : Prop :=
  ∀ n, (P595596623103701324.a n : ℤ) = A053813 (n + 1)

end A053813

/-! ## A053813.P11723426913970308621

`∩[A063538(n+1), A166070(n+1)]`
-/

namespace A053813.P11723426913970308621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063538 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166070 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053813.P11723426913970308621

namespace A053813

/-- `∩[A063538(n+1), A166070(n+1)]` -/
def P11723426913970308621.Spec : Prop :=
  ∀ n, (P11723426913970308621.a n : ℤ) = A053813 (n + 1)

end A053813

/-! ## A053813.P1464280271026443015

`∩[A064052(n+1), A166070(n+1)]`
-/

namespace A053813.P1464280271026443015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064052 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166070 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053813.P1464280271026443015

namespace A053813

/-- `∩[A064052(n+1), A166070(n+1)]` -/
def P1464280271026443015.Spec : Prop :=
  ∀ n, (P1464280271026443015.a n : ℤ) = A053813 (n + 1)

end A053813

/-! ## A053813.P9466355058350640456

`∩[A070776(n+1), A166070(n+1)]`
-/

namespace A053813.P9466355058350640456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070776 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166070 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053813.P9466355058350640456

namespace A053813

/-- `∩[A070776(n+1), A166070(n+1)]` -/
def P9466355058350640456.Spec : Prop :=
  ∀ n, (P9466355058350640456.a n : ℤ) = A053813 (n + 1)

end A053813

/-!
# A053814: a(n) = n modulo (sum of proper divisors of n).

The programs for A053814, the canonical program `A053814.P15120004885322168316` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053814 has offset 2).

The definition of A053814 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A053814.P15120004885322168316

`(n+2)%(A000203(n+2)-(n+2))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053814

/-- `(n+2)%(A000203(n+2)-(n+2))` -/
def P15120004885322168316.Spec : Prop :=
  ∀ n, P15120004885322168316.a n = A053814 (n + 2)

theorem P15120004885322168316.correct : P15120004885322168316.Spec := by
  intro n
  simp only [A053814, Nat.add_sub_cancel]

end A053814

/-! ## A053814.P11175477645301006453

`(n+2)%(∑{d}[n+2, #]-(n+2))`
-/

namespace A053814.P11175477645301006453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 2 : ℤ) (((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - (n + 2 : ℤ))

end

end A053814.P11175477645301006453

namespace A053814

/-- `(n+2)%(∑{d}[n+2, #]-(n+2))` -/
def P11175477645301006453.Spec : Prop :=
  ∀ n, P11175477645301006453.a n = A053814 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P11175477645301006453.correct : P11175477645301006453.Spec := by
  intro n
  simp only [A053814, Nat.add_sub_cancel, A053814.P11175477645301006453.f1, A053814.P11175477645301006453.a, A053814.P15120004885322168316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053814

/-! ## A053814.P2056058953488047503

`(2+n)%A001065(2+n)`
-/

namespace A053814.P2056058953488047503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 + n : ℤ) (A001065 (2 + n))

end

end A053814.P2056058953488047503

namespace A053814

/-- `(2+n)%A001065(2+n)` -/
def P2056058953488047503.Spec : Prop :=
  ∀ n, P2056058953488047503.a n = A053814 (n + 2)

end A053814

/-! ## A053814.P5897248401494502122

`(n+2)%Δ[A153485(n+1)]`
-/

namespace A053814.P5897248401494502122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153485 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 2 : ℤ) (f1 (n + 1) - f1 n)

end

end A053814.P5897248401494502122

namespace A053814

/-- `(n+2)%Δ[A153485(n+1)]` -/
def P5897248401494502122.Spec : Prop :=
  ∀ n, P5897248401494502122.a n = A053814 (n + 2)

end A053814

/-! ## A053814.P15044039551876484612

`A065475(n+1)%A173455(n+2)`
-/

namespace A053814.P15044039551876484612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065475 (n + 1)) (A173455 (n + 2))

end

end A053814.P15044039551876484612

namespace A053814

/-- `A065475(n+1)%A173455(n+2)` -/
def P15044039551876484612.Spec : Prop :=
  ∀ n, P15044039551876484612.a n = A053814 (n + 2)

end A053814

/-! ## A053814.P9774277671392090544

`A113646(n+2)%(A153485(n+2)-A153485(n+1))`
-/

namespace A053814.P9774277671392090544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A113646 (n + 2)) (A153485 (n + 2) - A153485 (n + 1))

end

end A053814.P9774277671392090544

namespace A053814

/-- `A113646(n+2)%(A153485(n+2)-A153485(n+1))` -/
def P9774277671392090544.Spec : Prop :=
  ∀ n, P9774277671392090544.a n = A053814 (n + 2)

end A053814

/-! ## A053814.P4447749962567350252

`(A028310(n)+2)%A319699(2*(n+2))`
-/

namespace A053814.P4447749962567350252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028310 n + 2) (A319699 (2 * (n + 2)))

end

end A053814.P4447749962567350252

namespace A053814

/-- `(A028310(n)+2)%A319699(2*(n+2))` -/
def P4447749962567350252.Spec : Prop :=
  ∀ n, P4447749962567350252.a n = A053814 (n + 2)

end A053814

/-! ## A053814.P1885764623925806910

`∑{d}[n+2, #]%(A022958(∑{d}[n+2, #])+n)`
-/

namespace A053814.P1885764623925806910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A022958 (∑ d ∈ Nat.divisors (f2 n), d) + (n : ℤ))

end

end A053814.P1885764623925806910

namespace A053814

/-- `∑{d}[n+2, #]%(A022958(∑{d}[n+2, #])+n)` -/
def P1885764623925806910.Spec : Prop :=
  ∀ n, P1885764623925806910.a n = A053814 (n + 2)

end A053814

/-!
# A053815: Floor(n / (sum of proper divisors of n)).

The programs for A053815, the canonical program `A053815.P6473019165180753857` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053815 has offset 2).

The definition of A053815 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053815.P6473019165180753857

`floor((n+2)/(∑{d}[n+2, #]-(n+2)))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A053815

/-- `floor((n+2)/(∑{d}[n+2, #]-(n+2)))` -/
def P6473019165180753857.Spec : Prop :=
  ∀ n, P6473019165180753857.a n = A053815 (n + 2)

theorem P6473019165180753857.correct : P6473019165180753857.Spec := by
  intro n
  simp only [A053815, Nat.add_sub_cancel]

end A053815

/-! ## A053815.P8350216381824185333

`floor((n+2)/(A000203(n+2)-(n+2)))`
-/

namespace A053815.P8350216381824185333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℚ) / (A000203 (n + 2) - (n + 2 : ℤ) : ℚ)⌋

end

end A053815.P8350216381824185333

namespace A053815

/-- `floor((n+2)/(A000203(n+2)-(n+2)))` -/
def P8350216381824185333.Spec : Prop :=
  ∀ n, P8350216381824185333.a n = A053815 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P8350216381824185333.correct : P8350216381824185333.Spec := by
  intro n
  simp only [A053815, Nat.add_sub_cancel, A053815.P8350216381824185333.a, A053815.P6473019165180753857.f1, A053815.P6473019165180753857.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053815

/-! ## A053815.P10392314631594521211

`floor((2+n)/A001065(n+2))`
-/

namespace A053815.P10392314631594521211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 + n : ℚ) / (A001065 (n + 2) : ℚ)⌋

end

end A053815.P10392314631594521211

namespace A053815

/-- `floor((2+n)/A001065(n+2))` -/
def P10392314631594521211.Spec : Prop :=
  ∀ n, P10392314631594521211.a n = A053815 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P10392314631594521211.correct : P10392314631594521211.Spec := by
  intro n
  simp only [A053815, Nat.add_sub_cancel, A053815.P10392314631594521211.a, A053815.P6473019165180753857.f1, A053815.P6473019165180753857.a, A001065, A001065.P4097147489331274860.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053815

/-! ## A053815.P10920407197225481981

`floor(A005408(n+2)/A091818(n+2))`
-/

namespace A053815.P10920407197225481981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005408 (n + 2) : ℚ) / (A091818 (n + 2) : ℚ)⌋

end

end A053815.P10920407197225481981

namespace A053815

/-- `floor(A005408(n+2)/A091818(n+2))` -/
def P10920407197225481981.Spec : Prop :=
  ∀ n, P10920407197225481981.a n = A053815 (n + 2)

end A053815

/-! ## A053815.P3519091162454675061

`floor(A005843(n+2)/A091818(n+2))`
-/

namespace A053815.P3519091162454675061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005843 (n + 2) : ℚ) / (A091818 (n + 2) : ℚ)⌋

end

end A053815.P3519091162454675061

namespace A053815

/-- `floor(A005843(n+2)/A091818(n+2))` -/
def P3519091162454675061.Spec : Prop :=
  ∀ n, P3519091162454675061.a n = A053815 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P3519091162454675061.correct : P3519091162454675061.Spec := by
  intro n
  simp only [A053815, Nat.add_sub_cancel, A053815.P3519091162454675061.a, A053815.P6473019165180753857.f1, A053815.P6473019165180753857.a, A005843, A005843.P3167286115683555970.a, A091818, A091818.P1536144604709334989.a, A001065, A001065.P4097147489331274860.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053815

/-! ## A053815.P1080626170078744377

`floor(A017666(n+2)/A243473(n+2))`
-/

namespace A053815.P1080626170078744377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A017666 (n + 2) : ℚ) / (A243473 (n + 2) : ℚ)⌋

end

end A053815.P1080626170078744377

namespace A053815

/-- `floor(A017666(n+2)/A243473(n+2))` -/
def P1080626170078744377.Spec : Prop :=
  ∀ n, P1080626170078744377.a n = A053815 (n + 2)

end A053815

/-! ## A053815.P2440937477223249514

`val(A000079(n+2), A000079(A001065(n+2)))`
-/

namespace A053815.P2440937477223249514
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A000079 (n + 2)).toNat (A000079 (A001065 (n + 2)).toNat).toNat

end

end A053815.P2440937477223249514

namespace A053815

/-- `val(A000079(n+2), A000079(A001065(n+2)))` -/
def P2440937477223249514.Spec : Prop :=
  ∀ n, (P2440937477223249514.a n : ℤ) = A053815 (n + 2)

end A053815

/-! ## A053815.P3040969056655595995

`val(A000244(n+2), A000244(A001065(n+2)))`
-/

namespace A053815.P3040969056655595995
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A000244 (n + 2)).toNat (A000244 (A001065 (n + 2)).toNat).toNat

end

end A053815.P3040969056655595995

namespace A053815

/-- `val(A000244(n+2), A000244(A001065(n+2)))` -/
def P3040969056655595995.Spec : Prop :=
  ∀ n, (P3040969056655595995.a n : ℤ) = A053815 (n + 2)

end A053815

/-!
# A053816: Another version of the Kaprekar numbers (A006886): n such that n = q+r and n^2 = q*10^m+r, for some m >= 1, q >= 0 and 0 <= r < 10^m, with n != 10^a, a >= 1 and n an m-digit number.

The programs for A053816, there is no canonical definition to state claims against.
-/

/-! ## A053816.P5778346809415780651

`record[A006886(n+1)%A000040(A194218(n+1))]`
-/

namespace A053816.P5778346809415780651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006886 (n + 1)) (A000040 (A194218 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053816.P5778346809415780651

/-! ## A053816.P18073001134589565093

`A006886(C(2*A091855(n+1)+1, 63)+n+1)`
-/

namespace A053816.P18073001134589565093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006886 (Nat.choose (2 * A091855 (n + 1) + 1).toNat 63 + n + 1)

end

end A053816.P18073001134589565093

/-!
# A053817: a(0)=1, a(n) = n*(a(n-1) + n).

The programs for A053817, the canonical program `A053817.P4091873377956979000` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053817 has offset 0).

The definition of A053817 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(a(n-1)+n)` (program `A053817.P4091873377956979000`, by `A053817.P4091873377956979000.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A053817.P4091873377956979000

`n*(a(n-1)+n)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A053817

/-- `n*(a(n-1)+n)` -/
def P4091873377956979000.Spec : Prop :=
  ∀ n, (P4091873377956979000.a n : ℤ) = A053817 n

theorem P4091873377956979000.correct : P4091873377956979000.Spec := by
  intro n
  simp only [A053817]

end A053817

/-! ## A053817.P336680959662502345

`A030297(n)+n!`
-/

namespace A053817.P336680959662502345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030297 n + (Nat.factorial n : ℤ)

end

end A053817.P336680959662502345

namespace A053817

/-- `A030297(n)+n!` -/
def P336680959662502345.Spec : Prop :=
  ∀ n, P336680959662502345.a n = A053817 n

end A053817

/-! ## A053817.P396809903580371701

`(n-floor(-a(n-1)))*n` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A053817.P396809903580371701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((n : ℤ) - (-a (n - 1))) * (n : ℤ)

end

end A053817.P396809903580371701

namespace A053817

/-- `(n-floor(-a(n-1)))*n` -/
def P396809903580371701.Spec : Prop :=
  ∀ n, P396809903580371701.a n = A053817 n

end A053817

/-! ## A053817.P13921141677330760505

`(n-ceil(-a(n-1)))*n` with `a(0)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A053817.P13921141677330760505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((n : ℤ) - (-a (n - 1))) * (n : ℤ)

end

end A053817.P13921141677330760505

namespace A053817

/-- `(n-ceil(-a(n-1)))*n` -/
def P13921141677330760505.Spec : Prop :=
  ∀ n, P13921141677330760505.a n = A053817 n

end A053817

/-! ## A053817.P9650196046149159836

`n*(n-round(-a(n-1)))` with `a(0)=1`

`round` is left out, it is the identity on integers.
-/

namespace A053817.P9650196046149159836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * ((n : ℤ) - (-a (n - 1)))

end

end A053817.P9650196046149159836

namespace A053817

/-- `n*(n-round(-a(n-1)))` -/
def P9650196046149159836.Spec : Prop :=
  ∀ n, P9650196046149159836.a n = A053817 n

end A053817

/-! ## A053817.P17540523090716991000

`(a(n-1)+n)/cot(atan(n))` with `a(0)=1`
-/

namespace A053817.P17540523090716991000
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) + (n : ℝ)) / Real.cot (Real.arctan (n : ℝ))

end

end A053817.P17540523090716991000

namespace A053817

/-- `(a(n-1)+n)/cot(atan(n))` -/
def P17540523090716991000.Spec : Prop :=
  ∀ n, P17540523090716991000.a n = (A053817 n : ℝ)

end A053817

/-! ## A053817.P16957265072560365942

`(a(n-1)+n)/n^(-1)` with `a(0)=1`
-/

namespace A053817.P16957265072560365942
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) + (n : ℚ)) / (n : ℚ) ^ (-1 : ℤ)

end

end A053817.P16957265072560365942

namespace A053817

/-- `(a(n-1)+n)/n^(-1)` -/
def P16957265072560365942.Spec : Prop :=
  ∀ n, P16957265072560365942.a n = (A053817 n : ℚ)

end A053817

/-! ## A053817.P12184615763715560334

`n-n*(1-a(n-1)-n)` with `a(0)=1`
-/

namespace A053817.P12184615763715560334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) - (n : ℤ) * (1 - a (n - 1) - (n : ℤ))

end

end A053817.P12184615763715560334

namespace A053817

/-- `n-n*(1-a(n-1)-n)` -/
def P12184615763715560334.Spec : Prop :=
  ∀ n, P12184615763715560334.a n = A053817 n

end A053817

/-! ## A053817.P4815729791823484252

`a(n-1)/(1/n-1/(a(n-1)+n))` with `a(0)=1`
-/

namespace A053817.P4815729791823484252
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / (1 / (n : ℚ) - 1 / (a (n - 1) + (n : ℚ)))

end

end A053817.P4815729791823484252

namespace A053817

/-- `a(n-1)/(1/n-1/(a(n-1)+n))` -/
def P4815729791823484252.Spec : Prop :=
  ∀ n, P4815729791823484252.a n = (A053817 n : ℚ)

end A053817

/-! ## A053817.P10475098566776043622

`A019463(2*n)`
-/

namespace A053817.P10475098566776043622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019463 (2 * n)

end

end A053817.P10475098566776043622

namespace A053817

/-- `A019463(2*n)` -/
def P10475098566776043622.Spec : Prop :=
  ∀ n, P10475098566776043622.a n = A053817 n

end A053817

/-!
# A053818: a(n) = Sum_{k=1..n, gcd(n,k) = 1} k^2.

The programs for A053818, the canonical program `A053818.P14105696247088462319` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053818 has offset 1).

The definition of A053818 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053818.P9890851693800874682

`2*A127415(n+1)-A023896(n+1)`
-/

namespace A053818.P9890851693800874682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A127415 (n + 1) - A023896 (n + 1)

end

end A053818.P9890851693800874682

namespace A053818

/-- `2*A127415(n+1)-A023896(n+1)` -/
def P9890851693800874682.Spec : Prop :=
  ∀ n, P9890851693800874682.a n = A053818 (n + 1)

end A053818

/-! ## A053818.P15762488738845341259

`(1+n)*A023896(1+n)-A057789(n+1)`
-/

namespace A053818.P15762488738845341259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A023896 (1 + n) - A057789 (n + 1)

end

end A053818.P15762488738845341259

namespace A053818

/-- `(1+n)*A023896(1+n)-A057789(n+1)` -/
def P15762488738845341259.Spec : Prop :=
  ∀ n, P15762488738845341259.a n = A053818 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15762488738845341259.correct : P15762488738845341259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053818] [A053818.P15762488738845341259.a, A053818.P14105696247088462319.f1, A053818.P14105696247088462319.a] [A000330, A000330.P6574240937923917945.a, A023896, A023896.P10594219463258781009.f1, A023896.P10594219463258781009.f2, A023896.P10594219463258781009.a, A057789, A057789.P16127120602619535770.a, A334657, A334657.P15465611070505972424.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a]

end A053818

/-! ## A053818.P14105696247088462319

`∑{d}[n+1, A000330(#)*A334657((n+1)/#)]`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A053818

/-- `∑{d}[n+1, A000330(#)*A334657((n+1)/#)]` -/
def P14105696247088462319.Spec : Prop :=
  ∀ n, P14105696247088462319.a n = A053818 (n + 1)

theorem P14105696247088462319.correct : P14105696247088462319.Spec := by
  intro n
  simp only [A053818, Nat.add_sub_cancel]

end A053818

/-! ## A053818.P1781143616296734483

`∑{d}[n+1, A008683(#)*A332654((n+1)/#)]`
-/

namespace A053818.P1781143616296734483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A332654 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053818.P1781143616296734483

namespace A053818

/-- `∑{d}[n+1, A008683(#)*A332654((n+1)/#)]` -/
def P1781143616296734483.Spec : Prop :=
  ∀ n, P1781143616296734483.a n = A053818 (n + 1)

end A053818

/-! ## A053818.P2456509841046410102

`∑{d}[n+1, A053822(#)*A320941((n+1)/#)]`
-/

namespace A053818.P2456509841046410102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A053822 d * A320941 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053818.P2456509841046410102

namespace A053818

/-- `∑{d}[n+1, A053822(#)*A320941((n+1)/#)]` -/
def P2456509841046410102.Spec : Prop :=
  ∀ n, P2456509841046410102.a n = A053818 (n + 1)

end A053818

/-! ## A053818.P18269279796266668337

`∑{d}[n+1, A055615(#)*A344509((n+1)/#)]`
-/

namespace A053818.P18269279796266668337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055615 d * A344509 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053818.P18269279796266668337

namespace A053818

/-- `∑{d}[n+1, A055615(#)*A344509((n+1)/#)]` -/
def P18269279796266668337.Spec : Prop :=
  ∀ n, P18269279796266668337.a n = A053818 (n + 1)

end A053818

/-! ## A053818.P4539801002249141805

`A308477(∑[n+3]+1)`
-/

namespace A053818.P4539801002249141805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308477 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A053818.P4539801002249141805

namespace A053818

/-- `A308477(∑[n+3]+1)` -/
def P4539801002249141805.Spec : Prop :=
  ∀ n, P4539801002249141805.a n = A053818 (n + 1)

end A053818

/-! ## A053818.P2893344869430245942

`A023896(n+1)*A175505(n+1)/A175506(n+1)`
-/

namespace A053818.P2893344869430245942
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023896 (n + 1) * A175505 (n + 1) : ℚ) / (A175506 (n + 1) : ℚ)

end

end A053818.P2893344869430245942

namespace A053818

/-- `A023896(n+1)*A175505(n+1)/A175506(n+1)` -/
def P2893344869430245942.Spec : Prop :=
  ∀ n, P2893344869430245942.a n = (A053818 (n + 1) : ℚ)

end A053818

/-!
# A053819: a(n) = Sum_{k=1..n, gcd(n,k) = 1} k^3.

The programs for A053819, the canonical program `A053819.P2604257176149337913` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053819 has offset 1).

The definition of A053819 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053819.P2604257176149337913

`∑{d}[n+1, A008683(#)*A343513((n+1)/#)]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053819

/-- `∑{d}[n+1, A008683(#)*A343513((n+1)/#)]` -/
def P2604257176149337913.Spec : Prop :=
  ∀ n, P2604257176149337913.a n = A053819 (n + 1)

theorem P2604257176149337913.correct : P2604257176149337913.Spec := by
  intro n
  simp only [A053819, Nat.add_sub_cancel]

end A053819

/-! ## A053819.P8401167053042359809

`A308477(eq[3, A285229(n)])`
-/

namespace A053819.P8401167053042359809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285229 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308477 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A053819.P8401167053042359809

namespace A053819

/-- `A308477(eq[3, A285229(n)])` -/
def P8401167053042359809.Spec : Prop :=
  ∀ n, P8401167053042359809.a n = A053819 (n + 1)

end A053819

/-! ## A053819.P11870372849277042495

`A371629(A054432(n+1))`
-/

namespace A053819.P11870372849277042495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371629 (A054432 (n + 1)).toNat

end

end A053819.P11870372849277042495

namespace A053819

/-- `A371629(A054432(n+1))` -/
def P11870372849277042495.Spec : Prop :=
  ∀ n, P11870372849277042495.a n = A053819 (n + 1)

end A053819

/-!
# A053820: a(n) = Sum_{k=1..n, gcd(n,k) = 1} k^4.

The programs for A053820, the canonical program `A053820.P8800762864512165219` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053820 has offset 1).

The definition of A053820 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053820.P8800762864512165219

`∑{d}[n+1, A008683(#)*A343514((n+1)/#)]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053820

/-- `∑{d}[n+1, A008683(#)*A343514((n+1)/#)]` -/
def P8800762864512165219.Spec : Prop :=
  ∀ n, P8800762864512165219.a n = A053820 (n + 1)

theorem P8800762864512165219.correct : P8800762864512165219.Spec := by
  intro n
  simp only [A053820, Nat.add_sub_cancel]

end A053820

/-! ## A053820.P17528010275961586769

`A308477(A046691(n+3))`
-/

namespace A053820.P17528010275961586769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308477 (A046691 (n + 3)).toNat

end

end A053820.P17528010275961586769

namespace A053820

/-- `A308477(A046691(n+3))` -/
def P17528010275961586769.Spec : Prop :=
  ∀ n, P17528010275961586769.a n = A053820 (n + 1)

end A053820

/-!
# A053821: A discrete approximation to log(n): Sum_{ d divides n } A029833(d).

The programs for A053821, the canonical program `A053821.P9529170289535089362` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053821 has offset 1).

The definition of A053821 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053821.P17405597131767768218

`∑{p}[1+n, round(log(#))]`
-/

namespace A053821.P17405597131767768218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.roundAway (Real.log (p : ℝ))

end

end A053821.P17405597131767768218

namespace A053821

/-- `∑{p}[1+n, round(log(#))]` -/
def P17405597131767768218.Spec : Prop :=
  ∀ n, P17405597131767768218.a n = A053821 (n + 1)

end A053821

/-! ## A053821.P83676439289310450

`val(∏{p}[n+1, 2^round(log(#))], 2)`
-/

namespace A053821.P83676439289310450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f1 n), (2 : ℚ) ^ (SequenceMachineLib.roundAway (Real.log (p : ℝ)) : ℤ))).toNat 2

end

end A053821.P83676439289310450

namespace A053821

/-- `val(∏{p}[n+1, 2^round(log(#))], 2)` -/
def P83676439289310450.Spec : Prop :=
  ∀ n, (P83676439289310450.a n : ℤ) = A053821 (n + 1)

end A053821

/-! ## A053821.P14477269857693883469

`floor(log(∏{p}[n+1, 3^round(log(#))]))`
-/

namespace A053821.P14477269857693883469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log ((∏ p ∈ Nat.primeFactors (f1 n), (3 : ℚ) ^ (SequenceMachineLib.roundAway (Real.log (p : ℝ)) : ℤ) : ℚ) : ℝ)⌋

end

end A053821.P14477269857693883469

namespace A053821

/-- `floor(log(∏{p}[n+1, 3^round(log(#))]))` -/
def P14477269857693883469.Spec : Prop :=
  ∀ n, P14477269857693883469.a n = A053821 (n + 1)

end A053821

/-! ## A053821.P9529170289535089362

`∑{d}[n+1, A029833(#)]`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A053821

/-- `∑{d}[n+1, A029833(#)]` -/
def P9529170289535089362.Spec : Prop :=
  ∀ n, P9529170289535089362.a n = A053821 (n + 1)

theorem P9529170289535089362.correct : P9529170289535089362.Spec := by
  intro n
  simp only [A053821, Nat.add_sub_cancel]

end A053821

/-!
# A053822: Dirichlet inverse of sigma_2 function (A001157).

The programs for A053822, the canonical program `A053822.P15581646563080251866` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053822 has offset 1).

The definition of A053822 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A053822.P15581646563080251866

`∑{d}[n+1, A008683((n+1)/#)*A008683(#)*#²]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053822

/-- `∑{d}[n+1, A008683((n+1)/#)*A008683(#)*#²]` -/
def P15581646563080251866.Spec : Prop :=
  ∀ n, P15581646563080251866.a n = A053822 (n + 1)

theorem P15581646563080251866.correct : P15581646563080251866.Spec := by
  intro n
  simp only [A053822, Nat.add_sub_cancel]

end A053822

/-! ## A053822.P1516278078536147993

`∑{d}[n+1, #*A328254((n+1)/#)]`
-/

namespace A053822.P1516278078536147993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A328254 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053822.P1516278078536147993

namespace A053822

/-- `∑{d}[n+1, #*A328254((n+1)/#)]` -/
def P1516278078536147993.Spec : Prop :=
  ∀ n, P1516278078536147993.a n = A053822 (n + 1)

end A053822

/-! ## A053822.P7207788642213115733

`∑{d}[n+1, A007427(#)*A046970((n+1)/#)]`
-/

namespace A053822.P7207788642213115733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A046970 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053822.P7207788642213115733

namespace A053822

/-- `∑{d}[n+1, A007427(#)*A046970((n+1)/#)]` -/
def P7207788642213115733.Spec : Prop :=
  ∀ n, P7207788642213115733.a n = A053822 (n + 1)

end A053822

/-! ## A053822.P15736511316257321029

`∑{d}[n+1, A053191(#)*A053825((n+1)/#)]`
-/

namespace A053822.P15736511316257321029
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A053191 d * A053825 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053822.P15736511316257321029

namespace A053822

/-- `∑{d}[n+1, A053191(#)*A053825((n+1)/#)]` -/
def P15736511316257321029.Spec : Prop :=
  ∀ n, P15736511316257321029.a n = A053822 (n + 1)

end A053822

/-! ## A053822.P11468563065996434465

`∑{d}[n+1, A115224(#)*A178448((n+1)/#)]`
-/

namespace A053822.P11468563065996434465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A115224 d * A178448 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053822.P11468563065996434465

namespace A053822

/-- `∑{d}[n+1, A115224(#)*A178448((n+1)/#)]` -/
def P11468563065996434465.Spec : Prop :=
  ∀ n, P11468563065996434465.a n = A053822 (n + 1)

end A053822

/-! ## A053822.P8351230982221674437

`∑{d}[n+1, A008683(#)*A334657((n+1)/#)]`
-/

namespace A053822.P8351230982221674437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A334657 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053822.P8351230982221674437

namespace A053822

/-- `∑{d}[n+1, A008683(#)*A334657((n+1)/#)]` -/
def P8351230982221674437.Spec : Prop :=
  ∀ n, P8351230982221674437.a n = A053822 (n + 1)

end A053822

/-! ## A053822.P17331477326854677492

`∑{d}[n+1, A055615(#)*A328502((n+1)/#)]`
-/

namespace A053822.P17331477326854677492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055615 d * A328502 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053822.P17331477326854677492

namespace A053822

/-- `∑{d}[n+1, A055615(#)*A328502((n+1)/#)]` -/
def P17331477326854677492.Spec : Prop :=
  ∀ n, P17331477326854677492.a n = A053822 (n + 1)

end A053822

/-! ## A053822.P1813033015010965750

`∑{d}[n+1, A053826(#)*A379833((n+1)/#)]`
-/

namespace A053822.P1813033015010965750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A053826 d * A379833 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053822.P1813033015010965750

namespace A053822

/-- `∑{d}[n+1, A053826(#)*A379833((n+1)/#)]` -/
def P1813033015010965750.Spec : Prop :=
  ∀ n, P1813033015010965750.a n = A053822 (n + 1)

end A053822

/-! ## A053822.P7865573490428489351

`∑{d}[n+1, A087003(#)*A359485((n+1)/#)]`
-/

namespace A053822.P7865573490428489351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A087003 d * A359485 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053822.P7865573490428489351

namespace A053822

/-- `∑{d}[n+1, A087003(#)*A359485((n+1)/#)]` -/
def P7865573490428489351.Spec : Prop :=
  ∀ n, P7865573490428489351.a n = A053822 (n + 1)

end A053822

/-! ## A053822.P17095186208417818918

`∑{d}[n+1, A271102(#)*A328639((n+1)/#)]`
-/

namespace A053822.P17095186208417818918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A271102 d * A328639 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053822.P17095186208417818918

namespace A053822

/-- `∑{d}[n+1, A271102(#)*A328639((n+1)/#)]` -/
def P17095186208417818918.Spec : Prop :=
  ∀ n, P17095186208417818918.a n = A053822 (n + 1)

end A053822

/-!
# A053824: Sum of digits of (n written in base 5).

The programs for A053824, the canonical program `A053824.P3010568683746929224` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053824 has offset 0).

The definition of A053824 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A053824.P3010568683746929224

`n-4*A027868(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053824

/-- `n-4*A027868(n)` -/
def P3010568683746929224.Spec : Prop :=
  ∀ n, P3010568683746929224.a n = A053824 n

theorem P3010568683746929224.correct : P3010568683746929224.Spec := by
  intro n
  simp only [A053824]

end A053824

/-! ## A053824.P16790440017623291668

`a(n-5^val(n, 5))+1` with `a(0)=0`
-/

namespace A053824.P16790440017623291668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 5 ^ SequenceMachineLib.valuation n 5) + 1

end

end A053824.P16790440017623291668

namespace A053824

/-- `a(n-5^val(n, 5))+1` -/
def P16790440017623291668.Spec : Prop :=
  ∀ n, (P16790440017623291668.a n : ℤ) = A053824 n

end A053824

/-! ## A053824.P8330404568945762568

`A230865(n)-n`
-/

namespace A053824.P8330404568945762568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230865 n - (n : ℤ)

end

end A053824.P8330404568945762568

namespace A053824

/-- `A230865(n)-n` -/
def P8330404568945762568.Spec : Prop :=
  ∀ n, P8330404568945762568.a n = A053824 n

/-- Found by the tactic `unfold_references`. -/
theorem P8330404568945762568.correct : P8330404568945762568.Spec := by
  intro n
  simp only [A053824, Nat.add_sub_cancel, A053824.P8330404568945762568.a, A053824.P3010568683746929224.a, A027868, A027868.P16736331187050993761.a, A230865, A230865.P13351572211588276155.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053824

/-! ## A053824.P10244110471247624448

`∑{digits}[A007091(n), #]`
-/

namespace A053824.P10244110471247624448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007091 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A053824.P10244110471247624448

namespace A053824

/-- `∑{digits}[A007091(n), #]` -/
def P10244110471247624448.Spec : Prop :=
  ∀ n, (P10244110471247624448.a n : ℤ) = A053824 n

end A053824

/-! ## A053824.P12957501839573100038

`A173525(1+n)-1`
-/

namespace A053824.P12957501839573100038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173525 (1 + n) - 1

end

end A053824.P12957501839573100038

namespace A053824

/-- `A173525(1+n)-1` -/
def P12957501839573100038.Spec : Prop :=
  ∀ n, P12957501839573100038.a n = A053824 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12957501839573100038.correct : P12957501839573100038.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053824] [A053824.P12957501839573100038.a, A053824.P3010568683746929224.a] [A027868, A027868.P16736331187050993761.a, A173525, A173525.P12961577271591045237.a]

end A053824

/-! ## A053824.P14103822187671819022

`∑{digits}[A014263(1+n)/2, #]`
-/

namespace A053824.P14103822187671819022
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014263 (1 + n) : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (SequenceMachineLib.roundAway (f1 n)).natAbs).map fun (x : ℕ) => x).sum

end

end A053824.P14103822187671819022

namespace A053824

/-- `∑{digits}[A014263(1+n)/2, #]` -/
def P14103822187671819022.Spec : Prop :=
  ∀ n, (P14103822187671819022.a n : ℤ) = A053824 n

end A053824

/-! ## A053824.P8424330173834313044

`A023443(A173525(n+1))`
-/

namespace A053824.P8424330173834313044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A173525 (n + 1)).toNat

end

end A053824.P8424330173834313044

namespace A053824

/-- `A023443(A173525(n+1))` -/
def P8424330173834313044.Spec : Prop :=
  ∀ n, P8424330173834313044.a n = A053824 n

end A053824

/-! ## A053824.P7254009395788019716

`A096289(n)-A000120(n)`
-/

namespace A053824.P7254009395788019716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096289 n - A000120 n

end

end A053824.P7254009395788019716

namespace A053824

/-- `A096289(n)-A000120(n)` -/
def P7254009395788019716.Spec : Prop :=
  ∀ n, P7254009395788019716.a n = A053824 n

/-- Found by the tactic `unfold_references`. -/
theorem P7254009395788019716.correct : P7254009395788019716.Spec := by
  intro n
  simp only [A053824, Nat.add_sub_cancel, A053824.P7254009395788019716.a, A053824.P3010568683746929224.a, A000120, A000120.P2816527436160941581.a, A027868, A027868.P16736331187050993761.a, A096289, A096289.P10983530805932168913.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053824

/-! ## A053824.P4355402586917793462

`A011371(n)+A096289(n)-n`
-/

namespace A053824.P4355402586917793462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 n + (A096289 n - (n : ℤ))

end

end A053824.P4355402586917793462

namespace A053824

/-- `A011371(n)+A096289(n)-n` -/
def P4355402586917793462.Spec : Prop :=
  ∀ n, P4355402586917793462.a n = A053824 n

/-- Found by the tactic `unfold_references`. -/
theorem P4355402586917793462.correct : P4355402586917793462.Spec := by
  intro n
  simp only [A053824, Nat.add_sub_cancel, A053824.P4355402586917793462.a, A053824.P3010568683746929224.a, A011371, A011371.P12398255777927387864.a, A027868, A027868.P16736331187050993761.a, A096289, A096289.P10983530805932168913.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053824

/-! ## A053824.P11692353725906795984

`A053735(n)+A096289(n)-A096288(n)`
-/

namespace A053824.P11692353725906795984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 n + (A096289 n - A096288 n)

end

end A053824.P11692353725906795984

namespace A053824

/-- `A053735(n)+A096289(n)-A096288(n)` -/
def P11692353725906795984.Spec : Prop :=
  ∀ n, P11692353725906795984.a n = A053824 n

/-- Found by the tactic `unfold_references`. -/
theorem P11692353725906795984.correct : P11692353725906795984.Spec := by
  intro n
  simp only [A053824, Nat.add_sub_cancel, A053824.P11692353725906795984.a, A053824.P3010568683746929224.a, A027868, A027868.P16736331187050993761.a, A053735, A053735.P3640341592284089632.a, A096288, A096288.P13797560073647368963.a, A096289, A096289.P10983530805932168913.a, A000120, A000120.P2816527436160941581.a, A054861, A054861.P6137810495506521191.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053824

/-! ## A053824.P8550061812692437579

`A053827(A037465(n))`
-/

namespace A053824.P8550061812692437579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053827 (A037465 n).toNat

end

end A053824.P8550061812692437579

namespace A053824

/-- `A053827(A037465(n))` -/
def P8550061812692437579.Spec : Prop :=
  ∀ n, P8550061812692437579.a n = A053824 n

end A053824

/-! ## A053824.P6264248277965964946

`A173526(A037465(n)+1)-1`
-/

namespace A053824.P6264248277965964946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173526 (A037465 n + 1).toNat - 1

end

end A053824.P6264248277965964946

namespace A053824

/-- `A173526(A037465(n)+1)-1` -/
def P6264248277965964946.Spec : Prop :=
  ∀ n, P6264248277965964946.a n = A053824 n

end A053824

/-! ## A053824.P8224629757933894305

`A053830(A037468(n))`
-/

namespace A053824.P8224629757933894305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053830 (A037468 n).toNat

end

end A053824.P8224629757933894305

namespace A053824

/-- `A053830(A037468(n))` -/
def P8224629757933894305.Spec : Prop :=
  ∀ n, P8224629757933894305.a n = A053824 n

end A053824

/-! ## A053824.P1677824798444239844

`A053828(A037466(n))`
-/

namespace A053824.P1677824798444239844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053828 (A037466 n).toNat

end

end A053824.P1677824798444239844

namespace A053824

/-- `A053828(A037466(n))` -/
def P1677824798444239844.Spec : Prop :=
  ∀ n, P1677824798444239844.a n = A053824 n

end A053824

/-! ## A053824.P13393995626643446375

`A027868(A008587(n))-A008587(A027868(n))`
-/

namespace A053824.P13393995626643446375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027868 (A008587 n).toNat - A008587 (A027868 n).toNat

end

end A053824.P13393995626643446375

namespace A053824

/-- `A027868(A008587(n))-A008587(A027868(n))` -/
def P13393995626643446375.Spec : Prop :=
  ∀ n, P13393995626643446375.a n = A053824 n

end A053824

/-! ## A053824.P8938859133697405574

`A053829(A037467(n))`
-/

namespace A053824.P8938859133697405574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053829 (A037467 n).toNat

end

end A053824.P8938859133697405574

namespace A053824

/-- `A053829(A037467(n))` -/
def P8938859133697405574.Spec : Prop :=
  ∀ n, P8938859133697405574.a n = A053824 n

end A053824

/-! ## A053824.P6828111868681456121

`∑{digits}[record[A004520(n)/2], #]`
-/

namespace A053824.P6828111868681456121
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004520 n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (SequenceMachineLib.roundAway (f1 n)).natAbs).map fun (x : ℕ) => x).sum

end

end A053824.P6828111868681456121

namespace A053824

/-- `∑{digits}[record[A004520(n)/2], #]` -/
def P6828111868681456121.Spec : Prop :=
  ∀ n, (P6828111868681456121.a n : ℤ) = A053824 n

end A053824

/-! ## A053824.P6455777063688821352

`∑{digits}[record[gcd(n, A102675(n))], #]`
-/

namespace A053824.P6455777063688821352
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A102675 n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A053824.P6455777063688821352

namespace A053824

/-- `∑{digits}[record[gcd(n, A102675(n))], #]` -/
def P6455777063688821352.Spec : Prop :=
  ∀ n, (P6455777063688821352.a n : ℤ) = A053824 n

end A053824

/-! ## A053824.P18389465067163281788

`A007953(A007091(n))`
-/

namespace A053824.P18389465067163281788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A007091 n).toNat

end

end A053824.P18389465067163281788

namespace A053824

/-- `A007953(A007091(n))` -/
def P18389465067163281788.Spec : Prop :=
  ∀ n, P18389465067163281788.a n = A053824 n

end A053824

/-! ## A053824.P4525867581387222057

`A070198(n)%A173525(n+1)`
-/

namespace A053824.P4525867581387222057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A173525 (n + 1))

end

end A053824.P4525867581387222057

namespace A053824

/-- `A070198(n)%A173525(n+1)` -/
def P4525867581387222057.Spec : Prop :=
  ∀ n, P4525867581387222057.a n = A053824 n

end A053824

/-!
# A053825: Dirichlet inverse of sigma_3 function (A001158).

The programs for A053825, the canonical program `A053825.P2911985747818366305` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053825 has offset 1).

The definition of A053825 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A053825.P2911985747818366305

`∑{d}[n+1, A008683((n+1)/#)*A008683(#)*#^3]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053825

/-- `∑{d}[n+1, A008683((n+1)/#)*A008683(#)*#^3]` -/
def P2911985747818366305.Spec : Prop :=
  ∀ n, P2911985747818366305.a n = A053825 (n + 1)

theorem P2911985747818366305.correct : P2911985747818366305.Spec := by
  intro n
  simp only [A053825, Nat.add_sub_cancel]

end A053825

/-! ## A053825.P3529766841853861707

`∑{d}[n+1, A007427(#)*A063453((n+1)/#)]`
-/

namespace A053825.P3529766841853861707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A063453 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053825.P3529766841853861707

namespace A053825

/-- `∑{d}[n+1, A007427(#)*A063453((n+1)/#)]` -/
def P3529766841853861707.Spec : Prop :=
  ∀ n, P3529766841853861707.a n = A053825 (n + 1)

end A053825

/-! ## A053825.P1086441905304147302

`∑{d}[n+1, A053826(#)*A189393((n+1)/#)]`
-/

namespace A053825.P1086441905304147302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A053826 d * A189393 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053825.P1086441905304147302

namespace A053825

/-- `∑{d}[n+1, A053826(#)*A189393((n+1)/#)]` -/
def P1086441905304147302.Spec : Prop :=
  ∀ n, P1086441905304147302.a n = A053825 (n + 1)

end A053825

/-! ## A053825.P3006188776854616410

`∑{d}[n+1, A008683(#)*A334659((n+1)/#)]`
-/

namespace A053825.P3006188776854616410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A334659 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053825.P3006188776854616410

namespace A053825

/-- `∑{d}[n+1, A008683(#)*A334659((n+1)/#)]` -/
def P3006188776854616410.Spec : Prop :=
  ∀ n, P3006188776854616410.a n = A053825 (n + 1)

end A053825

/-! ## A053825.P13690764271237945604

`∑{d}[n+1, A087003(#)*A359531((n+1)/#)]`
-/

namespace A053825.P13690764271237945604
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A087003 d * A359531 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053825.P13690764271237945604

namespace A053825

/-- `∑{d}[n+1, A087003(#)*A359531((n+1)/#)]` -/
def P13690764271237945604.Spec : Prop :=
  ∀ n, P13690764271237945604.a n = A053825 (n + 1)

end A053825

/-! ## A053825.P12282447071146768584

`∑{d}[n+1, A271102(#)*A328640((n+1)/#)]`
-/

namespace A053825.P12282447071146768584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A271102 d * A328640 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053825.P12282447071146768584

namespace A053825

/-- `∑{d}[n+1, A271102(#)*A328640((n+1)/#)]` -/
def P12282447071146768584.Spec : Prop :=
  ∀ n, P12282447071146768584.a n = A053825 (n + 1)

end A053825

/-! ## A053825.P16216210972475841571

`A347227(A027379(n+2))`
-/

namespace A053825.P16216210972475841571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347227 (A027379 (n + 2)).toNat

end

end A053825.P16216210972475841571

namespace A053825

/-- `A347227(A027379(n+2))` -/
def P16216210972475841571.Spec : Prop :=
  ∀ n, P16216210972475841571.a n = A053825 (n + 1)

end A053825

/-!
# A053826: Dirichlet inverse of sigma_4 function (A001159).

The programs for A053826, the canonical program `A053826.P4926407818501957237` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053826 has offset 1).

The definition of A053826 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A053826.P4926407818501957237

`∑{d}[n+1, A008683((n+1)/#)*A008683(#)*#^4]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053826

/-- `∑{d}[n+1, A008683((n+1)/#)*A008683(#)*#^4]` -/
def P4926407818501957237.Spec : Prop :=
  ∀ n, P4926407818501957237.a n = A053826 (n + 1)

theorem P4926407818501957237.correct : P4926407818501957237.Spec := by
  intro n
  simp only [A053826, Nat.add_sub_cancel]

end A053826

/-! ## A053826.P8302010663146468963

`∑{d}[n+1, A007427(#)*A189922((n+1)/#)]`
-/

namespace A053826.P8302010663146468963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A189922 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053826.P8302010663146468963

namespace A053826

/-- `∑{d}[n+1, A007427(#)*A189922((n+1)/#)]` -/
def P8302010663146468963.Spec : Prop :=
  ∀ n, P8302010663146468963.a n = A053826 (n + 1)

end A053826

/-! ## A053826.P2448019101772802837

`∑{d}[n+1, A008683(#)*A334660((n+1)/#)]`
-/

namespace A053826.P2448019101772802837
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A334660 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053826.P2448019101772802837

namespace A053826

/-- `∑{d}[n+1, A008683(#)*A334660((n+1)/#)]` -/
def P2448019101772802837.Spec : Prop :=
  ∀ n, P2448019101772802837.a n = A053826 (n + 1)

end A053826

/-! ## A053826.P16823803499708916124

`∑{d}[n+1, A178448(#)*A238533((n+1)/#)]`
-/

namespace A053826.P16823803499708916124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A178448 d * A238533 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A053826.P16823803499708916124

namespace A053826

/-- `∑{d}[n+1, A178448(#)*A238533((n+1)/#)]` -/
def P16823803499708916124.Spec : Prop :=
  ∀ n, P16823803499708916124.a n = A053826 (n + 1)

end A053826

/-! ## A053826.P12792815595634232022

`A347227(A046691(n+3))`
-/

namespace A053826.P12792815595634232022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347227 (A046691 (n + 3)).toNat

end

end A053826.P12792815595634232022

namespace A053826

/-- `A347227(A046691(n+3))` -/
def P12792815595634232022.Spec : Prop :=
  ∀ n, P12792815595634232022.a n = A053826 (n + 1)

end A053826

/-!
# A053827: Sum of digits of (n written in base 6).

The programs for A053827, the canonical program `A053827.P15972254016312287163` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053827 has offset 0).

The definition of A053827 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A053827.P15972254016312287163

`n-5*A054895(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053827

/-- `n-5*A054895(n)` -/
def P15972254016312287163.Spec : Prop :=
  ∀ n, P15972254016312287163.a n = A053827 n

theorem P15972254016312287163.correct : P15972254016312287163.Spec := by
  intro n
  simp only [A053827]

end A053827

/-! ## A053827.P3983272002249445939

`∑{digits}[A007092(n), #]`
-/

namespace A053827.P3983272002249445939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007092 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A053827.P3983272002249445939

namespace A053827

/-- `∑{digits}[A007092(n), #]` -/
def P3983272002249445939.Spec : Prop :=
  ∀ n, (P3983272002249445939.a n : ℤ) = A053827 n

end A053827

/-! ## A053827.P15057174549953565891

`A173526(1+n)-1`
-/

namespace A053827.P15057174549953565891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173526 (1 + n) - 1

end

end A053827.P15057174549953565891

namespace A053827

/-- `A173526(1+n)-1` -/
def P15057174549953565891.Spec : Prop :=
  ∀ n, P15057174549953565891.a n = A053827 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15057174549953565891.correct : P15057174549953565891.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053827] [A053827.P15057174549953565891.a, A053827.P15972254016312287163.a] [A054895, A054895.P15754295407001771698.a, A173526, A173526.P10479073765119350543.a]

end A053827

/-! ## A053827.P11077178246630875581

`1+a(A244414(n)-1)` with `a(0)=0`
-/

namespace A053827.P11077178246630875581
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a (A244414 n - 1).toNat

end

end A053827.P11077178246630875581

namespace A053827

/-- `1+a(A244414(n)-1)` -/
def P11077178246630875581.Spec : Prop :=
  ∀ n, (P11077178246630875581.a n : ℤ) = A053827 n

end A053827

/-! ## A053827.P9761560116223971623

`a(A319654(n)-1)+1` with `a(0)=0`
-/

namespace A053827.P9761560116223971623
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (A319654 n - 1).toNat + 1

end

end A053827.P9761560116223971623

namespace A053827

/-- `a(A319654(n)-1)+1` -/
def P9761560116223971623.Spec : Prop :=
  ∀ n, (P9761560116223971623.a n : ℤ) = A053827 n

end A053827

/-! ## A053827.P1716157337115439800

`a(A319806(n)-A319723(n)-1)+1` with `a(0)=0, a(1)=1`
-/

namespace A053827.P1716157337115439800
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (A319806 n - A319723 n - 1).toNat + 1

end

end A053827.P1716157337115439800

namespace A053827

/-- `a(A319806(n)-A319723(n)-1)+1` -/
def P1716157337115439800.Spec : Prop :=
  ∀ n, (P1716157337115439800.a n : ℤ) = A053827 n

end A053827

/-! ## A053827.P7680178324418952694

`A053830(A037472(n))`
-/

namespace A053827.P7680178324418952694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053830 (A037472 n).toNat

end

end A053827.P7680178324418952694

namespace A053827

/-- `A053830(A037472(n))` -/
def P7680178324418952694.Spec : Prop :=
  ∀ n, P7680178324418952694.a n = A053827 n

end A053827

/-! ## A053827.P6924480155728574485

`A053828(A020657(n+1))`
-/

namespace A053827.P6924480155728574485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053828 (A020657 (n + 1)).toNat

end

end A053827.P6924480155728574485

namespace A053827

/-- `A053828(A020657(n+1))` -/
def P6924480155728574485.Spec : Prop :=
  ∀ n, P6924480155728574485.a n = A053827 n

end A053827

/-! ## A053827.P1266290470836072008

`∑{digits}[A061821(2*n+1), #]`
-/

namespace A053827.P1266290470836072008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061821 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A053827.P1266290470836072008

namespace A053827

/-- `∑{digits}[A061821(2*n+1), #]` -/
def P1266290470836072008.Spec : Prop :=
  ∀ n, (P1266290470836072008.a n : ℤ) = A053827 n

end A053827

/-! ## A053827.P16528570227756443360

`A053829(A037471(n))`
-/

namespace A053827.P16528570227756443360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053829 (A037471 n).toNat

end

end A053827.P16528570227756443360

namespace A053827

/-- `A053829(A037471(n))` -/
def P16528570227756443360.Spec : Prop :=
  ∀ n, P16528570227756443360.a n = A053827 n

end A053827

/-! ## A053827.P4438030285798076108

`A326746(A007092(n))`
-/

namespace A053827.P4438030285798076108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326746 (A007092 n).toNat

end

end A053827.P4438030285798076108

namespace A053827

/-- `A326746(A007092(n))` -/
def P4438030285798076108.Spec : Prop :=
  ∀ n, P4438030285798076108.a n = A053827 n

end A053827

/-! ## A053827.P10186508844759513644

`∑{digits}[record[n-A106747(n)], #]`
-/

namespace A053827.P10186508844759513644
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A106747 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A053827.P10186508844759513644

namespace A053827

/-- `∑{digits}[record[n-A106747(n)], #]` -/
def P10186508844759513644.Spec : Prop :=
  ∀ n, (P10186508844759513644.a n : ℤ) = A053827 n

end A053827

/-! ## A053827.P9169118508047291232

`A007953(A007092(n))`
-/

namespace A053827.P9169118508047291232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A007092 n).toNat

end

end A053827.P9169118508047291232

namespace A053827

/-- `A007953(A007092(n))` -/
def P9169118508047291232.Spec : Prop :=
  ∀ n, P9169118508047291232.a n = A053827 n

end A053827

/-! ## A053827.P16328891243229797027

`∑{digits}[record[A222248(n)], A222248(#)]`
-/

namespace A053827.P16328891243229797027
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222248 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A222248 x).sum

end

end A053827.P16328891243229797027

namespace A053827

/-- `∑{digits}[record[A222248(n)], A222248(#)]` -/
def P16328891243229797027.Spec : Prop :=
  ∀ n, P16328891243229797027.a n = A053827 n

end A053827

/-! ## A053827.P5226353636613204989

`A119281(A007092(n+1)-1)`
-/

namespace A053827.P5226353636613204989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119281 (A007092 (n + 1) - 1).toNat

end

end A053827.P5226353636613204989

namespace A053827

/-- `A119281(A007092(n+1)-1)` -/
def P5226353636613204989.Spec : Prop :=
  ∀ n, P5226353636613204989.a n = A053827 n

end A053827

/-! ## A053827.P17276069944940190324

`A070198(n)%A173526(n+1)`
-/

namespace A053827.P17276069944940190324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A173526 (n + 1))

end

end A053827.P17276069944940190324

namespace A053827

/-- `A070198(n)%A173526(n+1)` -/
def P17276069944940190324.Spec : Prop :=
  ∀ n, P17276069944940190324.a n = A053827 n

end A053827

/-! ## A053827.P14901318769702111435

`A079782(n+1)%A173526(n+1)`
-/

namespace A053827.P14901318769702111435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A173526 (n + 1))

end

end A053827.P14901318769702111435

namespace A053827

/-- `A079782(n+1)%A173526(n+1)` -/
def P14901318769702111435.Spec : Prop :=
  ∀ n, P14901318769702111435.a n = A053827 n

end A053827

/-! ## A053827.P17595883055135431095

`A083685(n+1)%A173526(n+1)`
-/

namespace A053827.P17595883055135431095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A173526 (n + 1))

end

end A053827.P17595883055135431095

namespace A053827

/-- `A083685(n+1)%A173526(n+1)` -/
def P17595883055135431095.Spec : Prop :=
  ∀ n, P17595883055135431095.a n = A053827 n

end A053827

/-! ## A053827.P7207800915642906166

`A121934(n+1)%A173526(n+1)`
-/

namespace A053827.P7207800915642906166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A173526 (n + 1))

end

end A053827.P7207800915642906166

namespace A053827

/-- `A121934(n+1)%A173526(n+1)` -/
def P7207800915642906166.Spec : Prop :=
  ∀ n, P7207800915642906166.a n = A053827 n

end A053827

/-!
# A053828: Sum of digits of (n written in base 7).

The programs for A053828, the canonical program `A053828.P10399293213985617657` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053828 has offset 0).

The definition of A053828 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053828.P10137328150792600387

`n-6*A054896(n)`
-/

namespace A053828.P10137328150792600387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 6 * A054896 n

end

end A053828.P10137328150792600387

namespace A053828

/-- `n-6*A054896(n)` -/
def P10137328150792600387.Spec : Prop :=
  ∀ n, P10137328150792600387.a n = A053828 n

end A053828

/-! ## A053828.P10399293213985617657

`a(floor(n/7))+n%7` with `a(0)=0`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A053828

/-- `a(floor(n/7))+n%7` -/
def P10399293213985617657.Spec : Prop :=
  ∀ n, (P10399293213985617657.a n : ℤ) = A053828 n

theorem P10399293213985617657.correct : P10399293213985617657.Spec := by
  intro n
  simp only [A053828]

end A053828

/-! ## A053828.P1333741101496059220

`∑{digits}[A007093(n), #]`
-/

namespace A053828.P1333741101496059220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007093 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A053828.P1333741101496059220

namespace A053828

/-- `∑{digits}[A007093(n), #]` -/
def P1333741101496059220.Spec : Prop :=
  ∀ n, (P1333741101496059220.a n : ℤ) = A053828 n

end A053828

/-! ## A053828.P11398405005987797813

`A173527(1+n)-1`
-/

namespace A053828.P11398405005987797813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173527 (1 + n) - 1

end

end A053828.P11398405005987797813

namespace A053828

/-- `A173527(1+n)-1` -/
def P11398405005987797813.Spec : Prop :=
  ∀ n, P11398405005987797813.a n = A053828 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11398405005987797813.correct : P11398405005987797813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053828] [A053828.P11398405005987797813.a, A053828.P10399293213985617657.a] [A173527, A173527.P4501047238505781544.a]

end A053828

/-! ## A053828.P9374146008501198452

`A053830(A037475(n))`
-/

namespace A053828.P9374146008501198452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053830 (A037475 n).toNat

end

end A053828.P9374146008501198452

namespace A053828

/-- `A053830(A037475(n))` -/
def P9374146008501198452.Spec : Prop :=
  ∀ n, P9374146008501198452.a n = A053828 n

end A053828

/-! ## A053828.P15784679545934754211

`A053829(A037474(n))`
-/

namespace A053828.P15784679545934754211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053829 (A037474 n).toNat

end

end A053828.P15784679545934754211

namespace A053828

/-- `A053829(A037474(n))` -/
def P15784679545934754211.Spec : Prop :=
  ∀ n, P15784679545934754211.a n = A053828 n

end A053828

/-! ## A053828.P6445838677276624402

`∑{digits}[lt[A054055(n), 7], #]`
-/

namespace A053828.P6445838677276624402
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054055 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A053828.P6445838677276624402

namespace A053828

/-- `∑{digits}[lt[A054055(n), 7], #]` -/
def P6445838677276624402.Spec : Prop :=
  ∀ n, (P6445838677276624402.a n : ℤ) = A053828 n

end A053828

/-! ## A053828.P16278471710009069943

`∑{digits}[lt[log(A061602(n)), 8], #]`
-/

namespace A053828.P16278471710009069943
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A061602 n : ℝ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℝ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A053828.P16278471710009069943

namespace A053828

/-- `∑{digits}[lt[log(A061602(n)), 8], #]` -/
def P16278471710009069943.Spec : Prop :=
  ∀ n, (P16278471710009069943.a n : ℤ) = A053828 n

end A053828

/-! ## A053828.P7863022479578075498

`A007953(A007093(n))`
-/

namespace A053828.P7863022479578075498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A007093 n).toNat

end

end A053828.P7863022479578075498

namespace A053828

/-- `A007953(A007093(n))` -/
def P7863022479578075498.Spec : Prop :=
  ∀ n, P7863022479578075498.a n = A053828 n

end A053828

/-! ## A053828.P8822047202057832020

`∑{digits}[record[n-A064770(n)], #]`
-/

namespace A053828.P8822047202057832020
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A064770 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A053828.P8822047202057832020

namespace A053828

/-- `∑{digits}[record[n-A064770(n)], #]` -/
def P8822047202057832020.Spec : Prop :=
  ∀ n, (P8822047202057832020.a n : ℤ) = A053828 n

end A053828

/-! ## A053828.P14123740506200202224

`∑{digits}[record[A222251(n)], A222251(#)]`
-/

namespace A053828.P14123740506200202224
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222251 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A222251 x).sum

end

end A053828.P14123740506200202224

namespace A053828

/-- `∑{digits}[record[A222251(n)], A222251(#)]` -/
def P14123740506200202224.Spec : Prop :=
  ∀ n, P14123740506200202224.a n = A053828 n

end A053828

/-! ## A053828.P8012369234505018266

`∑{digits}[eq[n, A222254(A222252(n))], #]`
-/

namespace A053828.P8012369234505018266
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222254 (A222252 n).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A053828.P8012369234505018266

namespace A053828

/-- `∑{digits}[eq[n, A222254(A222252(n))], #]` -/
def P8012369234505018266.Spec : Prop :=
  ∀ n, (P8012369234505018266.a n : ℤ) = A053828 n

end A053828

/-! ## A053828.P12990276289543988199

`A070198(n)%A173527(n+1)`
-/

namespace A053828.P12990276289543988199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A173527 (n + 1))

end

end A053828.P12990276289543988199

namespace A053828

/-- `A070198(n)%A173527(n+1)` -/
def P12990276289543988199.Spec : Prop :=
  ∀ n, P12990276289543988199.a n = A053828 n

end A053828

/-! ## A053828.P42345421640326464

`A079782(n+1)%A173527(n+1)`
-/

namespace A053828.P42345421640326464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A173527 (n + 1))

end

end A053828.P42345421640326464

namespace A053828

/-- `A079782(n+1)%A173527(n+1)` -/
def P42345421640326464.Spec : Prop :=
  ∀ n, P42345421640326464.a n = A053828 n

end A053828

/-! ## A053828.P11879981344812346917

`A083685(n+1)%A173527(n+1)`
-/

namespace A053828.P11879981344812346917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A173527 (n + 1))

end

end A053828.P11879981344812346917

namespace A053828

/-- `A083685(n+1)%A173527(n+1)` -/
def P11879981344812346917.Spec : Prop :=
  ∀ n, P11879981344812346917.a n = A053828 n

end A053828

/-! ## A053828.P9823810315074438645

`A121934(n+1)%A173527(n+1)`
-/

namespace A053828.P9823810315074438645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A173527 (n + 1))

end

end A053828.P9823810315074438645

namespace A053828

/-- `A121934(n+1)%A173527(n+1)` -/
def P9823810315074438645.Spec : Prop :=
  ∀ n, P9823810315074438645.a n = A053828 n

end A053828

/-!
# A053829: Sum of digits of (n written in base 8).

The programs for A053829, the canonical program `A053829.P14344387204019492916` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053829 has offset 0).

The definition of A053829 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A054897, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A053829.P14344387204019492916

`n-7*A054897(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053829

/-- `n-7*A054897(n)` -/
def P14344387204019492916.Spec : Prop :=
  ∀ n, P14344387204019492916.a n = A053829 n

theorem P14344387204019492916.correct : P14344387204019492916.Spec := by
  intro n
  simp only [A053829]

end A053829

/-! ## A053829.P1331120699176153362

`∑{digits}[A007094(n), #]`
-/

namespace A053829.P1331120699176153362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007094 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A053829.P1331120699176153362

namespace A053829

/-- `∑{digits}[A007094(n), #]` -/
def P1331120699176153362.Spec : Prop :=
  ∀ n, (P1331120699176153362.a n : ℤ) = A053829 n

end A053829

/-! ## A053829.P17790724279846575085

`A173528(1+n)-1`
-/

namespace A053829.P17790724279846575085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173528 (1 + n) - 1

end

end A053829.P17790724279846575085

namespace A053829

/-- `A173528(1+n)-1` -/
def P17790724279846575085.Spec : Prop :=
  ∀ n, P17790724279846575085.a n = A053829 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17790724279846575085.correct : P17790724279846575085.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053829] [A053829.P17790724279846575085.a, A053829.P14344387204019492916.a] [A054897, A054897.P7937699676947939957.a, A173528, A173528.P11178338902106819806.a]

end A053829

/-! ## A053829.P4043340613763277936

`A053830(A037477(n))`
-/

namespace A053829.P4043340613763277936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053830 (A037477 n).toNat

end

end A053829.P4043340613763277936

namespace A053829

/-- `A053830(A037477(n))` -/
def P4043340613763277936.Spec : Prop :=
  ∀ n, P4043340613763277936.a n = A053829 n

end A053829

/-! ## A053829.P9614897764171963553

`A272118(A173528(n+1))`
-/

namespace A053829.P9614897764171963553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272118 (A173528 (n + 1)).toNat

end

end A053829.P9614897764171963553

namespace A053829

/-- `A272118(A173528(n+1))` -/
def P9614897764171963553.Spec : Prop :=
  ∀ n, P9614897764171963553.a n = A053829 n

end A053829

/-! ## A053829.P14649126177839609333

`∑{digits}[lt[A054055(n), 8], #]`
-/

namespace A053829.P14649126177839609333
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054055 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A053829.P14649126177839609333

namespace A053829

/-- `∑{digits}[lt[A054055(n), 8], #]` -/
def P14649126177839609333.Spec : Prop :=
  ∀ n, (P14649126177839609333.a n : ℤ) = A053829 n

end A053829

/-! ## A053829.P12349618036986719525

`A007953(A007094(n))`
-/

namespace A053829.P12349618036986719525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A007094 n).toNat

end

end A053829.P12349618036986719525

namespace A053829

/-- `A007953(A007094(n))` -/
def P12349618036986719525.Spec : Prop :=
  ∀ n, P12349618036986719525.a n = A053829 n

end A053829

/-! ## A053829.P12061298517314485733

`∑{digits}[eq[n, A222254(n)], #]`
-/

namespace A053829.P12061298517314485733
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222254 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A053829.P12061298517314485733

namespace A053829

/-- `∑{digits}[eq[n, A222254(n)], #]` -/
def P12061298517314485733.Spec : Prop :=
  ∀ n, (P12061298517314485733.a n : ℤ) = A053829 n

end A053829

/-! ## A053829.P4645994822249581765

`∑{digits}[record[A235049(A235049(n))], #]`
-/

namespace A053829.P4645994822249581765
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235049 (A235049 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A053829.P4645994822249581765

namespace A053829

/-- `∑{digits}[record[A235049(A235049(n))], #]` -/
def P4645994822249581765.Spec : Prop :=
  ∀ n, (P4645994822249581765.a n : ℤ) = A053829 n

end A053829

/-! ## A053829.P4109080506340546140

`A070198(n)%A173528(n+1)`
-/

namespace A053829.P4109080506340546140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A173528 (n + 1))

end

end A053829.P4109080506340546140

namespace A053829

/-- `A070198(n)%A173528(n+1)` -/
def P4109080506340546140.Spec : Prop :=
  ∀ n, P4109080506340546140.a n = A053829 n

end A053829

/-! ## A053829.P9572241157124050650

`A079782(n+1)%A173528(n+1)`
-/

namespace A053829.P9572241157124050650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A173528 (n + 1))

end

end A053829.P9572241157124050650

namespace A053829

/-- `A079782(n+1)%A173528(n+1)` -/
def P9572241157124050650.Spec : Prop :=
  ∀ n, P9572241157124050650.a n = A053829 n

end A053829

/-! ## A053829.P3708030588473993322

`A083685(n+1)%A173528(n+1)`
-/

namespace A053829.P3708030588473993322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A173528 (n + 1))

end

end A053829.P3708030588473993322

namespace A053829

/-- `A083685(n+1)%A173528(n+1)` -/
def P3708030588473993322.Spec : Prop :=
  ∀ n, P3708030588473993322.a n = A053829 n

end A053829

/-! ## A053829.P3840098440087610145

`A121934(n+1)%A173528(n+1)`
-/

namespace A053829.P3840098440087610145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A173528 (n + 1))

end

end A053829.P3840098440087610145

namespace A053829

/-- `A121934(n+1)%A173528(n+1)` -/
def P3840098440087610145.Spec : Prop :=
  ∀ n, P3840098440087610145.a n = A053829 n

end A053829

/-!
# A053830: Sum of digits of (n written in base 9).

The programs for A053830, the canonical program `A053830.P14483832149233747120` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053830 has offset 0).

The definition of A053830 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053830.P16138362679868289010

`n-8*A054898(n)`
-/

namespace A053830.P16138362679868289010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 8 * A054898 n

end

end A053830.P16138362679868289010

namespace A053830

/-- `n-8*A054898(n)` -/
def P16138362679868289010.Spec : Prop :=
  ∀ n, P16138362679868289010.a n = A053830 n

end A053830

/-! ## A053830.P14483832149233747120

`a(floor(n/9))+n%9` with `a(0)=0`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A053830

/-- `a(floor(n/9))+n%9` -/
def P14483832149233747120.Spec : Prop :=
  ∀ n, (P14483832149233747120.a n : ℤ) = A053830 n

theorem P14483832149233747120.correct : P14483832149233747120.Spec := by
  intro n
  simp only [A053830]

end A053830

/-! ## A053830.P13613350687589166390

`∑{digits}[A007095(n), #]`
-/

namespace A053830.P13613350687589166390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A053830.P13613350687589166390

namespace A053830

/-- `∑{digits}[A007095(n), #]` -/
def P13613350687589166390.Spec : Prop :=
  ∀ n, (P13613350687589166390.a n : ℤ) = A053830 n

end A053830

/-! ## A053830.P1786248652136166352

`A173529(n+1)-1`
-/

namespace A053830.P1786248652136166352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173529 (n + 1) - 1

end

end A053830.P1786248652136166352

namespace A053830

/-- `A173529(n+1)-1` -/
def P1786248652136166352.Spec : Prop :=
  ∀ n, P1786248652136166352.a n = A053830 n

/-- Found by the tactic `unfold_references`. -/
theorem P1786248652136166352.correct : P1786248652136166352.Spec := by
  intro n
  simp only [A053830, Nat.add_sub_cancel, A053830.P1786248652136166352.a, A053830.P14483832149233747120.a, A173529, A173529.P74338267676865748.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053830

/-! ## A053830.P153825650050312134

`∑{digits}[comp[A011539(n+1)], #]`
-/

namespace A053830.P153825650050312134
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011539 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A053830.P153825650050312134

namespace A053830

/-- `∑{digits}[comp[A011539(n+1)], #]` -/
def P153825650050312134.Spec : Prop :=
  ∀ n, (P153825650050312134.a n : ℤ) = A053830 n

end A053830

/-! ## A053830.P92432220142615733

`A002837(A173529(n+1))`
-/

namespace A053830.P92432220142615733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002837 (A173529 (n + 1)).toNat

end

end A053830.P92432220142615733

namespace A053830

/-- `A002837(A173529(n+1))` -/
def P92432220142615733.Spec : Prop :=
  ∀ n, P92432220142615733.a n = A053830 n

end A053830

/-! ## A053830.P5174435623523236013

`2*A053735(n)-A065368(n)`
-/

namespace A053830.P5174435623523236013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A053735 n - A065368 n

end

end A053830.P5174435623523236013

namespace A053830

/-- `2*A053735(n)-A065368(n)` -/
def P5174435623523236013.Spec : Prop :=
  ∀ n, P5174435623523236013.a n = A053830 n

/-- Found by the tactic `unfold_references`. -/
theorem P5174435623523236013.correct : P5174435623523236013.Spec := by
  intro n
  simp only [A053830, Nat.add_sub_cancel, A053830.P5174435623523236013.a, A053830.P14483832149233747120.a, A053735, A053735.P3640341592284089632.a, A065368, A065368.P10396429566823086888.a, A054861, A054861.P6137810495506521191.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053830

/-! ## A053830.P12308383504496446498

`A000027(A173529(n+1)+n)%(n+1)`
-/

namespace A053830.P12308383504496446498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (A173529 (n + 1) + (n : ℤ)).toNat) (n + 1 : ℤ)

end

end A053830.P12308383504496446498

namespace A053830

/-- `A000027(A173529(n+1)+n)%(n+1)` -/
def P12308383504496446498.Spec : Prop :=
  ∀ n, P12308383504496446498.a n = A053830 n

end A053830

/-! ## A053830.P16064223297363984780

`A007953(A007095(n))`
-/

namespace A053830.P16064223297363984780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A007095 n).toNat

end

end A053830.P16064223297363984780

namespace A053830

/-- `A007953(A007095(n))` -/
def P16064223297363984780.Spec : Prop :=
  ∀ n, P16064223297363984780.a n = A053830 n

end A053830

/-! ## A053830.P2079048914967440000

`∑{digits}[record[A004184(n)], #]`
-/

namespace A053830.P2079048914967440000
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004184 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A053830.P2079048914967440000

namespace A053830

/-- `∑{digits}[record[A004184(n)], #]` -/
def P2079048914967440000.Spec : Prop :=
  ∀ n, (P2079048914967440000.a n : ℤ) = A053830 n

end A053830

/-! ## A053830.P12250043898097861254

`∑{digits}[record[A235049(n)], #]`
-/

namespace A053830.P12250043898097861254
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235049 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A053830.P12250043898097861254

namespace A053830

/-- `∑{digits}[record[A235049(n)], #]` -/
def P12250043898097861254.Spec : Prop :=
  ∀ n, (P12250043898097861254.a n : ℤ) = A053830 n

end A053830

/-! ## A053830.P15185370026572864960

`A070198(n)%A173529(n+1)`
-/

namespace A053830.P15185370026572864960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A173529 (n + 1))

end

end A053830.P15185370026572864960

namespace A053830

/-- `A070198(n)%A173529(n+1)` -/
def P15185370026572864960.Spec : Prop :=
  ∀ n, P15185370026572864960.a n = A053830 n

end A053830

/-! ## A053830.P12799515026568093744

`A079782(n+1)%A173529(n+1)`
-/

namespace A053830.P12799515026568093744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A173529 (n + 1))

end

end A053830.P12799515026568093744

namespace A053830

/-- `A079782(n+1)%A173529(n+1)` -/
def P12799515026568093744.Spec : Prop :=
  ∀ n, P12799515026568093744.a n = A053830 n

end A053830

/-! ## A053830.P5955261771922363353

`A083685(n+1)%A173529(n+1)`
-/

namespace A053830.P5955261771922363353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A173529 (n + 1))

end

end A053830.P5955261771922363353

namespace A053830

/-- `A083685(n+1)%A173529(n+1)` -/
def P5955261771922363353.Spec : Prop :=
  ∀ n, P5955261771922363353.a n = A053830 n

end A053830

/-! ## A053830.P4912558651097253668

`A121934(n+1)%A173529(n+1)`
-/

namespace A053830.P4912558651097253668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A173529 (n + 1))

end

end A053830.P4912558651097253668

namespace A053830

/-- `A121934(n+1)%A173529(n+1)` -/
def P4912558651097253668.Spec : Prop :=
  ∀ n, P4912558651097253668.a n = A053830 n

end A053830

/-!
# A053831: Sum of digits of n written in base 11.

The programs for A053831, the canonical program `A053831.P12457755705641406991` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053831 has offset 0).

The definition of A053831 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053831.P1172953342308976068

`A055649(n)%99`
-/

namespace A053831.P1172953342308976068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055649 n) 99

end

end A053831.P1172953342308976068

namespace A053831

/-- `A055649(n)%99` -/
def P1172953342308976068.Spec : Prop :=
  ∀ n, P1172953342308976068.a n = A053831 n

end A053831

/-! ## A053831.P12457755705641406991

`n-A008592(A064458(n))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053831

/-- `n-A008592(A064458(n))` -/
def P12457755705641406991.Spec : Prop :=
  ∀ n, P12457755705641406991.a n = A053831 n

theorem P12457755705641406991.correct : P12457755705641406991.Spec := by
  intro n
  simp only [A053831]

end A053831

/-! ## A053831.P13475105953445020414

`abs(A008592(A064458(n))+A001489(n))`
-/

namespace A053831.P13475105953445020414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008592 (A064458 n).toNat + A001489 n|

end

end A053831.P13475105953445020414

namespace A053831

/-- `abs(A008592(A064458(n))+A001489(n))` -/
def P13475105953445020414.Spec : Prop :=
  ∀ n, P13475105953445020414.a n = A053831 n

end A053831

/-! ## A053831.P5006606094791255168

`A000027(n+1)-A017281(A064458(n))`
-/

namespace A053831.P5006606094791255168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) - A017281 (A064458 n).toNat

end

end A053831.P5006606094791255168

namespace A053831

/-- `A000027(n+1)-A017281(A064458(n))` -/
def P5006606094791255168.Spec : Prop :=
  ∀ n, P5006606094791255168.a n = A053831 n

/-- Found by the tactic `unfold_references`. -/
theorem P5006606094791255168.correct : P5006606094791255168.Spec := by
  intro n
  simp only [A053831, Nat.add_sub_cancel, A053831.P5006606094791255168.a, A053831.P12457755705641406991.a, A000027, A000027.P10331202704469894836.a, A008592, A008592.P4981059802862696142.a, A017281, A017281.P12372910670058171543.a, A064458, A064458.P10453265991465218882.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053831

/-! ## A053831.P15554818163463192744

`A008592(A064458(n))*A057428(n)+n`
-/

namespace A053831.P15554818163463192744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 (A064458 n).toNat * A057428 n + (n : ℤ)

end

end A053831.P15554818163463192744

namespace A053831

/-- `A008592(A064458(n))*A057428(n)+n` -/
def P15554818163463192744.Spec : Prop :=
  ∀ n, P15554818163463192744.a n = A053831 n

end A053831

/-! ## A053831.P17110878503981174045

`floor(log2(A113699(n+1)))`
-/

namespace A053831.P17110878503981174045
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A113699 (n + 1)).toNat

end

end A053831.P17110878503981174045

namespace A053831

/-- `floor(log2(A113699(n+1)))` -/
def P17110878503981174045.Spec : Prop :=
  ∀ n, (P17110878503981174045.a n : ℤ) = A053831 n

end A053831

/-! ## A053831.P13323616804577045631

`A000523(A113699(n+1))`
-/

namespace A053831.P13323616804577045631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A113699 (n + 1)).toNat

end

end A053831.P13323616804577045631

namespace A053831

/-- `A000523(A113699(n+1))` -/
def P13323616804577045631.Spec : Prop :=
  ∀ n, P13323616804577045631.a n = A053831 n

end A053831

/-!
# A053832: Sum of digits of n written in base 12.

The programs for A053832, the canonical program `A053832.P11224552307172374033` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053832 has offset 0).

The definition of A053832 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A064459, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A053832.P11224552307172374033

`n-11*A064459(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053832

/-- `n-11*A064459(n)` -/
def P11224552307172374033.Spec : Prop :=
  ∀ n, P11224552307172374033.a n = A053832 n

theorem P11224552307172374033.correct : P11224552307172374033.Spec := by
  intro n
  simp only [A053832]

end A053832

/-! ## A053832.P14148536859792279717

`A049872(n)%99`
-/

namespace A053832.P14148536859792279717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A049872 n) 99

end

end A053832.P14148536859792279717

namespace A053832

/-- `A049872(n)%99` -/
def P14148536859792279717.Spec : Prop :=
  ∀ n, P14148536859792279717.a n = A053832 n

end A053832

/-! ## A053832.P8956176785017541340

`n-A008593(A064459(n))`
-/

namespace A053832.P8956176785017541340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A008593 (A064459 n).toNat

end

end A053832.P8956176785017541340

namespace A053832

/-- `n-A008593(A064459(n))` -/
def P8956176785017541340.Spec : Prop :=
  ∀ n, P8956176785017541340.a n = A053832 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8956176785017541340.correct : P8956176785017541340.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053832] [A053832.P8956176785017541340.a, A053832.P11224552307172374033.a] [A008593, A008593.P2680892499938115192.a, A064459, A064459.P10824503332311968310.a]

end A053832

/-! ## A053832.P8814700816704815887

`A000027(n+1)-A017401(A064459(n))`
-/

namespace A053832.P8814700816704815887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) - A017401 (A064459 n).toNat

end

end A053832.P8814700816704815887

namespace A053832

/-- `A000027(n+1)-A017401(A064459(n))` -/
def P8814700816704815887.Spec : Prop :=
  ∀ n, P8814700816704815887.a n = A053832 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8814700816704815887.correct : P8814700816704815887.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053832] [A053832.P8814700816704815887.a, A053832.P11224552307172374033.a] [A000027, A000027.P10331202704469894836.a, A017401, A017401.P13777489390994228607.a, A064459, A064459.P10824503332311968310.a]

end A053832

/-! ## A053832.P14847549941842710327

`A048841(n)%A000267(n²)`
-/

namespace A053832.P14847549941842710327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048841 n) (A000267 (n ^ 2))

end

end A053832.P14847549941842710327

namespace A053832

/-- `A048841(n)%A000267(n²)` -/
def P14847549941842710327.Spec : Prop :=
  ∀ n, P14847549941842710327.a n = A053832 n

end A053832

/-! ## A053832.P103274744409375255

`(A121578(n+1)+n)/13`
-/

namespace A053832.P103274744409375255
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A121578 (n + 1) + (n : ℤ) : ℚ) / 13

end

end A053832.P103274744409375255

namespace A053832

/-- `(A121578(n+1)+n)/13` -/
def P103274744409375255.Spec : Prop :=
  ∀ n, P103274744409375255.a n = (A053832 n : ℚ)

end A053832

/-! ## A053832.P6410032330318487728

`A010881(A121578(n+1))+A010881(n)`
-/

namespace A053832.P6410032330318487728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010881 (A121578 (n + 1)).toNat + A010881 n

end

end A053832.P6410032330318487728

namespace A053832

/-- `A010881(A121578(n+1))+A010881(n)` -/
def P6410032330318487728.Spec : Prop :=
  ∀ n, P6410032330318487728.a n = A053832 n

end A053832

/-! ## A053832.P15547671172026279430

`A064459(A121578(n+1))+A064459(n)`
-/

namespace A053832.P15547671172026279430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064459 (A121578 (n + 1)).toNat + A064459 n

end

end A053832.P15547671172026279430

namespace A053832

/-- `A064459(A121578(n+1))+A064459(n)` -/
def P15547671172026279430.Spec : Prop :=
  ∀ n, P15547671172026279430.a n = A053832 n

end A053832

/-!
# A053833: Sum of digits of n written in base 13.

The programs for A053833, the canonical program `A053833.P8334433785575148508` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053833 has offset 0).

The definition of A053833 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053833.P116533015556538588

`A055648(n)%99`
-/

namespace A053833.P116533015556538588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055648 n) 99

end

end A053833.P116533015556538588

namespace A053833

/-- `A055648(n)%99` -/
def P116533015556538588.Spec : Prop :=
  ∀ n, P116533015556538588.a n = A053833 n

end A053833

/-! ## A053833.P8334433785575148508

`n-A008594(A090620(n))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053833

/-- `n-A008594(A090620(n))` -/
def P8334433785575148508.Spec : Prop :=
  ∀ n, P8334433785575148508.a n = A053833 n

theorem P8334433785575148508.correct : P8334433785575148508.Spec := by
  intro n
  simp only [A053833]

end A053833

/-! ## A053833.P10580443417865945895

`A028310(1+n)-A017533(A090620(n))`
-/

namespace A053833.P10580443417865945895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (1 + n) - A017533 (A090620 n).toNat

end

end A053833.P10580443417865945895

namespace A053833

/-- `A028310(1+n)-A017533(A090620(n))` -/
def P10580443417865945895.Spec : Prop :=
  ∀ n, P10580443417865945895.a n = A053833 n

end A053833

/-! ## A053833.P9629910870159367972

`A008619(2*n)-A017533(A090620(n))`
-/

namespace A053833.P9629910870159367972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * n) - A017533 (A090620 n).toNat

end

end A053833.P9629910870159367972

namespace A053833

/-- `A008619(2*n)-A017533(A090620(n))` -/
def P9629910870159367972.Spec : Prop :=
  ∀ n, P9629910870159367972.a n = A053833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9629910870159367972.correct : P9629910870159367972.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053833] [A053833.P9629910870159367972.a, A053833.P8334433785575148508.a] [A008594, A008594.P9877215682521385096.a, A008619, A008619.P16053834178911111118.a, A017533, A017533.P146508076441825746.a, A090620, A090620.P440755148048645582.a]

end A053833

/-! ## A053833.P4000676506348563182

`A008621(4*n)-A017533(A090620(n))`
-/

namespace A053833.P4000676506348563182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (4 * n) - A017533 (A090620 n).toNat

end

end A053833.P4000676506348563182

namespace A053833

/-- `A008621(4*n)-A017533(A090620(n))` -/
def P4000676506348563182.Spec : Prop :=
  ∀ n, P4000676506348563182.a n = A053833 n

end A053833

/-! ## A053833.P10137277981932017266

`A350505(A350506(n+1))-A017533(A090620(n))`
-/

namespace A053833.P10137277981932017266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350505 (A350506 (n + 1)).toNat - A017533 (A090620 n).toNat

end

end A053833.P10137277981932017266

namespace A053833

/-- `A350505(A350506(n+1))-A017533(A090620(n))` -/
def P10137277981932017266.Spec : Prop :=
  ∀ n, P10137277981932017266.a n = A053833 n

end A053833

/-! ## A053833.P2501806701019540956

`A004736(A000124(n))-A017533(A090620(n))`
-/

namespace A053833.P2501806701019540956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A000124 n).toNat - A017533 (A090620 n).toNat

end

end A053833.P2501806701019540956

namespace A053833

/-- `A004736(A000124(n))-A017533(A090620(n))` -/
def P2501806701019540956.Spec : Prop :=
  ∀ n, P2501806701019540956.a n = A053833 n

end A053833

/-! ## A053833.P10149942201227166327

`A007318(A000096(n+1)-1)-A017533(A090620(n))`
-/

namespace A053833.P10149942201227166327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A000096 (n + 1) - 1).toNat - A017533 (A090620 n).toNat

end

end A053833.P10149942201227166327

namespace A053833

/-- `A007318(A000096(n+1)-1)-A017533(A090620(n))` -/
def P10149942201227166327.Spec : Prop :=
  ∀ n, P10149942201227166327.a n = A053833 n

end A053833

/-!
# A053834: Sum of digits of n written in base 14.

The programs for A053834, the canonical program `A053834.P7687178758272888330` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053834 has offset 0).

The definition of A053834 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053834.P7687178758272888330

`A055647(n)%99`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A053834

/-- `A055647(n)%99` -/
def P7687178758272888330.Spec : Prop :=
  ∀ n, P7687178758272888330.a n = A053834 n

theorem P7687178758272888330.correct : P7687178758272888330.Spec := by
  intro n
  simp only [A053834]

end A053834

/-! ## A053834.P2315354758212899546

`A234575(A000217(abs(1-n)+15)-n)-1`
-/

namespace A053834.P2315354758212899546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234575 (A000217 (|1 - (n : ℤ)| + 15).toNat - (n : ℤ)).toNat - 1

end

end A053834.P2315354758212899546

namespace A053834

/-- `A234575(A000217(abs(1-n)+15)-n)-1` -/
def P2315354758212899546.Spec : Prop :=
  ∀ n, P2315354758212899546.a n = A053834 n

end A053834

/-! ## A053834.P14485435070722922970

`A096457(A048842(n))%A008574(n)`
-/

namespace A053834.P14485435070722922970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A096457 (A048842 n).toNat) (A008574 n)

end

end A053834.P14485435070722922970

namespace A053834

/-- `A096457(A048842(n))%A008574(n)` -/
def P14485435070722922970.Spec : Prop :=
  ∀ n, P14485435070722922970.a n = A053834 n

end A053834

/-! ## A053834.P17208152386602292569

`A053835(lt[A375473(n), A329603(2*(n+1))])`
-/

namespace A053834.P17208152386602292569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375473 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329603 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053835 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A053834.P17208152386602292569

namespace A053834

/-- `A053835(lt[A375473(n), A329603(2*(n+1))])` -/
def P17208152386602292569.Spec : Prop :=
  ∀ n, P17208152386602292569.a n = A053834 n

end A053834

/-!
# A053835: Sum of digits of n written in base 15.

The programs for A053835, there is no canonical definition to state claims against.
-/

/-! ## A053835.P10140364799600747303

`A055646(n)%99`
-/

namespace A053835.P10140364799600747303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055646 n) 99

end

end A053835.P10140364799600747303

/-! ## A053835.P6254653267675465641

`A053836(comp[16*n-1]%A332744(3*n+4))`
-/

namespace A053835.P6254653267675465641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (16 * n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053836 (Int.tmod (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) (A332744 (3 * n + 4))).toNat

end

end A053835.P6254653267675465641

/-! ## A053835.P4933563785865292302

`A234575(A000217(n+15)-n)-1`
-/

namespace A053835.P4933563785865292302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234575 (A000217 (n + 15) - (n : ℤ)).toNat - 1

end

end A053835.P4933563785865292302

/-! ## A053835.P16289217076648074045

`A053836(lt[A374998(n+1), 5])`
-/

namespace A053835.P16289217076648074045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374998 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053836 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A053835.P16289217076648074045

/-!
# A053836: Sum of digits of n written in base 16.

The programs for A053836, the canonical program `A053836.P6566921165131624833` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053836 has offset 0).

The definition of A053836 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053836.P1977813341315966630

`A055645(n)%99`
-/

namespace A053836.P1977813341315966630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055645 n) 99

end

end A053836.P1977813341315966630

namespace A053836

/-- `A055645(n)%99` -/
def P1977813341315966630.Spec : Prop :=
  ∀ n, P1977813341315966630.a n = A053836 n

end A053836

/-! ## A053836.P6566921165131624833

`n-15*A054900(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053836

/-- `n-15*A054900(n)` -/
def P6566921165131624833.Spec : Prop :=
  ∀ n, P6566921165131624833.a n = A053836 n

theorem P6566921165131624833.correct : P6566921165131624833.Spec := by
  intro n
  simp only [A053836]

end A053836

/-! ## A053836.P607110916755149332

`A125169(n)%(A054900(n)+1+n)`
-/

namespace A053836.P607110916755149332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A125169 n) (A054900 n + 1 + (n : ℤ))

end

end A053836.P607110916755149332

namespace A053836

/-- `A125169(n)%(A054900(n)+1+n)` -/
def P607110916755149332.Spec : Prop :=
  ∀ n, P607110916755149332.a n = A053836 n

end A053836

/-! ## A053836.P14265863398985523490

`(A217558(n)+n)/17`
-/

namespace A053836.P14265863398985523490
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A217558 n + (n : ℤ) : ℚ) / 17

end

end A053836.P14265863398985523490

namespace A053836

/-- `(A217558(n)+n)/17` -/
def P14265863398985523490.Spec : Prop :=
  ∀ n, P14265863398985523490.a n = (A053836 n : ℚ)

end A053836

/-! ## A053836.P13483344927609273145

`A106618(A217558(n)+n)`
-/

namespace A053836.P13483344927609273145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106618 (A217558 n + (n : ℤ)).toNat

end

end A053836.P13483344927609273145

namespace A053836

/-- `A106618(A217558(n)+n)` -/
def P13483344927609273145.Spec : Prop :=
  ∀ n, P13483344927609273145.a n = A053836 n

end A053836

/-! ## A053836.P7298144933551671606

`A054900(n)+A054900(A217558(n))`
-/

namespace A053836.P7298144933551671606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054900 n + A054900 (A217558 n).toNat

end

end A053836.P7298144933551671606

namespace A053836

/-- `A054900(n)+A054900(A217558(n))` -/
def P7298144933551671606.Spec : Prop :=
  ∀ n, P7298144933551671606.a n = A053836 n

end A053836

/-! ## A053836.P4564240078372004675

`(∑[val(C(4, n+1)+n, 16)]+n%16)%(A069675(n+1)^3)`
-/

namespace A053836.P4564240078372004675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Nat.choose 4 (n + 1) + n) 16

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j + n % 16 : ℕ) : ℤ) (A069675 (n + 1) ^ 3)

end

end A053836.P4564240078372004675

namespace A053836

/-- `(∑[val(C(4, n+1)+n, 16)]+n%16)%(A069675(n+1)^3)` -/
def P4564240078372004675.Spec : Prop :=
  ∀ n, P4564240078372004675.a n = A053836 n

end A053836

/-! ## A053836.P15176187430634418432

`A002377(A065033(2*n))%A023443(A204985(n+1))`
-/

namespace A053836.P15176187430634418432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002377 (A065033 (2 * n)).toNat) (A023443 (A204985 (n + 1)).toNat)

end

end A053836.P15176187430634418432

namespace A053836

/-- `A002377(A065033(2*n))%A023443(A204985(n+1))` -/
def P15176187430634418432.Spec : Prop :=
  ∀ n, P15176187430634418432.a n = A053836 n

end A053836

/-! ## A053836.P17613513407696210979

`A002377(abs(1-n)+1)%A272606(n+1)`
-/

namespace A053836.P17613513407696210979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002377 (|1 - (n : ℤ)| + 1).toNat) (A272606 (n + 1))

end

end A053836.P17613513407696210979

namespace A053836

/-- `A002377(abs(1-n)+1)%A272606(n+1)` -/
def P17613513407696210979.Spec : Prop :=
  ∀ n, P17613513407696210979.a n = A053836 n

end A053836

/-! ## A053836.P16335837480405574040

`A004457(A115420(n+1))%31`
-/

namespace A053836.P16335837480405574040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004457 (A115420 (n + 1)).toNat) 31

end

end A053836.P16335837480405574040

namespace A053836

/-- `A004457(A115420(n+1))%31` -/
def P16335837480405574040.Spec : Prop :=
  ∀ n, P16335837480405574040.a n = A053836 n

end A053836

/-!
# A053837: Sum of digits of n modulo 10.

The programs for A053837, the canonical program `A053837.P1951223835563838367` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053837 has offset 0).

The definition of A053837 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A053837.P7135509202729628170

`(n+a(floor(n/10)))%10` with `a(0)=0`
-/

namespace A053837.P7135509202729628170
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (n + a ⌊(n : ℚ) / 10⌋.toNat) % 10

end

end A053837.P7135509202729628170

namespace A053837

/-- `(n+a(floor(n/10)))%10` -/
def P7135509202729628170.Spec : Prop :=
  ∀ n, (P7135509202729628170.a n : ℤ) = A053837 n

end A053837

/-! ## A053837.P630890980633420304

`A007953(n)%10`
-/

namespace A053837.P630890980633420304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007953 n) 10

end

end A053837.P630890980633420304

namespace A053837

/-- `A007953(n)%10` -/
def P630890980633420304.Spec : Prop :=
  ∀ n, P630890980633420304.a n = A053837 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P630890980633420304.correct : P630890980633420304.Spec := by
  sequence_tactic Tactics.offset_window_closers [A053837] [A053837.P630890980633420304.a, A053837.P1951223835563838367.a] []

end A053837

/-! ## A053837.P1951223835563838367

`A010879(A007953(n))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053837

/-- `A010879(A007953(n))` -/
def P1951223835563838367.Spec : Prop :=
  ∀ n, P1951223835563838367.a n = A053837 n

theorem P1951223835563838367.correct : P1951223835563838367.Spec := by
  intro n
  simp only [A053837]

end A053837

/-! ## A053837.P15917436665409471059

`∑{digits}[n, #]%10`
-/

namespace A053837.P15917436665409471059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum % 10

end

end A053837.P15917436665409471059

namespace A053837

/-- `∑{digits}[n, #]%10` -/
def P15917436665409471059.Spec : Prop :=
  ∀ n, (P15917436665409471059.a n : ℤ) = A053837 n

end A053837

/-! ## A053837.P4769217248689553482

`log(∏{digits}[n, exp(#)])%10`
-/

namespace A053837.P4769217248689553482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.log ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Real.exp (x : ℝ)).prod)) 10

end

end A053837.P4769217248689553482

namespace A053837

/-- `log(∏{digits}[n, exp(#)])%10` -/
def P4769217248689553482.Spec : Prop :=
  ∀ n, P4769217248689553482.a n = A053837 n

end A053837

/-! ## A053837.P13108549612973167067

`log2(∏{digits}[n, 2^#])%10`
-/

namespace A053837.P13108549612973167067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.logb 2 ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 2 ^ x).prod : ℕ) : ℝ))) 10

end

end A053837.P13108549612973167067

namespace A053837

/-- `log2(∏{digits}[n, 2^#])%10` -/
def P13108549612973167067.Spec : Prop :=
  ∀ n, P13108549612973167067.a n = A053837 n

end A053837

/-! ## A053837.P6786863750945407869

`val(∏{digits}[n, 2^#], 2)%10`
-/

namespace A053837.P6786863750945407869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 2 ^ x).prod 2 % 10

end

end A053837.P6786863750945407869

namespace A053837

/-- `val(∏{digits}[n, 2^#], 2)%10` -/
def P6786863750945407869.Spec : Prop :=
  ∀ n, (P6786863750945407869.a n : ℤ) = A053837 n

end A053837

/-! ## A053837.P12279033156188042379

`A055014(n)%10`
-/

namespace A053837.P12279033156188042379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055014 n) 10

end

end A053837.P12279033156188042379

namespace A053837

/-- `A055014(n)%10` -/
def P12279033156188042379.Spec : Prop :=
  ∀ n, P12279033156188042379.a n = A053837 n

end A053837

/-! ## A053837.P4048669800804484874

`A065039(n)%10`
-/

namespace A053837.P4048669800804484874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065039 n) 10

end

end A053837.P4048669800804484874

namespace A053837

/-- `A065039(n)%10` -/
def P4048669800804484874.Spec : Prop :=
  ∀ n, P4048669800804484874.a n = A053837 n

end A053837

/-! ## A053837.P11559653700645369958

`A108773(n)%10`
-/

namespace A053837.P11559653700645369958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108773 n) 10

end

end A053837.P11559653700645369958

namespace A053837

/-- `A108773(n)%10` -/
def P11559653700645369958.Spec : Prop :=
  ∀ n, P11559653700645369958.a n = A053837 n

end A053837

/-! ## A053837.P11504398781145639828

`A171397(n)%10`
-/

namespace A053837.P11504398781145639828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A171397 n) 10

end

end A053837.P11504398781145639828

namespace A053837

/-- `A171397(n)%10` -/
def P11504398781145639828.Spec : Prop :=
  ∀ n, P11504398781145639828.a n = A053837 n

end A053837

/-! ## A053837.P15486496793586983792

`A226134(n)%10`
-/

namespace A053837.P15486496793586983792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A226134 n) 10

end

end A053837.P15486496793586983792

namespace A053837

/-- `A226134(n)%10` -/
def P15486496793586983792.Spec : Prop :=
  ∀ n, P15486496793586983792.a n = A053837 n

end A053837

/-! ## A053837.P11432539225868431061

`A389882(n)%10`
-/

namespace A053837.P11432539225868431061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A389882 n) 10

end

end A053837.P11432539225868431061

namespace A053837

/-- `A389882(n)%10` -/
def P11432539225868431061.Spec : Prop :=
  ∀ n, P11432539225868431061.a n = A053837 n

end A053837

/-! ## A053837.P15799362931619300076

`A010879(∑{digits}[n, #])`
-/

namespace A053837.P15799362931619300076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A053837.P15799362931619300076

namespace A053837

/-- `A010879(∑{digits}[n, #])` -/
def P15799362931619300076.Spec : Prop :=
  ∀ n, P15799362931619300076.a n = A053837 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15799362931619300076.correct : P15799362931619300076.Spec := by
  sequence_tactic Tactics.offset_window_closers [A053837] [A053837.P15799362931619300076.f1, A053837.P15799362931619300076.a, A053837.P1951223835563838367.a] []

end A053837

/-! ## A053837.P1223606952879073233

`A144468(3*A007953(n))`
-/

namespace A053837.P1223606952879073233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144468 (3 * A007953 n).toNat

end

end A053837.P1223606952879073233

namespace A053837

/-- `A144468(3*A007953(n))` -/
def P1223606952879073233.Spec : Prop :=
  ∀ n, P1223606952879073233.a n = A053837 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1223606952879073233.correct : P1223606952879073233.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053837] [A053837.P1223606952879073233.a, A053837.P1951223835563838367.a] [A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A010879, A010879.P10561743211919002802.a, A144468, A144468.P728365568732059719.a]

end A053837

/-! ## A053837.P6351984198963050042

`A131579(7*A007953(n))`
-/

namespace A053837.P6351984198963050042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131579 (7 * A007953 n).toNat

end

end A053837.P6351984198963050042

namespace A053837

/-- `A131579(7*A007953(n))` -/
def P6351984198963050042.Spec : Prop :=
  ∀ n, P6351984198963050042.a n = A053837 n

end A053837

/-! ## A053837.P5150418992230677139

`A008960(A118880(n))`
-/

namespace A053837.P5150418992230677139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008960 (A118880 n).toNat

end

end A053837.P5150418992230677139

namespace A053837

/-- `A008960(A118880(n))` -/
def P5150418992230677139.Spec : Prop :=
  ∀ n, P5150418992230677139.a n = A053837 n

end A053837

/-!
# A053838: a(n) = (sum of digits of n written in base 3) modulo 3.

The programs for A053838, the canonical program `A053838.P12960240221396794079` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053838 has offset 0).

The definition of A053838 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A053838.P15182348743162683889

`(n+a(floor(n/3)))%3` with `a(0)=0`
-/

namespace A053838.P15182348743162683889
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (n + a ⌊(n : ℚ) / 3⌋.toNat) % 3

end

end A053838.P15182348743162683889

namespace A053838

/-- `(n+a(floor(n/3)))%3` -/
def P15182348743162683889.Spec : Prop :=
  ∀ n, (P15182348743162683889.a n : ℤ) = A053838 n

end A053838

/-! ## A053838.P17013492096252001624

`A004128(n)%3`
-/

namespace A053838.P17013492096252001624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004128 n) 3

end

end A053838.P17013492096252001624

namespace A053838

/-- `A004128(n)%3` -/
def P17013492096252001624.Spec : Prop :=
  ∀ n, P17013492096252001624.a n = A053838 n

end A053838

/-! ## A053838.P12960240221396794079

`A010872(A053735(n))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A053838

/-- `A010872(A053735(n))` -/
def P12960240221396794079.Spec : Prop :=
  ∀ n, P12960240221396794079.a n = A053838 n

theorem P12960240221396794079.correct : P12960240221396794079.Spec := by
  intro n
  simp only [A053838]

end A053838

/-! ## A053838.P4076822768927003706

`(val(n, 3)+a(n-1)+1)%3` with `a(0)=0`
-/

namespace A053838.P4076822768927003706
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (SequenceMachineLib.valuation n 3 + (a (n - 1) + 1)) % 3

end

end A053838.P4076822768927003706

namespace A053838

/-- `(val(n, 3)+a(n-1)+1)%3` -/
def P4076822768927003706.Spec : Prop :=
  ∀ n, (P4076822768927003706.a n : ℤ) = A053838 n

end A053838

/-! ## A053838.P12809427447904747583

`A007089(n)%3`
-/

namespace A053838.P12809427447904747583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007089 n) 3

end

end A053838.P12809427447904747583

namespace A053838

/-- `A007089(n)%3` -/
def P12809427447904747583.Spec : Prop :=
  ∀ n, P12809427447904747583.a n = A053838 n

end A053838

/-! ## A053838.P18071263276340876476

`A023717(n)%3`
-/

namespace A053838.P18071263276340876476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023717 n) 3

end

end A053838.P18071263276340876476

namespace A053838

/-- `A023717(n)%3` -/
def P18071263276340876476.Spec : Prop :=
  ∀ n, P18071263276340876476.a n = A053838 n

end A053838

/-! ## A053838.P16445350382659220465

`A037455(n)%3`
-/

namespace A053838.P16445350382659220465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037455 n) 3

end

end A053838.P16445350382659220465

namespace A053838

/-- `A037455(n)%3` -/
def P16445350382659220465.Spec : Prop :=
  ∀ n, P16445350382659220465.a n = A053838 n

end A053838

/-! ## A053838.P10187967905675888754

`A038586(n)%3`
-/

namespace A053838.P10187967905675888754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038586 n) 3

end

end A053838.P10187967905675888754

namespace A053838

/-- `A038586(n)%3` -/
def P10187967905675888754.Spec : Prop :=
  ∀ n, P10187967905675888754.a n = A053838 n

end A053838

/-! ## A053838.P5409063300758940092

`A046031(n)%3`
-/

namespace A053838.P5409063300758940092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046031 n) 3

end

end A053838.P5409063300758940092

namespace A053838

/-- `A046031(n)%3` -/
def P5409063300758940092.Spec : Prop :=
  ∀ n, P5409063300758940092.a n = A053838 n

end A053838

/-! ## A053838.P10824749284892376761

`A053735(n)%3`
-/

namespace A053838.P10824749284892376761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053735 n) 3

end

end A053838.P10824749284892376761

namespace A053838

/-- `A053735(n)%3` -/
def P10824749284892376761.Spec : Prop :=
  ∀ n, P10824749284892376761.a n = A053838 n

end A053838

/-! ## A053838.P15305557039366356720

`A092292(n)%3`
-/

namespace A053838.P15305557039366356720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A092292 n) 3

end

end A053838.P15305557039366356720

namespace A053838

/-- `A092292(n)%3` -/
def P15305557039366356720.Spec : Prop :=
  ∀ n, P15305557039366356720.a n = A053838 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15305557039366356720.correct : P15305557039366356720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053838] [A053838.P15305557039366356720.a, A053838.P12960240221396794079.a] [A010872, A010872.P9752549328412734763.a, A053735, A053735.P3640341592284089632.a, A092292, A092292.P6908978587120229622.a, A054861, A054861.P6137810495506521191.a]

end A053838

/-! ## A053838.P9913375820363934954

`A105529(n)%3`
-/

namespace A053838.P9913375820363934954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A105529 n) 3

end

end A053838.P9913375820363934954

namespace A053838

/-- `A105529(n)%3` -/
def P9913375820363934954.Spec : Prop :=
  ∀ n, P9913375820363934954.a n = A053838 n

end A053838

/-! ## A053838.P692457016174340711

`A159958(n)%3`
-/

namespace A053838.P692457016174340711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A159958 n) 3

end

end A053838.P692457016174340711

namespace A053838

/-- `A159958(n)%3` -/
def P692457016174340711.Spec : Prop :=
  ∀ n, P692457016174340711.a n = A053838 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P692457016174340711.correct : P692457016174340711.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053838] [A053838.P692457016174340711.a, A053838.P12960240221396794079.a] [A010872, A010872.P9752549328412734763.a, A053735, A053735.P3640341592284089632.a, A159958, A159958.P5388450425677827811.a, A054861, A054861.P6137810495506521191.a]

end A053838

/-! ## A053838.P15309836717977759826

`A305877(n)%3`
-/

namespace A053838.P15309836717977759826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A305877 n) 3

end

end A053838.P15309836717977759826

namespace A053838

/-- `A305877(n)%3` -/
def P15309836717977759826.Spec : Prop :=
  ∀ n, P15309836717977759826.a n = A053838 n

end A053838

/-! ## A053838.P2748416001958549025

`C(2, A090239(n)²)`
-/

namespace A053838.P2748416001958549025
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A090239 n ^ 2).toNat

end

end A053838.P2748416001958549025

namespace A053838

/-- `C(2, A090239(n)²)` -/
def P2748416001958549025.Spec : Prop :=
  ∀ n, (P2748416001958549025.a n : ℤ) = A053838 n

end A053838

/-! ## A053838.P5610843772074236490

`log2(gcd(4, A090193(n)))`
-/

namespace A053838.P5610843772074236490
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 4 (A090193 n) : ℝ)

end

end A053838.P5610843772074236490

namespace A053838

/-- `log2(gcd(4, A090193(n)))` -/
def P5610843772074236490.Spec : Prop :=
  ∀ n, P5610843772074236490.a n = (A053838 n : ℝ)

end A053838

/-! ## A053838.P3509631616791307086

`A026600(n+1)-1`
-/

namespace A053838.P3509631616791307086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026600 (n + 1) - 1

end

end A053838.P3509631616791307086

namespace A053838

/-- `A026600(n+1)-1` -/
def P3509631616791307086.Spec : Prop :=
  ∀ n, P3509631616791307086.a n = A053838 n

end A053838

/-! ## A053838.P1868513082529056218

`A343810(n+1)%3`
-/

namespace A053838.P1868513082529056218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A343810 (n + 1)) 3

end

end A053838.P1868513082529056218

namespace A053838

/-- `A343810(n+1)%3` -/
def P1868513082529056218.Spec : Prop :=
  ∀ n, P1868513082529056218.a n = A053838 n

end A053838

/-! ## A053838.P4607273527076351621

`3*(n+1)-A026603(n+1)`
-/

namespace A053838.P4607273527076351621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * (n + 1) : ℤ) - A026603 (n + 1)

end

end A053838.P4607273527076351621

namespace A053838

/-- `3*(n+1)-A026603(n+1)` -/
def P4607273527076351621.Spec : Prop :=
  ∀ n, P4607273527076351621.a n = A053838 n

end A053838

/-!
# A053839: a(n) = (sum of digits of n written in base 4) modulo 4.

The programs for A053839, the canonical program `A053839.P2067355896077085715` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053839 has offset 0).

The definition of A053839 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A053839.P2067355896077085715

`A010873(A053737(n))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A053839

/-- `A010873(A053737(n))` -/
def P2067355896077085715.Spec : Prop :=
  ∀ n, P2067355896077085715.a n = A053839 n

theorem P2067355896077085715.correct : P2067355896077085715.Spec := by
  intro n
  simp only [A053839]

end A053839

/-! ## A053839.P1902630261406804025

`(a(floor(n/4))+n)%4` with `a(0)=0`
-/

namespace A053839.P1902630261406804025
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (a ⌊(n : ℚ) / 4⌋.toNat + n) % 4

end

end A053839.P1902630261406804025

namespace A053839

/-- `(a(floor(n/4))+n)%4` -/
def P1902630261406804025.Spec : Prop :=
  ∀ n, (P1902630261406804025.a n : ℤ) = A053839 n

end A053839

/-! ## A053839.P12203335743246591665

`and(3, a(floor(n/4))+n)` with `a(0)=0`
-/

namespace A053839.P12203335743246591665
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.land 3 (a ⌊(n : ℚ) / 4⌋.toNat + n)

end

end A053839.P12203335743246591665

namespace A053839

/-- `and(3, a(floor(n/4))+n)` -/
def P12203335743246591665.Spec : Prop :=
  ∀ n, (P12203335743246591665.a n : ℤ) = A053839 n

end A053839

/-! ## A053839.P502499538440892587

`record[val(n, 4)-a(n-1)]%4` with `a(0)=0`
-/

namespace A053839.P502499538440892587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (SequenceMachineLib.valuation n 4 : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 4

end

end A053839.P502499538440892587

namespace A053839

/-- `record[val(n, 4)-a(n-1)]%4` -/
def P502499538440892587.Spec : Prop :=
  ∀ n, P502499538440892587.a n = A053839 n

end A053839

/-! ## A053839.P11435327379521629653

`and(3, record[val(n, 4)-a(n-1)])` with `a(0)=0`
-/

namespace A053839.P11435327379521629653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (SequenceMachineLib.valuation n 4 : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A053839.P11435327379521629653

namespace A053839

/-- `and(3, record[val(n, 4)-a(n-1)])` -/
def P11435327379521629653.Spec : Prop :=
  ∀ n, P11435327379521629653.a n = A053839 n

end A053839

/-! ## A053839.P6027101179367017

`(val(n, 4)+a(n-1)+1)%4` with `a(0)=0`
-/

namespace A053839.P6027101179367017
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (SequenceMachineLib.valuation n 4 + (a (n - 1) + 1)) % 4

end

end A053839.P6027101179367017

namespace A053839

/-- `(val(n, 4)+a(n-1)+1)%4` -/
def P6027101179367017.Spec : Prop :=
  ∀ n, (P6027101179367017.a n : ℤ) = A053839 n

end A053839

/-! ## A053839.P10400365720789827092

`A273149(n)-1`
-/

namespace A053839.P10400365720789827092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273149 n - 1

end

end A053839.P10400365720789827092

namespace A053839

/-- `A273149(n)-1` -/
def P10400365720789827092.Spec : Prop :=
  ∀ n, P10400365720789827092.a n = A053839 n

/-- Found by the tactic `unfold_references`. -/
theorem P10400365720789827092.correct : P10400365720789827092.Spec := by
  intro n
  simp only [A053839, Nat.add_sub_cancel, A053839.P10400365720789827092.a, A053839.P2067355896077085715.a, A010873, A010873.P1599048511093929465.a, A053737, A053737.P2884229603739038868.a, A273149, A273149.P13038668691077749708.a, A054893, A054893.P4971289715501713883.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053839

/-! ## A053839.P3441424911872660414

`A037463(n)%4`
-/

namespace A053839.P3441424911872660414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037463 n) 4

end

end A053839.P3441424911872660414

namespace A053839

/-- `A037463(n)%4` -/
def P3441424911872660414.Spec : Prop :=
  ∀ n, P3441424911872660414.a n = A053839 n

end A053839

/-! ## A053839.P14078859206890636024

`A053737(n)%4`
-/

namespace A053839.P14078859206890636024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053737 n) 4

end

end A053839.P14078859206890636024

namespace A053839

/-- `A053737(n)%4` -/
def P14078859206890636024.Spec : Prop :=
  ∀ n, P14078859206890636024.a n = A053839 n

end A053839

/-! ## A053839.P743975293341387152

`A087069(n)%4`
-/

namespace A053839.P743975293341387152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A087069 n) 4

end

end A053839.P743975293341387152

namespace A053839

/-- `A087069(n)%4` -/
def P743975293341387152.Spec : Prop :=
  ∀ n, P743975293341387152.a n = A053839 n

end A053839

/-! ## A053839.P14918070528838724902

`A247891(n)%4`
-/

namespace A053839.P14918070528838724902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A247891 n) 4

end

end A053839.P14918070528838724902

namespace A053839

/-- `A247891(n)%4` -/
def P14918070528838724902.Spec : Prop :=
  ∀ n, P14918070528838724902.a n = A053839 n

end A053839

/-! ## A053839.P8018439706544739069

`A020654(n+1)%4`
-/

namespace A053839.P8018439706544739069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020654 (n + 1)) 4

end

end A053839.P8018439706544739069

namespace A053839

/-- `A020654(n+1)%4` -/
def P8018439706544739069.Spec : Prop :=
  ∀ n, P8018439706544739069.a n = A053839 n

end A053839

/-! ## A053839.P5733429728872012315

`(A020655(n+1)-1)%4`
-/

namespace A053839.P5733429728872012315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020655 (n + 1) - 1) 4

end

end A053839.P5733429728872012315

namespace A053839

/-- `(A020655(n+1)-1)%4` -/
def P5733429728872012315.Spec : Prop :=
  ∀ n, P5733429728872012315.a n = A053839 n

end A053839

/-! ## A053839.P8223813837581062079

`and(3, -(A287554(n+1)+1))`
-/

namespace A053839.P8223813837581062079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (-(A287554 (n + 1) + 1))

end

end A053839.P8223813837581062079

namespace A053839

/-- `and(3, -(A287554(n+1)+1))` -/
def P8223813837581062079.Spec : Prop :=
  ∀ n, P8223813837581062079.a n = A053839 n

end A053839

/-! ## A053839.P11190194205908053226

`4*(n+1)-A287555(n+1)`
-/

namespace A053839.P11190194205908053226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (n + 1) : ℤ) - A287555 (n + 1)

end

end A053839.P11190194205908053226

namespace A053839

/-- `4*(n+1)-A287555(n+1)` -/
def P11190194205908053226.Spec : Prop :=
  ∀ n, P11190194205908053226.a n = A053839 n

/-- Found by the tactic `unfold_references`. -/
theorem P11190194205908053226.correct : P11190194205908053226.Spec := by
  intro n
  simp only [A053839, Nat.add_sub_cancel, A053839.P11190194205908053226.a, A053839.P2067355896077085715.a, A010873, A010873.P1599048511093929465.a, A053737, A053737.P2884229603739038868.a, A287555, A287555.P853673800569344600.a, A004766, A004766.P16471747092736184313.a, A054893, A054893.P4971289715501713883.a, A273149, A273149.P13038668691077749708.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053839

/-! ## A053839.P7117107909109792081

`A001538(n)%A273149(n)`
-/

namespace A053839.P7117107909109792081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001538 n) (A273149 n)

end

end A053839.P7117107909109792081

namespace A053839

/-- `A001538(n)%A273149(n)` -/
def P7117107909109792081.Spec : Prop :=
  ∀ n, P7117107909109792081.a n = A053839 n

end A053839

/-! ## A053839.P8458832172556775632

`A002146(n)%A273149(n)`
-/

namespace A053839.P8458832172556775632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002146 n) (A273149 n)

end

end A053839.P8458832172556775632

namespace A053839

/-- `A002146(n)%A273149(n)` -/
def P8458832172556775632.Spec : Prop :=
  ∀ n, P8458832172556775632.a n = A053839 n

end A053839

/-! ## A053839.P13594872015615928380

`A002148(n)%A273149(n)`
-/

namespace A053839.P13594872015615928380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002148 n) (A273149 n)

end

end A053839.P13594872015615928380

namespace A053839

/-- `A002148(n)%A273149(n)` -/
def P13594872015615928380.Spec : Prop :=
  ∀ n, P13594872015615928380.a n = A053839 n

end A053839

/-! ## A053839.P16568630759903091973

`A017653(n)%A273149(n)`
-/

namespace A053839.P16568630759903091973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017653 n) (A273149 n)

end

end A053839.P16568630759903091973

namespace A053839

/-- `A017653(n)%A273149(n)` -/
def P16568630759903091973.Spec : Prop :=
  ∀ n, P16568630759903091973.a n = A053839 n

end A053839

/-! ## A053839.P12963983619300523102

`A017655(n)%A273149(n)`
-/

namespace A053839.P12963983619300523102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017655 n) (A273149 n)

end

end A053839.P12963983619300523102

namespace A053839

/-- `A017655(n)%A273149(n)` -/
def P12963983619300523102.Spec : Prop :=
  ∀ n, P12963983619300523102.a n = A053839 n

end A053839

/-!
# A053840: (Sum of digits of n written in base 5) modulo 5.

The programs for A053840, the canonical program `A053840.P4860895383705530862` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053840 has offset 0).

The definition of A053840 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A053840.P4860895383705530862

`A010874(A053824(n))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A053840

/-- `A010874(A053824(n))` -/
def P4860895383705530862.Spec : Prop :=
  ∀ n, P4860895383705530862.a n = A053840 n

theorem P4860895383705530862.correct : P4860895383705530862.Spec := by
  intro n
  simp only [A053840]

end A053840

/-! ## A053840.P5986066494613712410

`(a(floor(n/5))+n)%5` with `a(0)=0`
-/

namespace A053840.P5986066494613712410
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (a ⌊(n : ℚ) / 5⌋.toNat + n) % 5

end

end A053840.P5986066494613712410

namespace A053840

/-- `(a(floor(n/5))+n)%5` -/
def P5986066494613712410.Spec : Prop :=
  ∀ n, (P5986066494613712410.a n : ℤ) = A053840 n

end A053840

/-! ## A053840.P232609953803768351

`(val(n, 5)+a(n-1)+1)%5` with `a(0)=0`
-/

namespace A053840.P232609953803768351
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (SequenceMachineLib.valuation n 5 + (a (n - 1) + 1)) % 5

end

end A053840.P232609953803768351

namespace A053840

/-- `(val(n, 5)+a(n-1)+1)%5` -/
def P232609953803768351.Spec : Prop :=
  ∀ n, (P232609953803768351.a n : ℤ) = A053840 n

end A053840

/-! ## A053840.P11194000004335896560

`A037465(n)%5`
-/

namespace A053840.P11194000004335896560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037465 n) 5

end

end A053840.P11194000004335896560

namespace A053840

/-- `A037465(n)%5` -/
def P11194000004335896560.Spec : Prop :=
  ∀ n, P11194000004335896560.a n = A053840 n

end A053840

/-! ## A053840.P9829238437280321732

`A053824(n)%5`
-/

namespace A053840.P9829238437280321732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053824 n) 5

end

end A053840.P9829238437280321732

namespace A053840

/-- `A053824(n)%5` -/
def P9829238437280321732.Spec : Prop :=
  ∀ n, P9829238437280321732.a n = A053840 n

end A053840

/-! ## A053840.P15593671940325290116

`A191610(n+1)%5`
-/

namespace A053840.P15593671940325290116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A191610 (n + 1)) 5

end

end A053840.P15593671940325290116

namespace A053840

/-- `A191610(n+1)%5` -/
def P15593671940325290116.Spec : Prop :=
  ∀ n, P15593671940325290116.a n = A053840 n

end A053840

/-! ## A053840.P13867000127717002602

`A010874(A037465(n))`
-/

namespace A053840.P13867000127717002602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010874 (A037465 n).toNat

end

end A053840.P13867000127717002602

namespace A053840

/-- `A010874(A037465(n))` -/
def P13867000127717002602.Spec : Prop :=
  ∀ n, P13867000127717002602.a n = A053840 n

end A053840

/-! ## A053840.P6574390922743387101

`A303789(A037466(n))%5`
-/

namespace A053840.P6574390922743387101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A303789 (A037466 n).toNat) 5

end

end A053840.P6574390922743387101

namespace A053840

/-- `A303789(A037466(n))%5` -/
def P6574390922743387101.Spec : Prop :=
  ∀ n, P6574390922743387101.a n = A053840 n

end A053840

/-! ## A053840.P11209227115955786733

`A027868(A008587(n))%5`
-/

namespace A053840.P11209227115955786733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027868 (A008587 n).toNat) 5

end

end A053840.P11209227115955786733

namespace A053840

/-- `A027868(A008587(n))%5` -/
def P11209227115955786733.Spec : Prop :=
  ∀ n, P11209227115955786733.a n = A053840 n

end A053840

/-! ## A053840.P12882306118062775334

`A027868(A146951(n))%5`
-/

namespace A053840.P12882306118062775334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027868 (A146951 n).toNat) 5

end

end A053840.P12882306118062775334

namespace A053840

/-- `A027868(A146951(n))%5` -/
def P12882306118062775334.Spec : Prop :=
  ∀ n, P12882306118062775334.a n = A053840 n

end A053840

/-! ## A053840.P1442918233355555609

`∑[∑{d}[n, A001222(A014963(5*#))]]%5`
-/

namespace A053840.P1442918233355555609
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A001222 (A014963 (5 * d)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 5

end

end A053840.P1442918233355555609

namespace A053840

/-- `∑[∑{d}[n, A001222(A014963(5*#))]]%5` -/
def P1442918233355555609.Spec : Prop :=
  ∀ n, P1442918233355555609.a n = A053840 n

end A053840

/-! ## A053840.P9094517605528303111

`A007953(A007091(n))%5`
-/

namespace A053840.P9094517605528303111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007953 (A007091 n).toNat) 5

end

end A053840.P9094517605528303111

namespace A053840

/-- `A007953(A007091(n))%5` -/
def P9094517605528303111.Spec : Prop :=
  ∀ n, P9094517605528303111.a n = A053840 n

end A053840

/-! ## A053840.P12207237963651537195

`A007953(lt[A054055(n), 5])%5`
-/

namespace A053840.P12207237963651537195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054055 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007953 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)) 5

end

end A053840.P12207237963651537195

namespace A053840

/-- `A007953(lt[A054055(n), 5])%5` -/
def P12207237963651537195.Spec : Prop :=
  ∀ n, P12207237963651537195.a n = A053840 n

end A053840

/-! ## A053840.P8026177949591492605

`A007953(eq[n, A167831(n)])%5`
-/

namespace A053840.P8026177949591492605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167831 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007953 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)) 5

end

end A053840.P8026177949591492605

namespace A053840

/-- `A007953(eq[n, A167831(n)])%5` -/
def P8026177949591492605.Spec : Prop :=
  ∀ n, P8026177949591492605.a n = A053840 n

end A053840

/-!
# A053841: (Sum of digits of n written in base 6) modulo 6.

The programs for A053841, the canonical program `A053841.P1470426052583301090` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053841 has offset 0).

The definition of A053841 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A053841.P1470426052583301090

`A010875(A053827(n))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A053841

/-- `A010875(A053827(n))` -/
def P1470426052583301090.Spec : Prop :=
  ∀ n, P1470426052583301090.a n = A053841 n

theorem P1470426052583301090.correct : P1470426052583301090.Spec := by
  intro n
  simp only [A053841]

end A053841

/-! ## A053841.P7628952452787620156

`A053827(n)%6`
-/

namespace A053841.P7628952452787620156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053827 n) 6

end

end A053841.P7628952452787620156

namespace A053841

/-- `A053827(n)%6` -/
def P7628952452787620156.Spec : Prop :=
  ∀ n, P7628952452787620156.a n = A053841 n

end A053841

/-! ## A053841.P1444993777156554266

`A020657(1+n)%6`
-/

namespace A053841.P1444993777156554266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020657 (1 + n)) 6

end

end A053841.P1444993777156554266

namespace A053841

/-- `A020657(1+n)%6` -/
def P1444993777156554266.Spec : Prop :=
  ∀ n, P1444993777156554266.a n = A053841 n

end A053841

/-! ## A053841.P10622695320465835657

`(A054895(n)+n)%6`
-/

namespace A053841.P10622695320465835657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A054895 n + (n : ℤ)) 6

end

end A053841.P10622695320465835657

namespace A053841

/-- `(A054895(n)+n)%6` -/
def P10622695320465835657.Spec : Prop :=
  ∀ n, P10622695320465835657.a n = A053841 n

end A053841

/-! ## A053841.P15329932171162041326

`∑{digits}[A007092(n), #]%6`
-/

namespace A053841.P15329932171162041326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007092 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum % 6

end

end A053841.P15329932171162041326

namespace A053841

/-- `∑{digits}[A007092(n), #]%6` -/
def P15329932171162041326.Spec : Prop :=
  ∀ n, (P15329932171162041326.a n : ℤ) = A053841 n

end A053841

/-! ## A053841.P10586361127095047463

`(A020658(n+1)-1)%6`
-/

namespace A053841.P10586361127095047463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020658 (n + 1) - 1) 6

end

end A053841.P10586361127095047463

namespace A053841

/-- `(A020658(n+1)-1)%6` -/
def P10586361127095047463.Spec : Prop :=
  ∀ n, P10586361127095047463.a n = A053841 n

end A053841

/-! ## A053841.P1969682535500133543

`(A173526(n+1)-1)%6`
-/

namespace A053841.P1969682535500133543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A173526 (n + 1) - 1) 6

end

end A053841.P1969682535500133543

namespace A053841

/-- `(A173526(n+1)-1)%6` -/
def P1969682535500133543.Spec : Prop :=
  ∀ n, P1969682535500133543.a n = A053841 n

end A053841

/-! ## A053841.P4364352100411680297

`A054895(6*n)%6`
-/

namespace A053841.P4364352100411680297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A054895 (6 * n)) 6

end

end A053841.P4364352100411680297

namespace A053841

/-- `A054895(6*n)%6` -/
def P4364352100411680297.Spec : Prop :=
  ∀ n, P4364352100411680297.a n = A053841 n

end A053841

/-! ## A053841.P10277199841417367287

`A141803(∑[n+3]+n+3)`
-/

namespace A053841.P10277199841417367287
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141803 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A053841.P10277199841417367287

namespace A053841

/-- `A141803(∑[n+3]+n+3)` -/
def P10277199841417367287.Spec : Prop :=
  ∀ n, P10277199841417367287.a n = A053841 n

end A053841

/-!
# A053842: (Sum of digits of n written in base 7) modulo 7.

The programs for A053842, the canonical program `A053842.P17531814317218528554` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053842 has offset 0).

The definition of A053842 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053828, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A053842.P17531814317218528554

`A010876(A053828(n))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053842

/-- `A010876(A053828(n))` -/
def P17531814317218528554.Spec : Prop :=
  ∀ n, P17531814317218528554.a n = A053842 n

theorem P17531814317218528554.correct : P17531814317218528554.Spec := by
  intro n
  simp only [A053842]

end A053842

/-! ## A053842.P14970619571654122509

`(a(floor(n/7))+n%7)%7` with `a(0)=0`
-/

namespace A053842.P14970619571654122509
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (a ⌊(n : ℚ) / 7⌋.toNat + n % 7) % 7

end

end A053842.P14970619571654122509

namespace A053842

/-- `(a(floor(n/7))+n%7)%7` -/
def P14970619571654122509.Spec : Prop :=
  ∀ n, (P14970619571654122509.a n : ℤ) = A053842 n

end A053842

/-! ## A053842.P9106100686553165644

`A037474(n)%7`
-/

namespace A053842.P9106100686553165644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037474 n) 7

end

end A053842.P9106100686553165644

namespace A053842

/-- `A037474(n)%7` -/
def P9106100686553165644.Spec : Prop :=
  ∀ n, P9106100686553165644.a n = A053842 n

end A053842

/-! ## A053842.P16911609711421470801

`A053828(n)%7`
-/

namespace A053842.P16911609711421470801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053828 n) 7

end

end A053842.P16911609711421470801

namespace A053842

/-- `A053828(n)%7` -/
def P16911609711421470801.Spec : Prop :=
  ∀ n, P16911609711421470801.a n = A053842 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16911609711421470801.correct : P16911609711421470801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053842] [A053842.P16911609711421470801.a, A053842.P17531814317218528554.a] [A010876, A010876.P890353537978076798.a, A053828, A053828.P10399293213985617657.a]

end A053842

/-! ## A053842.P11202813270198059571

`(A054896(n)+n)%7`
-/

namespace A053842.P11202813270198059571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A054896 n + (n : ℤ)) 7

end

end A053842.P11202813270198059571

namespace A053842

/-- `(A054896(n)+n)%7` -/
def P11202813270198059571.Spec : Prop :=
  ∀ n, P11202813270198059571.a n = A053842 n

end A053842

/-! ## A053842.P8678021913467029682

`∑{digits}[A007093(n), #]%7`
-/

namespace A053842.P8678021913467029682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007093 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum % 7

end

end A053842.P8678021913467029682

namespace A053842

/-- `∑{digits}[A007093(n), #]%7` -/
def P8678021913467029682.Spec : Prop :=
  ∀ n, (P8678021913467029682.a n : ℤ) = A053842 n

end A053842

/-! ## A053842.P15583523670056329165

`comp[A337239(n+1)]%7`
-/

namespace A053842.P15583523670056329165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337239 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n % 7

end

end A053842.P15583523670056329165

namespace A053842

/-- `comp[A337239(n+1)]%7` -/
def P15583523670056329165.Spec : Prop :=
  ∀ n, (P15583523670056329165.a n : ℤ) = A053842 n

end A053842

/-! ## A053842.P2636571175299772464

`A010876(A037474(n))`
-/

namespace A053842.P2636571175299772464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010876 (A037474 n).toNat

end

end A053842.P2636571175299772464

namespace A053842

/-- `A010876(A037474(n))` -/
def P2636571175299772464.Spec : Prop :=
  ∀ n, P2636571175299772464.a n = A053842 n

end A053842

/-! ## A053842.P16999841245094983038

`A007953(A007093(n))%7`
-/

namespace A053842.P16999841245094983038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007953 (A007093 n).toNat) 7

end

end A053842.P16999841245094983038

namespace A053842

/-- `A007953(A007093(n))%7` -/
def P16999841245094983038.Spec : Prop :=
  ∀ n, P16999841245094983038.a n = A053842 n

end A053842

/-! ## A053842.P15364068209458049200

`A054896(7*n)%7`
-/

namespace A053842.P15364068209458049200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A054896 (7 * n)) 7

end

end A053842.P15364068209458049200

namespace A053842

/-- `A054896(7*n)%7` -/
def P15364068209458049200.Spec : Prop :=
  ∀ n, P15364068209458049200.a n = A053842 n

end A053842

/-!
# A053843: (Sum of digits of n written in base 8) modulo 8.

The programs for A053843, the canonical program `A053843.P17953415486736752166` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053843 has offset 0).

The definition of A053843 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053829, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A053843.P17953415486736752166

`A010877(A053829(n))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A053843

/-- `A010877(A053829(n))` -/
def P17953415486736752166.Spec : Prop :=
  ∀ n, P17953415486736752166.a n = A053843 n

theorem P17953415486736752166.correct : P17953415486736752166.Spec := by
  intro n
  simp only [A053843]

end A053843

/-! ## A053843.P6620068197425264279

`A037477(n)%8`
-/

namespace A053843.P6620068197425264279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037477 n) 8

end

end A053843.P6620068197425264279

namespace A053843

/-- `A037477(n)%8` -/
def P6620068197425264279.Spec : Prop :=
  ∀ n, P6620068197425264279.a n = A053843 n

end A053843

/-! ## A053843.P14995552698009727076

`A053829(n)%8`
-/

namespace A053843.P14995552698009727076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053829 n) 8

end

end A053843.P14995552698009727076

namespace A053843

/-- `A053829(n)%8` -/
def P14995552698009727076.Spec : Prop :=
  ∀ n, P14995552698009727076.a n = A053843 n

end A053843

/-! ## A053843.P3297281139987843071

`and(7, A054897(n)+n)`
-/

namespace A053843.P3297281139987843071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 7 (A054897 n + (n : ℤ))

end

end A053843.P3297281139987843071

namespace A053843

/-- `and(7, A054897(n)+n)` -/
def P3297281139987843071.Spec : Prop :=
  ∀ n, P3297281139987843071.a n = A053843 n

end A053843

/-! ## A053843.P2344682756677437751

`∑{digits}[A007094(n), #]%8`
-/

namespace A053843.P2344682756677437751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007094 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum % 8

end

end A053843.P2344682756677437751

namespace A053843

/-- `∑{digits}[A007094(n), #]%8` -/
def P2344682756677437751.Spec : Prop :=
  ∀ n, (P2344682756677437751.a n : ℤ) = A053843 n

end A053843

/-! ## A053843.P14692889666142580936

`comp[A338090(n+1)]%8`
-/

namespace A053843.P14692889666142580936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n % 8

end

end A053843.P14692889666142580936

namespace A053843

/-- `comp[A338090(n+1)]%8` -/
def P14692889666142580936.Spec : Prop :=
  ∀ n, (P14692889666142580936.a n : ℤ) = A053843 n

end A053843

/-! ## A053843.P5271513893872798835

`(A173528(n+1)-1)%8`
-/

namespace A053843.P5271513893872798835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A173528 (n + 1) - 1) 8

end

end A053843.P5271513893872798835

namespace A053843

/-- `(A173528(n+1)-1)%8` -/
def P5271513893872798835.Spec : Prop :=
  ∀ n, P5271513893872798835.a n = A053843 n

end A053843

/-! ## A053843.P4523634312559525213

`A010877(A037477(n))`
-/

namespace A053843.P4523634312559525213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010877 (A037477 n).toNat

end

end A053843.P4523634312559525213

namespace A053843

/-- `A010877(A037477(n))` -/
def P4523634312559525213.Spec : Prop :=
  ∀ n, P4523634312559525213.a n = A053843 n

end A053843

/-! ## A053843.P1183821805202068749

`and(A001533(n), A053829(n))`
-/

namespace A053843.P1183821805202068749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001533 n) (A053829 n)

end

end A053843.P1183821805202068749

namespace A053843

/-- `and(A001533(n), A053829(n))` -/
def P1183821805202068749.Spec : Prop :=
  ∀ n, P1183821805202068749.a n = A053843 n

end A053843

/-! ## A053843.P6302541787934476436

`and(A053829(n), A142037(n+1))`
-/

namespace A053843.P6302541787934476436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A053829 n) (A142037 (n + 1))

end

end A053843.P6302541787934476436

namespace A053843

/-- `and(A053829(n), A142037(n+1))` -/
def P6302541787934476436.Spec : Prop :=
  ∀ n, P6302541787934476436.a n = A053843 n

end A053843

/-! ## A053843.P16347973171906211837

`and(A053829(n), A142928(n+1))`
-/

namespace A053843.P16347973171906211837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A053829 n) (A142928 (n + 1))

end

end A053843.P16347973171906211837

namespace A053843

/-- `and(A053829(n), A142928(n+1))` -/
def P16347973171906211837.Spec : Prop :=
  ∀ n, P16347973171906211837.a n = A053843 n

end A053843

/-! ## A053843.P8939559182500184536

`and(A053829(n), A142942(n+1))`
-/

namespace A053843.P8939559182500184536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A053829 n) (A142942 (n + 1))

end

end A053843.P8939559182500184536

namespace A053843

/-- `and(A053829(n), A142942(n+1))` -/
def P8939559182500184536.Spec : Prop :=
  ∀ n, P8939559182500184536.a n = A053843 n

end A053843

/-! ## A053843.P17686680399818131298

`and(A015249(A053829(n)+2), A053829(n))`
-/

namespace A053843.P17686680399818131298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A015249 (A053829 n + 2).toNat) (A053829 n)

end

end A053843.P17686680399818131298

namespace A053843

/-- `and(A015249(A053829(n)+2), A053829(n))` -/
def P17686680399818131298.Spec : Prop :=
  ∀ n, P17686680399818131298.a n = A053843 n

end A053843

/-! ## A053843.P10735240719031417203

`A010887(A054897(n)+n)-1`
-/

namespace A053843.P10735240719031417203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010887 (A054897 n + (n : ℤ)).toNat - 1

end

end A053843.P10735240719031417203

namespace A053843

/-- `A010887(A054897(n)+n)-1` -/
def P10735240719031417203.Spec : Prop :=
  ∀ n, P10735240719031417203.a n = A053843 n

end A053843

/-! ## A053843.P13821415957375643299

`and(A053829(n), A131664(n+1))`
-/

namespace A053843.P13821415957375643299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A053829 n) (A131664 (n + 1))

end

end A053843.P13821415957375643299

namespace A053843

/-- `and(A053829(n), A131664(n+1))` -/
def P13821415957375643299.Spec : Prop :=
  ∀ n, P13821415957375643299.a n = A053843 n

end A053843

/-! ## A053843.P8681822265520206758

`A007953(A007094(n))%8`
-/

namespace A053843.P8681822265520206758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007953 (A007094 n).toNat) 8

end

end A053843.P8681822265520206758

namespace A053843

/-- `A007953(A007094(n))%8` -/
def P8681822265520206758.Spec : Prop :=
  ∀ n, P8681822265520206758.a n = A053843 n

end A053843

/-! ## A053843.P3813318139191643468

`and(A053829(n), A135570(A053829(3*n)))`
-/

namespace A053843.P3813318139191643468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A053829 n) (A135570 (A053829 (3 * n)).toNat)

end

end A053843.P3813318139191643468

namespace A053843

/-- `and(A053829(n), A135570(A053829(3*n)))` -/
def P3813318139191643468.Spec : Prop :=
  ∀ n, P3813318139191643468.a n = A053843 n

end A053843

/-! ## A053843.P10327900673553094270

`and(A053829(n), A137470(A053829(n)²))`
-/

namespace A053843.P10327900673553094270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A053829 n) (A137470 (A053829 n ^ 2).toNat)

end

end A053843.P10327900673553094270

namespace A053843

/-- `and(A053829(n), A137470(A053829(n)²))` -/
def P10327900673553094270.Spec : Prop :=
  ∀ n, P10327900673553094270.a n = A053843 n

end A053843

/-! ## A053843.P9446367562638404115

`and(7, A054897(8*n))`
-/

namespace A053843.P9446367562638404115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 7 (A054897 (8 * n))

end

end A053843.P9446367562638404115

namespace A053843

/-- `and(7, A054897(8*n))` -/
def P9446367562638404115.Spec : Prop :=
  ∀ n, P9446367562638404115.a n = A053843 n

end A053843

/-! ## A053843.P12700804007101002340

`and(A053829(n), A137470(n))`
-/

namespace A053843.P12700804007101002340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A053829 n) (A137470 n)

end

end A053843.P12700804007101002340

namespace A053843

/-- `and(A053829(n), A137470(n))` -/
def P12700804007101002340.Spec : Prop :=
  ∀ n, P12700804007101002340.a n = A053843 n

end A053843

/-!
# A053844: (Sum of digits of n written in base 9) modulo 9.

The programs for A053844, the canonical program `A053844.P4780576487798732142` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053844 has offset 0).

The definition of A053844 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053830, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A053844.P4780576487798732142

`A010878(A053830(n))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053844

/-- `A010878(A053830(n))` -/
def P4780576487798732142.Spec : Prop :=
  ∀ n, P4780576487798732142.a n = A053844 n

theorem P4780576487798732142.correct : P4780576487798732142.Spec := by
  intro n
  simp only [A053844]

end A053844

/-! ## A053844.P14916144878014900592

`(a(floor(n/9))+n%9)%9` with `a(0)=0`
-/

namespace A053844.P14916144878014900592
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (a ⌊(n : ℚ) / 9⌋.toNat + n % 9) % 9

end

end A053844.P14916144878014900592

namespace A053844

/-- `(a(floor(n/9))+n%9)%9` -/
def P14916144878014900592.Spec : Prop :=
  ∀ n, (P14916144878014900592.a n : ℤ) = A053844 n

end A053844

/-! ## A053844.P18078744297864526017

`(abs(n-8*∑[val(C(2, n)+n, 9)]+1)-1)%9`
-/

namespace A053844.P18078744297864526017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Nat.choose 2 n + n) 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (|(n : ℤ) - ((8 * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ) + 1| - 1) 9

end

end A053844.P18078744297864526017

namespace A053844

/-- `(abs(n-8*∑[val(C(2, n)+n, 9)]+1)-1)%9` -/
def P18078744297864526017.Spec : Prop :=
  ∀ n, P18078744297864526017.a n = A053844 n

end A053844

/-! ## A053844.P9427200044230881051

`A007095(n)%9`
-/

namespace A053844.P9427200044230881051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007095 n) 9

end

end A053844.P9427200044230881051

namespace A053844

/-- `A007095(n)%9` -/
def P9427200044230881051.Spec : Prop :=
  ∀ n, P9427200044230881051.a n = A053844 n

end A053844

/-! ## A053844.P12343588723522737760

`A053830(n)%9`
-/

namespace A053844.P12343588723522737760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053830 n) 9

end

end A053844.P12343588723522737760

namespace A053844

/-- `A053830(n)%9` -/
def P12343588723522737760.Spec : Prop :=
  ∀ n, P12343588723522737760.a n = A053844 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12343588723522737760.correct : P12343588723522737760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053844] [A053844.P12343588723522737760.a, A053844.P4780576487798732142.a] [A010878, A010878.P3107363593306088729.a, A053830, A053830.P14483832149233747120.a]

end A053844

/-! ## A053844.P7889824185498578479

`(A054898(n)+n)%9`
-/

namespace A053844.P7889824185498578479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A054898 n + (n : ℤ)) 9

end

end A053844.P7889824185498578479

namespace A053844

/-- `(A054898(n)+n)%9` -/
def P7889824185498578479.Spec : Prop :=
  ∀ n, P7889824185498578479.a n = A053844 n

end A053844

/-! ## A053844.P14250008002558179496

`comp[A011539(n+1)]%9`
-/

namespace A053844.P14250008002558179496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011539 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n % 9

end

end A053844.P14250008002558179496

namespace A053844

/-- `comp[A011539(n+1)]%9` -/
def P14250008002558179496.Spec : Prop :=
  ∀ n, (P14250008002558179496.a n : ℤ) = A053844 n

end A053844

/-! ## A053844.P17926466686018962365

`lt[A054055(n), 9]%9`
-/

namespace A053844.P17926466686018962365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054055 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n % 9

end

end A053844.P17926466686018962365

namespace A053844

/-- `lt[A054055(n), 9]%9` -/
def P17926466686018962365.Spec : Prop :=
  ∀ n, (P17926466686018962365.a n : ℤ) = A053844 n

end A053844

/-! ## A053844.P16180880472230925545

`A010878(A007095(n))`
-/

namespace A053844.P16180880472230925545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010878 (A007095 n).toNat

end

end A053844.P16180880472230925545

namespace A053844

/-- `A010878(A007095(n))` -/
def P16180880472230925545.Spec : Prop :=
  ∀ n, P16180880472230925545.a n = A053844 n

end A053844

/-! ## A053844.P6560018125564073031

`eq[A004176(n), A004184(A004176(n))]%9`
-/

namespace A053844.P6560018125564073031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004176 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004184 (A004176 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n % 9

end

end A053844.P6560018125564073031

namespace A053844

/-- `eq[A004176(n), A004184(A004176(n))]%9` -/
def P6560018125564073031.Spec : Prop :=
  ∀ n, (P6560018125564073031.a n : ℤ) = A053844 n

end A053844

/-! ## A053844.P11387072258767595234

`record[A004184(n)]%9`
-/

namespace A053844.P11387072258767595234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004184 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 9

end

end A053844.P11387072258767595234

namespace A053844

/-- `record[A004184(n)]%9` -/
def P11387072258767595234.Spec : Prop :=
  ∀ n, P11387072258767595234.a n = A053844 n

end A053844

/-! ## A053844.P12464836033520152060

`record[A235049(n)]%9`
-/

namespace A053844.P12464836033520152060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235049 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 9

end

end A053844.P12464836033520152060

namespace A053844

/-- `record[A235049(n)]%9` -/
def P12464836033520152060.Spec : Prop :=
  ∀ n, P12464836033520152060.a n = A053844 n

end A053844

/-! ## A053844.P14559492048879888831

`record[n-A136400(n)]%9`
-/

namespace A053844.P14559492048879888831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A136400 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 9

end

end A053844.P14559492048879888831

namespace A053844

/-- `record[n-A136400(n)]%9` -/
def P14559492048879888831.Spec : Prop :=
  ∀ n, P14559492048879888831.a n = A053844 n

end A053844

/-! ## A053844.P12461878575085887818

`A222254(record[A004183(n)])%9`
-/

namespace A053844.P12461878575085887818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004183 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A222254 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat) 9

end

end A053844.P12461878575085887818

namespace A053844

/-- `A222254(record[A004183(n)])%9` -/
def P12461878575085887818.Spec : Prop :=
  ∀ n, P12461878575085887818.a n = A053844 n

end A053844

/-! ## A053844.P11989613287984365959

`A222254(record[A222254(n)])%9`
-/

namespace A053844.P11989613287984365959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222254 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A222254 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat) 9

end

end A053844.P11989613287984365959

namespace A053844

/-- `A222254(record[A222254(n)])%9` -/
def P11989613287984365959.Spec : Prop :=
  ∀ n, P11989613287984365959.a n = A053844 n

end A053844

/-! ## A053844.P294414145352180177

`A004184(eq[n, A004184(n)])%9`
-/

namespace A053844.P294414145352180177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004184 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004184 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)) 9

end

end A053844.P294414145352180177

namespace A053844

/-- `A004184(eq[n, A004184(n)])%9` -/
def P294414145352180177.Spec : Prop :=
  ∀ n, P294414145352180177.a n = A053844 n

end A053844

/-! ## A053844.P15740420342818444879

`A222254(eq[n, A004183(n)])%9`
-/

namespace A053844.P15740420342818444879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004183 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A222254 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)) 9

end

end A053844.P15740420342818444879

namespace A053844

/-- `A222254(eq[n, A004183(n)])%9` -/
def P15740420342818444879.Spec : Prop :=
  ∀ n, P15740420342818444879.a n = A053844 n

end A053844

/-!
# A053845: Primes of form prime(1) + ... + prime(k) + 1.

The programs for A053845, there is no canonical definition to state claims against.
-/

/-! ## A053845.P10703821846103765815

`A007504(A089228(n+1))+1`
-/

namespace A053845.P10703821846103765815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A089228 (n + 1)).toNat + 1

end

end A053845.P10703821846103765815

/-! ## A053845.P2603479112713386677

`A014284(A089228(1+n)+1)`
-/

namespace A053845.P2603479112713386677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014284 (A089228 (1 + n) + 1).toNat

end

end A053845.P2603479112713386677

/-! ## A053845.P2543666536646516321

`A262392(A089228((n+n)/2+1))-2`
-/

namespace A053845.P2543666536646516321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262392 (A089228 (SequenceMachineLib.roundAway ((n + n : ℚ) / 2 + 1)).toNat).toNat - 2

end

end A053845.P2543666536646516321

/-! ## A053845.P12930022650692581292

`A202301(A089228(n+1))`
-/

namespace A053845.P12930022650692581292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202301 (A089228 (n + 1)).toNat

end

end A053845.P12930022650692581292

/-! ## A053845.P1084753249417240064

`∩[A014284(n+1), A202301(n+1)]`
-/

namespace A053845.P1084753249417240064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014284 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202301 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053845.P1084753249417240064

/-! ## A053845.P14106501310401443669

`p?[∑[p?[comp[n²]]]+1]`
-/

namespace A053845.P14106501310401443669
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A053845.P14106501310401443669

/-! ## A053845.P14144991578691316294

`p?[∑[p?[a(n-1)+2]]]` with `a(0)=3, a(1)=1`
-/

namespace A053845.P14144991578691316294
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [3, 1] fun n f3 =>
  f3 (n - 1) + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A053845.P14144991578691316294

/-! ## A053845.P12676009489254658060

`p?[A014284(n+1)]`
-/

namespace A053845.P12676009489254658060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014284 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053845.P12676009489254658060

/-! ## A053845.P15592072840361064655

`p?[∑[A008578(n+1)]]`
-/

namespace A053845.P15592072840361064655
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053845.P15592072840361064655

/-! ## A053845.P10732819499324481307

`p?[∑[A083190(n+1)]]`
-/

namespace A053845.P10732819499324481307
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083190 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053845.P10732819499324481307

/-!
# A053846: Number of n X n matrices over GF(3) of order dividing 2 (i.e., number of solutions of X^2=I in GL(n,3)).

The programs for A053846, there is no canonical definition to state claims against.
-/

/-! ## A053846.P2650241642551012910

`∑{#}[n, A378666(C(n+1, 2)+#)]`
-/

namespace A053846.P2650241642551012910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A378666 (Nat.choose (n + 1) 2 + k)

end

end A053846.P2650241642551012910

/-! ## A053846.P8303131110820266966

`A297892(∑[n]+n)`
-/

namespace A053846.P8303131110820266966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297892 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A053846.P8303131110820266966

/-! ## A053846.P1724460052214432148

`record[char[∑[n-1]]*A297892(n)]`
-/

namespace A053846.P1724460052214432148
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A297892 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053846.P1724460052214432148

/-!
# A053850: Odd numbers divisible by a square > 1.

The programs for A053850, the canonical program `A053850.P12600137398159799687` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053850 has offset 1).

The definition of A053850 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053850.P7841950775779951376

`A258211(1+n)/2`
-/

namespace A053850.P7841950775779951376
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258211 (1 + n) : ℚ) / 2

end

end A053850.P7841950775779951376

namespace A053850

/-- `A258211(1+n)/2` -/
def P7841950775779951376.Spec : Prop :=
  ∀ n, P7841950775779951376.a n = (A053850 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7841950775779951376.correct : P7841950775779951376.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053850] [A053850.P7841950775779951376.a, A053850.P12600137398159799687.f1, A053850.P12600137398159799687.f2, A053850.P12600137398159799687.a] [A013929, A013929.P16481699796765016237.f1, A013929.P16481699796765016237.f2, A013929.P16481699796765016237.a, A258211, A258211.P3873874455253473199.a, A005361, A005361.P7238185687981551187.a, A000005, A000005.P16091521709108585461.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a]

end A053850

/-! ## A053850.P7855387566515904705

`∪[A275196(n+1), A360769(n+1)]`
-/

namespace A053850.P7855387566515904705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275196 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360769 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A053850.P7855387566515904705

namespace A053850

/-- `∪[A275196(n+1), A360769(n+1)]` -/
def P7855387566515904705.Spec : Prop :=
  ∀ n, (P7855387566515904705.a n : ℤ) = A053850 (n + 1)

end A053850

/-! ## A053850.P12600137398159799687

`A013929(eq[1, A013929(n+1)%2]+1)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A053850

/-- `A013929(eq[1, A013929(n+1)%2]+1)` -/
def P12600137398159799687.Spec : Prop :=
  ∀ n, P12600137398159799687.a n = A053850 (n + 1)

theorem P12600137398159799687.correct : P12600137398159799687.Spec := by
  intro n
  simp only [A053850, Nat.add_sub_cancel]

end A053850

/-! ## A053850.P3980114604985730434

`filter[2*n+1, A359467(#)]`
-/

namespace A053850.P3980114604985730434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359467 (f1 j) = 1) n)

end

end A053850.P3980114604985730434

namespace A053850

/-- `filter[2*n+1, A359467(#)]` -/
def P3980114604985730434.Spec : Prop :=
  ∀ n, (P3980114604985730434.a n : ℤ) = A053850 (n + 1)

end A053850

/-! ## A053850.P13502747643832249639

`∩[2*n+1, A013929(n+1)]`
-/

namespace A053850.P13502747643832249639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053850.P13502747643832249639

namespace A053850

/-- `∩[2*n+1, A013929(n+1)]` -/
def P13502747643832249639.Spec : Prop :=
  ∀ n, (P13502747643832249639.a n : ℤ) = A053850 (n + 1)

end A053850

/-! ## A053850.P2454372562669625698

`2*eq[0, A008683(2*n+1)]+1`
-/

namespace A053850.P2454372562669625698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A053850.P2454372562669625698

namespace A053850

/-- `2*eq[0, A008683(2*n+1)]+1` -/
def P2454372562669625698.Spec : Prop :=
  ∀ n, (P2454372562669625698.a n : ℤ) = A053850 (n + 1)

end A053850

/-! ## A053850.P10623621392411802433

`2*lt[A007913(2*n+1), n]+1`
-/

namespace A053850.P10623621392411802433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (2 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A053850.P10623621392411802433

namespace A053850

/-- `2*lt[A007913(2*n+1), n]+1` -/
def P10623621392411802433.Spec : Prop :=
  ∀ n, (P10623621392411802433.a n : ℤ) = A053850 (n + 1)

end A053850

/-! ## A053850.P9243335079076998904

`2*lt[A007947(2*n+1), n]+1`
-/

namespace A053850.P9243335079076998904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (2 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A053850.P9243335079076998904

namespace A053850

/-- `2*lt[A007947(2*n+1), n]+1` -/
def P9243335079076998904.Spec : Prop :=
  ∀ n, (P9243335079076998904.a n : ℤ) = A053850 (n + 1)

end A053850

/-! ## A053850.P2708882907799191804

`∩[2*n+1, A400161(n+1)]`
-/

namespace A053850.P2708882907799191804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400161 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053850.P2708882907799191804

namespace A053850

/-- `∩[2*n+1, A400161(n+1)]` -/
def P2708882907799191804.Spec : Prop :=
  ∀ n, (P2708882907799191804.a n : ℤ) = A053850 (n + 1)

end A053850

/-! ## A053850.P2170943239865346448

`record[lcm(2, A319927(n+1))/2]`
-/

namespace A053850.P2170943239865346448
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A319927 (n + 1)) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053850.P2170943239865346448

namespace A053850

/-- `record[lcm(2, A319927(n+1))/2]` -/
def P2170943239865346448.Spec : Prop :=
  ∀ n, P2170943239865346448.a n = (A053850 (n + 1) : ℚ)

end A053850

/-! ## A053850.P2701813511920439206

`record[A105570(2*n+9)]`
-/

namespace A053850.P2701813511920439206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 (2 * n + 9)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053850.P2701813511920439206

namespace A053850

/-- `record[A105570(2*n+9)]` -/
def P2701813511920439206.Spec : Prop :=
  ∀ n, P2701813511920439206.a n = A053850 (n + 1)

end A053850

/-! ## A053850.P16960730195507604669

`filter[2*n+1, A323885(#)]`
-/

namespace A053850.P16960730195507604669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323885 (f1 j) = 1) n)

end

end A053850.P16960730195507604669

namespace A053850

/-- `filter[2*n+1, A323885(#)]` -/
def P16960730195507604669.Spec : Prop :=
  ∀ n, (P16960730195507604669.a n : ℤ) = A053850 (n + 1)

end A053850

/-! ## A053850.P13053036575648596174

`filter[2*n+1, A353569(#)]`
-/

namespace A053850.P13053036575648596174
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353569 (f1 j) = 1) n)

end

end A053850.P13053036575648596174

namespace A053850

/-- `filter[2*n+1, A353569(#)]` -/
def P13053036575648596174.Spec : Prop :=
  ∀ n, (P13053036575648596174.a n : ℤ) = A053850 (n + 1)

end A053850

/-! ## A053850.P16752617667141140217

`filter[2*n+1, A353626(#)]`
-/

namespace A053850.P16752617667141140217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353626 (f1 j) = 1) n)

end

end A053850.P16752617667141140217

namespace A053850

/-- `filter[2*n+1, A353626(#)]` -/
def P16752617667141140217.Spec : Prop :=
  ∀ n, (P16752617667141140217.a n : ℤ) = A053850 (n + 1)

end A053850

/-! ## A053850.P3703559455421016731

`∩[2*n+1, A307579(n+1)]`
-/

namespace A053850.P3703559455421016731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307579 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053850.P3703559455421016731

namespace A053850

/-- `∩[2*n+1, A307579(n+1)]` -/
def P3703559455421016731.Spec : Prop :=
  ∀ n, (P3703559455421016731.a n : ℤ) = A053850 (n + 1)

end A053850

/-! ## A053850.P13930056743177331443

`filter[A274720(n+1), A087049(#)]`
-/

namespace A053850.P13930056743177331443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274720 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A053850.P13930056743177331443

namespace A053850

/-- `filter[A274720(n+1), A087049(#)]` -/
def P13930056743177331443.Spec : Prop :=
  ∀ n, P13930056743177331443.a n = A053850 (n + 1)

end A053850

/-! ## A053850.P6863762374496978352

`∩[2*n+1, A038838(n+1)]`
-/

namespace A053850.P6863762374496978352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053850.P6863762374496978352

namespace A053850

/-- `∩[2*n+1, A038838(n+1)]` -/
def P6863762374496978352.Spec : Prop :=
  ∀ n, (P6863762374496978352.a n : ℤ) = A053850 (n + 1)

end A053850

/-! ## A053850.P2562184621491934707

`filter[A139392(n+1), A087049(#)]`
-/

namespace A053850.P2562184621491934707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139392 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A053850.P2562184621491934707

namespace A053850

/-- `filter[A139392(n+1), A087049(#)]` -/
def P2562184621491934707.Spec : Prop :=
  ∀ n, P2562184621491934707.a n = A053850 (n + 1)

end A053850

/-! ## A053850.P696212888367785164

`∩[A013929(n+1), A139392(n+1)]`
-/

namespace A053850.P696212888367785164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053850.P696212888367785164

namespace A053850

/-- `∩[A013929(n+1), A139392(n+1)]` -/
def P696212888367785164.Spec : Prop :=
  ∀ n, (P696212888367785164.a n : ℤ) = A053850 (n + 1)

end A053850

/-! ## A053850.P14262935025087257952

`∩[A038838(n+1), A139392(n+1)]`
-/

namespace A053850.P14262935025087257952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139392 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053850.P14262935025087257952

namespace A053850

/-- `∩[A038838(n+1), A139392(n+1)]` -/
def P14262935025087257952.Spec : Prop :=
  ∀ n, (P14262935025087257952.a n : ℤ) = A053850 (n + 1)

end A053850

/-!
# A053854: Number of n X n matrices over GF(3) of order dividing 9, i.e., the number of solutions to X^9=I in GL(n,3).

The programs for A053854, there is no canonical definition to state claims against.
-/

/-! ## A053854.P352531098855866186

`A132027(3^n)²`
-/

namespace A053854.P352531098855866186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132027 (3 ^ n) ^ 2

end

end A053854.P352531098855866186

/-! ## A053854.P5429013388848106676

`∏[A000290(3^n)]`
-/

namespace A053854.P5429013388848106676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (3 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A053854.P5429013388848106676

/-! ## A053854.P2055957175811539698

`3^∑[A001222(4^n)]`
-/

namespace A053854.P2055957175811539698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (4 ^ n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)

end

end A053854.P2055957175811539698

/-! ## A053854.P7198877286335214056

`∑{#}[A034974(3*(n+1)), C(n, #)*2^#]^(n+1)`
-/

namespace A053854.P7198877286335214056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034974 (3 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose n k * 2 ^ k) ^ (n + 1)

end

end A053854.P7198877286335214056

/-! ## A053854.P15819297044615134064

`A290641(A038754(2*n))^(n+1)`
-/

namespace A053854.P15819297044615134064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290641 (A038754 (2 * n)).toNat ^ (n + 1)

end

end A053854.P15819297044615134064

/-!
# A053858: Squarefree even composite numbers with an odd number of prime factors.

The programs for A053858, the canonical program `A053858.P8132888315302687619` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053858 has offset 1).

The definition of A053858 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053858.P8132888315302687619

`filter[2+4*(n+1), A359158(#)]`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A053858

/-- `filter[2+4*(n+1), A359158(#)]` -/
def P8132888315302687619.Spec : Prop :=
  ∀ n, (P8132888315302687619.a n : ℤ) = A053858 (n + 1)

theorem P8132888315302687619.correct : P8132888315302687619.Spec := by
  intro n
  simp only [A053858, Nat.add_sub_cancel]

end A053858

/-! ## A053858.P15705826426086475321

`2*(lt[A008683(2*(n+2)), 0]+2)`
-/

namespace A053858.P15705826426086475321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (2 * (n + 2))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2)

end

end A053858.P15705826426086475321

namespace A053858

/-- `2*(lt[A008683(2*(n+2)), 0]+2)` -/
def P15705826426086475321.Spec : Prop :=
  ∀ n, (P15705826426086475321.a n : ℤ) = A053858 (n + 1)

end A053858

/-! ## A053858.P8844095540882960706

`2*filter[2+a(n-1), A008683(#)]` with `a(0)=3`
-/

namespace A053858.P8844095540882960706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  2 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => A008683 (f1 j) = 1) n)

end

end A053858.P8844095540882960706

namespace A053858

/-- `2*filter[2+a(n-1), A008683(#)]` -/
def P8844095540882960706.Spec : Prop :=
  ∀ n, (P8844095540882960706.a n : ℤ) = A053858 (n + 1)

end A053858

/-! ## A053858.P18112910698991403552

`4*eq[1, A008683(abs(2-n)+n+1)]-2`
-/

namespace A053858.P18112910698991403552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (|2 - (n : ℤ)| + (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 2

end

end A053858.P18112910698991403552

namespace A053858

/-- `4*eq[1, A008683(abs(2-n)+n+1)]-2` -/
def P18112910698991403552.Spec : Prop :=
  ∀ n, P18112910698991403552.a n = A053858 (n + 1)

end A053858

/-! ## A053858.P18237338627831106621

`4*eq[A000041(a(n-2)), A008683(n+1)]/2+2` with `a(0)=0, a(1)=2`
-/

namespace A053858.P18237338627831106621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  A000041 (f1 (n - 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 * ((SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2) + 2

end

end A053858.P18237338627831106621

namespace A053858

/-- `4*eq[A000041(a(n-2)), A008683(n+1)]/2+2` -/
def P18237338627831106621.Spec : Prop :=
  ∀ n, P18237338627831106621.a n = (A053858 (n + 1) : ℚ)

end A053858

/-! ## A053858.P3763110039461038393

`2*A056913(2+n)`
-/

namespace A053858.P3763110039461038393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A056913 (2 + n)

end

end A053858.P3763110039461038393

namespace A053858

/-- `2*A056913(2+n)` -/
def P3763110039461038393.Spec : Prop :=
  ∀ n, P3763110039461038393.a n = A053858 (n + 1)

end A053858

/-! ## A053858.P13027970557154661303

`A056913(n+2)+A056913((n+1)%A056913(n+2)+1)`
-/

namespace A053858.P13027970557154661303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056913 (n + 2) + A056913 (Int.tmod (n + 1 : ℤ) (A056913 (n + 2)) + 1).toNat

end

end A053858.P13027970557154661303

namespace A053858

/-- `A056913(n+2)+A056913((n+1)%A056913(n+2)+1)` -/
def P13027970557154661303.Spec : Prop :=
  ∀ n, P13027970557154661303.a n = A053858 (n + 1)

end A053858

/-! ## A053858.P2651721337172398716

`filter[A392009(n+1), A066829(#)]`
-/

namespace A053858.P2651721337172398716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392009 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066829 (f1 j).toNat = 1) n)

end

end A053858.P2651721337172398716

namespace A053858

/-- `filter[A392009(n+1), A066829(#)]` -/
def P2651721337172398716.Spec : Prop :=
  ∀ n, P2651721337172398716.a n = A053858 (n + 1)

end A053858

/-! ## A053858.P2140199892663099314

`filter[A392009(n+1), A356163(#)]`
-/

namespace A053858.P2140199892663099314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392009 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A356163 (f1 j).toNat = 1) n)

end

end A053858.P2140199892663099314

namespace A053858

/-- `filter[A392009(n+1), A356163(#)]` -/
def P2140199892663099314.Spec : Prop :=
  ∀ n, P2140199892663099314.a n = A053858 (n + 1)

end A053858

/-! ## A053858.P6887875748398872589

`filter[A392009(n+1), A359372(#)]`
-/

namespace A053858.P6887875748398872589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392009 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359372 (f1 j).toNat = 1) n)

end

end A053858.P6887875748398872589

namespace A053858

/-- `filter[A392009(n+1), A359372(#)]` -/
def P6887875748398872589.Spec : Prop :=
  ∀ n, P6887875748398872589.a n = A053858 (n + 1)

end A053858

/-! ## A053858.P6885259461716105255

`filter[A392009(n+1), A359770(#)]`
-/

namespace A053858.P6885259461716105255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392009 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359770 (f1 j).toNat = 1) n)

end

end A053858.P6885259461716105255

namespace A053858

/-- `filter[A392009(n+1), A359770(#)]` -/
def P6885259461716105255.Spec : Prop :=
  ∀ n, P6885259461716105255.a n = A053858 (n + 1)

end A053858

/-! ## A053858.P3611880182272593121

`filter[A392009(n+1), A359774(#)]`
-/

namespace A053858.P3611880182272593121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392009 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359774 (f1 j).toNat = 1) n)

end

end A053858.P3611880182272593121

namespace A053858

/-- `filter[A392009(n+1), A359774(#)]` -/
def P3611880182272593121.Spec : Prop :=
  ∀ n, P3611880182272593121.a n = A053858 (n + 1)

end A053858

/-! ## A053858.P11080716742385087804

`filter[A392009(n+1), A359816(#)]`
-/

namespace A053858.P11080716742385087804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392009 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359816 (f1 j).toNat = 1) n)

end

end A053858.P11080716742385087804

namespace A053858

/-- `filter[A392009(n+1), A359816(#)]` -/
def P11080716742385087804.Spec : Prop :=
  ∀ n, P11080716742385087804.a n = A053858 (n + 1)

end A053858

/-! ## A053858.P5939632498017068180

`filter[A392009(n+1), A374130(#)]`
-/

namespace A053858.P5939632498017068180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392009 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374130 (f1 j).toNat = 1) n)

end

end A053858.P5939632498017068180

namespace A053858

/-- `filter[A392009(n+1), A374130(#)]` -/
def P5939632498017068180.Spec : Prop :=
  ∀ n, P5939632498017068180.a n = A053858 (n + 1)

end A053858

/-! ## A053858.P5494892017208058917

`2*A030229(A220968(n+2))`
-/

namespace A053858.P5494892017208058917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A030229 (A220968 (n + 2)).toNat

end

end A053858.P5494892017208058917

namespace A053858

/-- `2*A030229(A220968(n+2))` -/
def P5494892017208058917.Spec : Prop :=
  ∀ n, P5494892017208058917.a n = A053858 (n + 1)

end A053858

/-! ## A053858.P11848345441216522786

`filter[2*(n+2), A252233(#)]`
-/

namespace A053858.P11848345441216522786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A252233 (f1 j) = 1) n)

end

end A053858.P11848345441216522786

namespace A053858

/-- `filter[2*(n+2), A252233(#)]` -/
def P11848345441216522786.Spec : Prop :=
  ∀ n, (P11848345441216522786.a n : ℤ) = A053858 (n + 1)

end A053858

/-! ## A053858.P7650295958075853905

`filter[A392009(n+1), A353556(#)]`
-/

namespace A053858.P7650295958075853905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392009 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353556 (f1 j).toNat = 1) n)

end

end A053858.P7650295958075853905

namespace A053858

/-- `filter[A392009(n+1), A353556(#)]` -/
def P7650295958075853905.Spec : Prop :=
  ∀ n, P7650295958075853905.a n = A053858 (n + 1)

end A053858

/-! ## A053858.P11488255583591104406

`filter[A392009(n+1), A353674(#)]`
-/

namespace A053858.P11488255583591104406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392009 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353674 (f1 j).toNat = 1) n)

end

end A053858.P11488255583591104406

namespace A053858

/-- `filter[A392009(n+1), A353674(#)]` -/
def P11488255583591104406.Spec : Prop :=
  ∀ n, P11488255583591104406.a n = A053858 (n + 1)

end A053858

/-! ## A053858.P17451825728645953138

`filter[A080305(n+3), A353556(#)]`
-/

namespace A053858.P17451825728645953138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080305 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353556 (f1 j).toNat = 1) n)

end

end A053858.P17451825728645953138

namespace A053858

/-- `filter[A080305(n+3), A353556(#)]` -/
def P17451825728645953138.Spec : Prop :=
  ∀ n, P17451825728645953138.a n = A053858 (n + 1)

end A053858

/-! ## A053858.P15787673749089485929

`filter[A080305(n+3), A353674(#)]`
-/

namespace A053858.P15787673749089485929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080305 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353674 (f1 j).toNat = 1) n)

end

end A053858.P15787673749089485929

namespace A053858

/-- `filter[A080305(n+3), A353674(#)]` -/
def P15787673749089485929.Spec : Prop :=
  ∀ n, P15787673749089485929.a n = A053858 (n + 1)

end A053858

/-!
# A053863: Number of n X n matrices over GF(4) of order dividing 8 (i.e., number of solutions of X^8=I in GL(n,4)).

The programs for A053863, there is no canonical definition to state claims against.
-/

/-! ## A053863.P18313612414751568214

`(4^n)^A000005(5^n)`
-/

namespace A053863.P18313612414751568214
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℚ) ^ (A000005 (5 ^ n) : ℤ)

end

end A053863.P18313612414751568214

/-! ## A053863.P5551760993991339137

`record[2^A001222((n+3)²)]^n`
-/

namespace A053863.P5551760993991339137
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 ((n + 3) ^ 2) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ n

end

end A053863.P5551760993991339137

/-! ## A053863.P3554251510954217632

`∏[A370565(ceil(2^(2*n-1)))²]`
-/

namespace A053863.P3554251510954217632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370565 ⌈(2 : ℚ) ^ ((2 * n : ℤ) - 1 : ℤ)⌉.toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A053863.P3554251510954217632

/-! ## A053863.P18218339066566398963

`2^A046092(A264974(n))`
-/

namespace A053863.P18218339066566398963
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A046092 (A264974 n).toNat : ℤ)

end

end A053863.P18218339066566398963

/-!
# A053864: A second-order generalization of the Mobius function of n.

The programs for A053864, the canonical program `A053864.P11161676286158153460` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053864 has offset 1).

The definition of A053864 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053864.P11161676286158153460

`∏{d}[1+n, A189021(#)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A053864

/-- `∏{d}[1+n, A189021(#)]` -/
def P11161676286158153460.Spec : Prop :=
  ∀ n, P11161676286158153460.a n = A053864 (n + 1)

theorem P11161676286158153460.correct : P11161676286158153460.Spec := by
  intro n
  simp only [A053864, Nat.add_sub_cancel]

end A053864

/-! ## A053864.P10155247346654758980

`A008683((n+1)/∏{p}[n+1, #])^∏{e}[n+1, #+1]`
-/

namespace A053864.P10155247346654758980
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat ^ (∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1))

end

end A053864.P10155247346654758980

namespace A053864

/-- `A008683((n+1)/∏{p}[n+1, #])^∏{e}[n+1, #+1]` -/
def P10155247346654758980.Spec : Prop :=
  ∀ n, P10155247346654758980.a n = A053864 (n + 1)

end A053864

/-! ## A053864.P6215692256271081155

`A189021(n+1)^A000005(n+1)`
-/

namespace A053864.P6215692256271081155
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A189021 (n + 1) : ℚ) ^ (A000005 (n + 1) : ℤ)

end

end A053864.P6215692256271081155

namespace A053864

/-- `A189021(n+1)^A000005(n+1)` -/
def P6215692256271081155.Spec : Prop :=
  ∀ n, P6215692256271081155.a n = (A053864 (n + 1) : ℚ)

end A053864

/-! ## A053864.P966866474094018615

`A189021(n+1)^A048105(n+1)`
-/

namespace A053864.P966866474094018615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A189021 (n + 1) : ℚ) ^ (A048105 (n + 1) : ℤ)

end

end A053864.P966866474094018615

namespace A053864

/-- `A189021(n+1)^A048105(n+1)` -/
def P966866474094018615.Spec : Prop :=
  ∀ n, P966866474094018615.a n = (A053864 (n + 1) : ℚ)

end A053864

/-! ## A053864.P4479906291764022560

`and(A158387(n+1), A189021(n+1))`
-/

namespace A053864.P4479906291764022560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A158387 (n + 1)) (A189021 (n + 1))

end

end A053864.P4479906291764022560

namespace A053864

/-- `and(A158387(n+1), A189021(n+1))` -/
def P4479906291764022560.Spec : Prop :=
  ∀ n, P4479906291764022560.a n = A053864 (n + 1)

end A053864

/-! ## A053864.P17179144899413273993

`A008683(A003557(n+1))^A000005(n+1)`
-/

namespace A053864.P17179144899413273993
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008683 (A003557 (n + 1)).toNat : ℚ) ^ (A000005 (n + 1) : ℤ)

end

end A053864.P17179144899413273993

namespace A053864

/-- `A008683(A003557(n+1))^A000005(n+1)` -/
def P17179144899413273993.Spec : Prop :=
  ∀ n, P17179144899413273993.a n = (A053864 (n + 1) : ℚ)

end A053864

/-! ## A053864.P1791428943814061185

`A008683(A003557(n+1))^A048105(n+1)`
-/

namespace A053864.P1791428943814061185
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008683 (A003557 (n + 1)).toNat : ℚ) ^ (A048105 (n + 1) : ℤ)

end

end A053864.P1791428943814061185

namespace A053864

/-- `A008683(A003557(n+1))^A048105(n+1)` -/
def P1791428943814061185.Spec : Prop :=
  ∀ n, P1791428943814061185.a n = (A053864 (n + 1) : ℚ)

end A053864

/-! ## A053864.P3965674007654580679

`A008683(A003557(n+1))^A295878(n+1)`
-/

namespace A053864.P3965674007654580679
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008683 (A003557 (n + 1)).toNat : ℚ) ^ (A295878 (n + 1) : ℤ)

end

end A053864.P3965674007654580679

namespace A053864

/-- `A008683(A003557(n+1))^A295878(n+1)` -/
def P3965674007654580679.Spec : Prop :=
  ∀ n, P3965674007654580679.a n = (A053864 (n + 1) : ℚ)

end A053864

/-! ## A053864.P12831200375649413835

`A008683(A019554(n+1))^∏{e}[n+1, A000040(#)]`
-/

namespace A053864.P12831200375649413835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008683 (A019554 (n + 1)).toNat : ℚ) ^ (∏ p ∈ Nat.primeFactors (f1 n), A000040 (Nat.factorization (f1 n) p) : ℤ)

end

end A053864.P12831200375649413835

namespace A053864

/-- `A008683(A019554(n+1))^∏{e}[n+1, A000040(#)]` -/
def P12831200375649413835.Spec : Prop :=
  ∀ n, P12831200375649413835.a n = (A053864 (n + 1) : ℚ)

end A053864

/-! ## A053864.P14775802016976571208

`A008683(A019554(n+1))^∏{e}[n+1, A095285(#)]`
-/

namespace A053864.P14775802016976571208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008683 (A019554 (n + 1)).toNat : ℚ) ^ (∏ p ∈ Nat.primeFactors (f1 n), A095285 (Nat.factorization (f1 n) p) : ℤ)

end

end A053864.P14775802016976571208

namespace A053864

/-- `A008683(A019554(n+1))^∏{e}[n+1, A095285(#)]` -/
def P14775802016976571208.Spec : Prop :=
  ∀ n, P14775802016976571208.a n = (A053864 (n + 1) : ℚ)

end A053864

/-! ## A053864.P853802165968335068

`A008683(A019554(n+1))^∏{e}[n+1, A127052(#)]`
-/

namespace A053864.P853802165968335068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008683 (A019554 (n + 1)).toNat : ℚ) ^ (∏ p ∈ Nat.primeFactors (f1 n), A127052 (Nat.factorization (f1 n) p) : ℤ)

end

end A053864.P853802165968335068

namespace A053864

/-- `A008683(A019554(n+1))^∏{e}[n+1, A127052(#)]` -/
def P853802165968335068.Spec : Prop :=
  ∀ n, P853802165968335068.a n = (A053864 (n + 1) : ℚ)

end A053864

/-! ## A053864.P5861759795420822103

`A212793(n+1)+A271102(n+1)-A271102(n+1)²`
-/

namespace A053864.P5861759795420822103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212793 (n + 1) + (A271102 (n + 1) - A271102 (n + 1) ^ 2)

end

end A053864.P5861759795420822103

namespace A053864

/-- `A212793(n+1)+A271102(n+1)-A271102(n+1)²` -/
def P5861759795420822103.Spec : Prop :=
  ∀ n, P5861759795420822103.a n = A053864 (n + 1)

end A053864

/-! ## A053864.P17619056598702058142

`and(A189021(n+1), A189021(A002033(n)+2))`
-/

namespace A053864.P17619056598702058142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A189021 (n + 1)) (A189021 (A002033 n + 2).toNat)

end

end A053864.P17619056598702058142

namespace A053864

/-- `and(A189021(n+1), A189021(A002033(n)+2))` -/
def P17619056598702058142.Spec : Prop :=
  ∀ n, P17619056598702058142.a n = A053864 (n + 1)

end A053864

/-! ## A053864.P15078251507180739677

`A189021(n+1)^∑{#}[n, floor((n+1)/(#+1))-floor(n/(#+1))]`
-/

namespace A053864.P15078251507180739677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A189021 (n + 1) : ℚ) ^ (∑ k ∈ Finset.range (f1 n + 1), (⌊(n + 1 : ℚ) / (k + 1 : ℚ)⌋ - ⌊(n : ℚ) / (k + 1 : ℚ)⌋) : ℤ)

end

end A053864.P15078251507180739677

namespace A053864

/-- `A189021(n+1)^∑{#}[n, floor((n+1)/(#+1))-floor(n/(#+1))]` -/
def P15078251507180739677.Spec : Prop :=
  ∀ n, P15078251507180739677.a n = (A053864 (n + 1) : ℚ)

end A053864

/-! ## A053864.P2482666798523435686

`A053865(A355264(n+1))`
-/

namespace A053864.P2482666798523435686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053865 (A355264 (n + 1)).toNat

end

end A053864.P2482666798523435686

namespace A053864

/-- `A053865(A355264(n+1))` -/
def P2482666798523435686.Spec : Prop :=
  ∀ n, P2482666798523435686.a n = A053864 (n + 1)

end A053864

/-! ## A053864.P9812661786311806659

`A053865(A102631(n+1))`
-/

namespace A053864.P9812661786311806659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053865 (A102631 (n + 1)).toNat

end

end A053864.P9812661786311806659

namespace A053864

/-- `A053865(A102631(n+1))` -/
def P9812661786311806659.Spec : Prop :=
  ∀ n, P9812661786311806659.a n = A053864 (n + 1)

end A053864

/-! ## A053864.P6772048657122167476

`A053981(A278254(n+1))`
-/

namespace A053864.P6772048657122167476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053981 (A278254 (n + 1)).toNat

end

end A053864.P6772048657122167476

namespace A053864

/-- `A053981(A278254(n+1))` -/
def P6772048657122167476.Spec : Prop :=
  ∀ n, P6772048657122167476.a n = A053864 (n + 1)

end A053864

/-! ## A053864.P6461335170768813776

`A053981((n+1)²)`
-/

namespace A053864.P6461335170768813776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053981 ((n + 1) ^ 2)

end

end A053864.P6461335170768813776

namespace A053864

/-- `A053981((n+1)²)` -/
def P6461335170768813776.Spec : Prop :=
  ∀ n, P6461335170768813776.a n = A053864 (n + 1)

end A053864

/-! ## A053864.P7692018539530678056

`A053865(A064549(n+1))`
-/

namespace A053864.P7692018539530678056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053865 (A064549 (n + 1)).toNat

end

end A053864.P7692018539530678056

namespace A053864

/-- `A053865(A064549(n+1))` -/
def P7692018539530678056.Spec : Prop :=
  ∀ n, P7692018539530678056.a n = A053864 (n + 1)

end A053864

/-!
# A053865: A third-order generalization of the Mobius function of n.

The programs for A053865, the canonical program `A053865.P16031829855945893776` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053865 has offset 1).

The definition of A053865 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053865.P15420668669397348646

`A189022(n+1)^A000040(ceil((n+1)*∏{p}[n+1, #/(n+3)]))`
-/

namespace A053865.P15420668669397348646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A189022 (n + 1) : ℚ) ^ (A000040 ⌈(n + 1 : ℚ) * (∏ p ∈ Nat.primeFactors (f1 n), (p : ℚ) / (n + 3 : ℚ))⌉.toNat : ℤ)

end

end A053865.P15420668669397348646

namespace A053865

/-- `A189022(n+1)^A000040(ceil((n+1)*∏{p}[n+1, #/(n+3)]))` -/
def P15420668669397348646.Spec : Prop :=
  ∀ n, P15420668669397348646.a n = (A053865 (n + 1) : ℚ)

end A053865

/-! ## A053865.P1036263060600032937

`A189022(n+1)^A161504(ceil((n+1)*∏{p}[n+1, #/(n+3)]))`
-/

namespace A053865.P1036263060600032937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A189022 (n + 1) : ℚ) ^ (A161504 ⌈(n + 1 : ℚ) * (∏ p ∈ Nat.primeFactors (f1 n), (p : ℚ) / (n + 3 : ℚ))⌉.toNat : ℤ)

end

end A053865.P1036263060600032937

namespace A053865

/-- `A189022(n+1)^A161504(ceil((n+1)*∏{p}[n+1, #/(n+3)]))` -/
def P1036263060600032937.Spec : Prop :=
  ∀ n, P1036263060600032937.a n = (A053865 (n + 1) : ℚ)

end A053865

/-! ## A053865.P16031829855945893776

`A053864(A003557(n+1)*A055231(n+1))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A053865

/-- `A053864(A003557(n+1)*A055231(n+1))` -/
def P16031829855945893776.Spec : Prop :=
  ∀ n, P16031829855945893776.a n = A053865 (n + 1)

theorem P16031829855945893776.correct : P16031829855945893776.Spec := by
  intro n
  simp only [A053865, Nat.add_sub_cancel]

end A053865

/-! ## A053865.P10550397119888962532

`A307445(A052410(n+1))*A307445(n+1)`
-/

namespace A053865.P10550397119888962532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307445 (A052410 (n + 1)).toNat * A307445 (n + 1)

end

end A053865.P10550397119888962532

namespace A053865

/-- `A307445(A052410(n+1))*A307445(n+1)` -/
def P10550397119888962532.Spec : Prop :=
  ∀ n, P10550397119888962532.a n = A053865 (n + 1)

end A053865

/-! ## A053865.P14479172778169894406

`A008683(A000188(n+1))^A034836(n+1)`
-/

namespace A053865.P14479172778169894406
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008683 (A000188 (n + 1)).toNat : ℚ) ^ (A034836 (n + 1) : ℤ)

end

end A053865.P14479172778169894406

namespace A053865

/-- `A008683(A000188(n+1))^A034836(n+1)` -/
def P14479172778169894406.Spec : Prop :=
  ∀ n, P14479172778169894406.a n = (A053865 (n + 1) : ℚ)

end A053865

/-! ## A053865.P14495742593941413331

`A008683(A062378(n+1))^A008480(n+1)`
-/

namespace A053865.P14495742593941413331
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008683 (A062378 (n + 1)).toNat : ℚ) ^ (A008480 (n + 1) : ℤ)

end

end A053865.P14495742593941413331

namespace A053865

/-- `A008683(A062378(n+1))^A008480(n+1)` -/
def P14495742593941413331.Spec : Prop :=
  ∀ n, P14495742593941413331.a n = (A053865 (n + 1) : ℚ)

end A053865

/-! ## A053865.P10699170874076984814

`A189022(n+1)^A026741(A048105(n+1))`
-/

namespace A053865.P10699170874076984814
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A189022 (n + 1) : ℚ) ^ (A026741 (A048105 (n + 1)).toNat : ℤ)

end

end A053865.P10699170874076984814

namespace A053865

/-- `A189022(n+1)^A026741(A048105(n+1))` -/
def P10699170874076984814.Spec : Prop :=
  ∀ n, P10699170874076984814.a n = (A053865 (n + 1) : ℚ)

end A053865

/-! ## A053865.P9603129030398083992

`A007428(n+1)^A143433(A007428(n+1)²)`
-/

namespace A053865.P9603129030398083992
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007428 (n + 1) : ℚ) ^ (A143433 (A007428 (n + 1) ^ 2).toNat : ℤ)

end

end A053865.P9603129030398083992

namespace A053865

/-- `A007428(n+1)^A143433(A007428(n+1)²)` -/
def P9603129030398083992.Spec : Prop :=
  ∀ n, P9603129030398083992.a n = (A053865 (n + 1) : ℚ)

end A053865

/-! ## A053865.P119318267594293318

`A053981((n+1)/∏{p}[n+1, #]*(n+1)/∏{p}[n+1, #^val(n+1, #²)])`
-/

namespace A053865.P119318267594293318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053981 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2) : ℕ) : ℚ)))).toNat

end

end A053865.P119318267594293318

namespace A053865

/-- `A053981((n+1)/∏{p}[n+1, #]*(n+1)/∏{p}[n+1, #^val(n+1, #²)])` -/
def P119318267594293318.Spec : Prop :=
  ∀ n, P119318267594293318.a n = A053865 (n + 1)

end A053865

/-! ## A053865.P8489307297423487099

`A053864(A390449(n+1))`
-/

namespace A053865.P8489307297423487099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053864 (A390449 (n + 1)).toNat

end

end A053865.P8489307297423487099

namespace A053865

/-- `A053864(A390449(n+1))` -/
def P8489307297423487099.Spec : Prop :=
  ∀ n, P8489307297423487099.a n = A053865 (n + 1)

end A053865

/-! ## A053865.P2816298087280198940

`A053981((1+n)*∏{p}[n+1, #^val(n+1, #²)])`
-/

namespace A053865.P2816298087280198940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053981 ((1 + n) * (∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)))

end

end A053865.P2816298087280198940

namespace A053865

/-- `A053981((1+n)*∏{p}[n+1, #^val(n+1, #²)])` -/
def P2816298087280198940.Spec : Prop :=
  ∀ n, P2816298087280198940.a n = A053865 (n + 1)

end A053865

/-! ## A053865.P18445027095933395443

`A189022(n+1)^A330953(A001222((n+1)²)+1)`
-/

namespace A053865.P18445027095933395443
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A189022 (n + 1) : ℚ) ^ (A330953 (A001222 ((n + 1) ^ 2) + 1).toNat : ℤ)

end

end A053865.P18445027095933395443

namespace A053865

/-- `A189022(n+1)^A330953(A001222((n+1)²)+1)` -/
def P18445027095933395443.Spec : Prop :=
  ∀ n, P18445027095933395443.a n = (A053865 (n + 1) : ℚ)

end A053865

/-!
# A053866: Parity of A000203(n), the sum of the divisors of n; a(n) = 1 when n is a square or twice a square, 0 otherwise.

The programs for A053866, the canonical program `A053866.P7754923131584660837` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053866 has offset 1).

The definition of A053866 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A053866.P17681369647132693510

`floor(sqrt(n+1))+floor(sqrt((n+1)/2))-floor(sqrt(n))-floor(sqrt(n/2))`
-/

namespace A053866.P17681369647132693510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.sqrt (n + 1) : ℤ) + ⌊Real.sqrt ((n + 1 : ℚ) / 2 : ℝ)⌋ - (Nat.sqrt n : ℤ) - ⌊Real.sqrt ((n : ℚ) / 2 : ℝ)⌋

end

end A053866.P17681369647132693510

namespace A053866

/-- `floor(sqrt(n+1))+floor(sqrt((n+1)/2))-floor(sqrt(n))-floor(sqrt(n/2))` -/
def P17681369647132693510.Spec : Prop :=
  ∀ n, P17681369647132693510.a n = A053866 (n + 1)

end A053866

/-! ## A053866.P13278276720815864940

`A093709(n+1)`
-/

namespace A053866.P13278276720815864940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093709 (n + 1)

end

end A053866.P13278276720815864940

namespace A053866

/-- `A093709(n+1)` -/
def P13278276720815864940.Spec : Prop :=
  ∀ n, P13278276720815864940.a n = A053866 (n + 1)

end A053866

/-! ## A053866.P2507958326333807151

`A000203(n+1)%2`
-/

namespace A053866.P2507958326333807151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000203 (n + 1)) 2

end

end A053866.P2507958326333807151

namespace A053866

/-- `A000203(n+1)%2` -/
def P2507958326333807151.Spec : Prop :=
  ∀ n, P2507958326333807151.a n = A053866 (n + 1)

end A053866

/-! ## A053866.P2504913001281081542

`A001157(n+1)%2`
-/

namespace A053866.P2504913001281081542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001157 (n + 1)) 2

end

end A053866.P2504913001281081542

namespace A053866

/-- `A001157(n+1)%2` -/
def P2504913001281081542.Spec : Prop :=
  ∀ n, P2504913001281081542.a n = A053866 (n + 1)

end A053866

/-! ## A053866.P7754923131584660837

`A063524(A286357(n+1))`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A053866

/-- `A063524(A286357(n+1))` -/
def P7754923131584660837.Spec : Prop :=
  ∀ n, P7754923131584660837.a n = A053866 (n + 1)

theorem P7754923131584660837.correct : P7754923131584660837.Spec := by
  intro n
  simp only [A053866, Nat.add_sub_cancel]

end A053866

/-! ## A053866.P8872729002374589623

`A063524(A292583(n+1))`
-/

namespace A053866.P8872729002374589623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A292583 (n + 1)).toNat

end

end A053866.P8872729002374589623

namespace A053866

/-- `A063524(A292583(n+1))` -/
def P8872729002374589623.Spec : Prop :=
  ∀ n, P8872729002374589623.a n = A053866 (n + 1)

end A053866

/-! ## A053866.P16078396462457674877

`A000035(A000203(n+1))`
-/

namespace A053866.P16078396462457674877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A000203 (n + 1)).toNat

end

end A053866.P16078396462457674877

namespace A053866

/-- `A000035(A000203(n+1))` -/
def P16078396462457674877.Spec : Prop :=
  ∀ n, P16078396462457674877.a n = A053866 (n + 1)

end A053866

/-! ## A053866.P17047817799332157646

`A295896(A156552(n+1))`
-/

namespace A053866.P17047817799332157646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295896 (A156552 (n + 1)).toNat

end

end A053866.P17047817799332157646

namespace A053866

/-- `A295896(A156552(n+1))` -/
def P17047817799332157646.Spec : Prop :=
  ∀ n, P17047817799332157646.a n = A053866 (n + 1)

end A053866

/-! ## A053866.P16270650575380912533

`∑{d}[n+1, #]%2`
-/

namespace A053866.P16270650575380912533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), d) % 2

end

end A053866.P16270650575380912533

namespace A053866

/-- `∑{d}[n+1, #]%2` -/
def P16270650575380912533.Spec : Prop :=
  ∀ n, (P16270650575380912533.a n : ℤ) = A053866 (n + 1)

end A053866

/-! ## A053866.P18245864149520008547

`and(1, ∑{d}[n+1, #])`
-/

namespace A053866.P18245864149520008547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A053866.P18245864149520008547

namespace A053866

/-- `and(1, ∑{d}[n+1, #])` -/
def P18245864149520008547.Spec : Prop :=
  ∀ n, (P18245864149520008547.a n : ℤ) = A053866 (n + 1)

end A053866

/-! ## A053866.P10866964358929262863

`2-gcd(2, ∑{d}[n+1, #])`
-/

namespace A053866.P10866964358929262863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.gcd 2 (∑ d ∈ Nat.divisors (f1 n), d) : ℤ)

end

end A053866.P10866964358929262863

namespace A053866

/-- `2-gcd(2, ∑{d}[n+1, #])` -/
def P10866964358929262863.Spec : Prop :=
  ∀ n, P10866964358929262863.a n = A053866 (n + 1)

end A053866

/-! ## A053866.P12828056634771433117

`val(∑{d}[n+1, #]²+1, 2)`
-/

namespace A053866.P12828056634771433117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((∑ d ∈ Nat.divisors (f1 n), d) ^ 2 + 1) 2

end

end A053866.P12828056634771433117

namespace A053866

/-- `val(∑{d}[n+1, #]²+1, 2)` -/
def P12828056634771433117.Spec : Prop :=
  ∀ n, (P12828056634771433117.a n : ℤ) = A053866 (n + 1)

end A053866

/-! ## A053866.P8747864811259127857

`or(-2, ∑{d}[n+1, #])+2`
-/

namespace A053866.P8747864811259127857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (-2) ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) + 2

end

end A053866.P8747864811259127857

namespace A053866

/-- `or(-2, ∑{d}[n+1, #])+2` -/
def P8747864811259127857.Spec : Prop :=
  ∀ n, P8747864811259127857.a n = A053866 (n + 1)

end A053866

/-! ## A053866.P12329407412319111748

`and(1, -∑{d}[2*n-(n-1), #])`
-/

namespace A053866.P12329407412319111748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (-((∑ d ∈ Nat.divisors (f1 n).natAbs, d : ℕ) : ℤ))

end

end A053866.P12329407412319111748

namespace A053866

/-- `and(1, -∑{d}[2*n-(n-1), #])` -/
def P12329407412319111748.Spec : Prop :=
  ∀ n, P12329407412319111748.a n = A053866 (n + 1)

end A053866

/-! ## A053866.P11173282337393430058

`and(1, ∑{d}[2*n-(n-1), #]²)`
-/

namespace A053866.P11173282337393430058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n : ℤ) - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 ((∑ d ∈ Nat.divisors (f1 n).natAbs, d) ^ 2)

end

end A053866.P11173282337393430058

namespace A053866

/-- `and(1, ∑{d}[2*n-(n-1), #]²)` -/
def P11173282337393430058.Spec : Prop :=
  ∀ n, (P11173282337393430058.a n : ℤ) = A053866 (n + 1)

end A053866

/-! ## A053866.P8545310513537719913

`A208856(n)%2`
-/

namespace A053866.P8545310513537719913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A208856 n) 2

end

end A053866.P8545310513537719913

namespace A053866

/-- `A208856(n)%2` -/
def P8545310513537719913.Spec : Prop :=
  ∀ n, P8545310513537719913.a n = A053866 (n + 1)

end A053866

/-! ## A053866.P4516411766457289013

`abs(A143259(n+1))`
-/

namespace A053866.P4516411766457289013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A143259 (n + 1)|

end

end A053866.P4516411766457289013

namespace A053866

/-- `abs(A143259(n+1))` -/
def P4516411766457289013.Spec : Prop :=
  ∀ n, P4516411766457289013.a n = A053866 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4516411766457289013.correct : P4516411766457289013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053866] [A053866.P4516411766457289013.a, A053866.P7754923131584660837.a] [A063524, A063524.P5631347671191003537.a, A143259, A143259.P1082884645466635288.a, A286357, A286357.P14769850405548421969.a, A000007, A000007.P6599383543502402472.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001511, A001511.P17146462531039486101.a, A008836, A008836.P691704047226663751.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A006519, A006519.P10435570611646570274.a, A033999, A033999.P17703899380244199787.a, A171977, A171977.P14092944863121073856.a]

end A053866

/-! ## A053866.P10761665423410137245

`abs(A214509(n+1))`
-/

namespace A053866.P10761665423410137245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A214509 (n + 1)|

end

end A053866.P10761665423410137245

namespace A053866

/-- `abs(A214509(n+1))` -/
def P10761665423410137245.Spec : Prop :=
  ∀ n, P10761665423410137245.a n = A053866 (n + 1)

end A053866

/-! ## A053866.P7923008163322281929

`abs(A359818(n+1))`
-/

namespace A053866.P7923008163322281929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A359818 (n + 1)|

end

end A053866.P7923008163322281929

namespace A053866

/-- `abs(A359818(n+1))` -/
def P7923008163322281929.Spec : Prop :=
  ∀ n, P7923008163322281929.a n = A053866 (n + 1)

end A053866

/-! ## A053866.P16661273357534728217

`and(1, Δ[A160664(n)])`
-/

namespace A053866.P16661273357534728217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (f1 (n + 1) - f1 n)

end

end A053866.P16661273357534728217

namespace A053866

/-- `and(1, Δ[A160664(n)])` -/
def P16661273357534728217.Spec : Prop :=
  ∀ n, P16661273357534728217.a n = A053866 (n + 1)

end A053866

/-!
# A053867: Parity of sum of divisors of n less than n.

The programs for A053867, the canonical program `A053867.P619439304857458615` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053867 has offset 1).

The definition of A053867 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A053867.P619439304857458615

`A001065(n+1)%2`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A053867

/-- `A001065(n+1)%2` -/
def P619439304857458615.Spec : Prop :=
  ∀ n, P619439304857458615.a n = A053867 (n + 1)

theorem P619439304857458615.correct : P619439304857458615.Spec := by
  intro n
  simp only [A053867, Nat.add_sub_cancel]

end A053867

/-! ## A053867.P569505006095746062

`(A000203(n+1)-(n+1))%2`
-/

namespace A053867.P569505006095746062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000203 (n + 1) - (n + 1 : ℤ)) 2

end

end A053867.P569505006095746062

namespace A053867

/-- `(A000203(n+1)-(n+1))%2` -/
def P569505006095746062.Spec : Prop :=
  ∀ n, P569505006095746062.a n = A053867 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P569505006095746062.correct : P569505006095746062.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053867] [A053867.P569505006095746062.a, A053867.P619439304857458615.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a]

end A053867

/-! ## A053867.P1400094810130761919

`∑[1+Δ[∑{d}[n, #]]]%2`
-/

namespace A053867.P1400094810130761919
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A053867.P1400094810130761919

namespace A053867

/-- `∑[1+Δ[∑{d}[n, #]]]%2` -/
def P1400094810130761919.Spec : Prop :=
  ∀ n, P1400094810130761919.a n = A053867 (n + 1)

end A053867

/-! ## A053867.P11055729783738214969

`∑[Δ[∑{d}[n, #]]-1]%2`
-/

namespace A053867.P11055729783738214969
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A053867.P11055729783738214969

namespace A053867

/-- `∑[Δ[∑{d}[n, #]]-1]%2` -/
def P11055729783738214969.Spec : Prop :=
  ∀ n, P11055729783738214969.a n = A053867 (n + 1)

end A053867

/-! ## A053867.P15200737633526816916

`and(1, ∑[1+Δ[∑{d}[n, #]]])`
-/

namespace A053867.P15200737633526816916
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A053867.P15200737633526816916

namespace A053867

/-- `and(1, ∑[1+Δ[∑{d}[n, #]]])` -/
def P15200737633526816916.Spec : Prop :=
  ∀ n, P15200737633526816916.a n = A053867 (n + 1)

end A053867

/-! ## A053867.P11757417724650768167

`and(1, ∑[Δ[∑{d}[n, #]]-1])`
-/

namespace A053867.P11757417724650768167
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A053867.P11757417724650768167

namespace A053867

/-- `and(1, ∑[Δ[∑{d}[n, #]]-1])` -/
def P11757417724650768167.Spec : Prop :=
  ∀ n, P11757417724650768167.a n = A053867 (n + 1)

end A053867

/-! ## A053867.P15532943871593557552

`log2(gcd(2, ∑{d}[n+1, #]+n))`
-/

namespace A053867.P15532943871593557552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 (∑ d ∈ Nat.divisors (f1 n), d + n) : ℝ)

end

end A053867.P15532943871593557552

namespace A053867

/-- `log2(gcd(2, ∑{d}[n+1, #]+n))` -/
def P15532943871593557552.Spec : Prop :=
  ∀ n, P15532943871593557552.a n = (A053867 (n + 1) : ℝ)

end A053867

/-! ## A053867.P16939177997793642289

`(1+∑{d}[1+n, #]+n)%2`
-/

namespace A053867.P16939177997793642289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + ∑ d ∈ Nat.divisors (f1 n), d + n) % 2

end

end A053867.P16939177997793642289

namespace A053867

/-- `(1+∑{d}[1+n, #]+n)%2` -/
def P16939177997793642289.Spec : Prop :=
  ∀ n, (P16939177997793642289.a n : ℤ) = A053867 (n + 1)

end A053867

/-! ## A053867.P3397769097102247771

`and(1, 1+∑{d}[1+n, #]+n)`
-/

namespace A053867.P3397769097102247771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (1 + ∑ d ∈ Nat.divisors (f1 n), d + n)

end

end A053867.P3397769097102247771

namespace A053867

/-- `and(1, 1+∑{d}[1+n, #]+n)` -/
def P3397769097102247771.Spec : Prop :=
  ∀ n, (P3397769097102247771.a n : ℤ) = A053867 (n + 1)

end A053867

/-! ## A053867.P14138880184431313041

`A067558(n+1)%2`
-/

namespace A053867.P14138880184431313041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A067558 (n + 1)) 2

end

end A053867.P14138880184431313041

namespace A053867

/-- `A067558(n+1)%2` -/
def P14138880184431313041.Spec : Prop :=
  ∀ n, P14138880184431313041.a n = A053867 (n + 1)

end A053867

/-! ## A053867.P12178509269039509160

`A091570(n+1)%2`
-/

namespace A053867.P12178509269039509160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091570 (n + 1)) 2

end

end A053867.P12178509269039509160

namespace A053867

/-- `A091570(n+1)%2` -/
def P12178509269039509160.Spec : Prop :=
  ∀ n, P12178509269039509160.a n = A053867 (n + 1)

end A053867

/-! ## A053867.P10188766255552205127

`A091954(n+1)%2`
-/

namespace A053867.P10188766255552205127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091954 (n + 1)) 2

end

end A053867.P10188766255552205127

namespace A053867

/-- `A091954(n+1)%2` -/
def P10188766255552205127.Spec : Prop :=
  ∀ n, P10188766255552205127.a n = A053867 (n + 1)

end A053867

/-! ## A053867.P8201543013581181921

`A155085(n+1)%2`
-/

namespace A053867.P8201543013581181921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A155085 (n + 1)) 2

end

end A053867.P8201543013581181921

namespace A053867

/-- `A155085(n+1)%2` -/
def P8201543013581181921.Spec : Prop :=
  ∀ n, P8201543013581181921.a n = A053867 (n + 1)

end A053867

/-! ## A053867.P9677231648332330354

`A169813(n+1)%2`
-/

namespace A053867.P9677231648332330354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A169813 (n + 1)) 2

end

end A053867.P9677231648332330354

namespace A053867

/-- `A169813(n+1)%2` -/
def P9677231648332330354.Spec : Prop :=
  ∀ n, P9677231648332330354.a n = A053867 (n + 1)

end A053867

/-! ## A053867.P12100018358141964699

`A227320(n+1)%2`
-/

namespace A053867.P12100018358141964699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A227320 (n + 1)) 2

end

end A053867.P12100018358141964699

namespace A053867

/-- `A227320(n+1)%2` -/
def P12100018358141964699.Spec : Prop :=
  ∀ n, P12100018358141964699.a n = A053867 (n + 1)

end A053867

/-! ## A053867.P5466964502472378846

`A235799(n+1)%2`
-/

namespace A053867.P5466964502472378846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A235799 (n + 1)) 2

end

end A053867.P5466964502472378846

namespace A053867

/-- `A235799(n+1)%2` -/
def P5466964502472378846.Spec : Prop :=
  ∀ n, P5466964502472378846.a n = A053867 (n + 1)

end A053867

/-! ## A053867.P5737855918025565157

`A276634(n+1)%2`
-/

namespace A053867.P5737855918025565157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A276634 (n + 1)) 2

end

end A053867.P5737855918025565157

namespace A053867

/-- `A276634(n+1)%2` -/
def P5737855918025565157.Spec : Prop :=
  ∀ n, P5737855918025565157.a n = A053867 (n + 1)

end A053867

/-! ## A053867.P3983866205155543773

`A279363(n+1)%2`
-/

namespace A053867.P3983866205155543773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A279363 (n + 1)) 2

end

end A053867.P3983866205155543773

namespace A053867

/-- `A279363(n+1)%2` -/
def P3983866205155543773.Spec : Prop :=
  ∀ n, P3983866205155543773.a n = A053867 (n + 1)

end A053867

/-! ## A053867.P12131518540545211868

`A279364(n+1)%2`
-/

namespace A053867.P12131518540545211868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A279364 (n + 1)) 2

end

end A053867.P12131518540545211868

namespace A053867

/-- `A279364(n+1)%2` -/
def P12131518540545211868.Spec : Prop :=
  ∀ n, P12131518540545211868.a n = A053867 (n + 1)

end A053867

/-! ## A053867.P9251337010128843130

`A324048(n+1)%2`
-/

namespace A053867.P9251337010128843130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A324048 (n + 1)) 2

end

end A053867.P9251337010128843130

namespace A053867

/-- `A324048(n+1)%2` -/
def P9251337010128843130.Spec : Prop :=
  ∀ n, P9251337010128843130.a n = A053867 (n + 1)

end A053867

/-!
# A053868: Numbers whose sum of proper divisors is odd.

The programs for A053868, the canonical program `A053868.P14125084353672620264` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053868 has offset 1).

The definition of A053868 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053868.P1446119906752809468

`eq[1, and(1, A297159(n+1))]+1`
-/

namespace A053868.P1446119906752809468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A297159 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A053868.P1446119906752809468

namespace A053868

/-- `eq[1, and(1, A297159(n+1))]+1` -/
def P1446119906752809468.Spec : Prop :=
  ∀ n, (P1446119906752809468.a n : ℤ) = A053868 (n + 1)

end A053868

/-! ## A053868.P14125084353672620264

`eq[n%2, A053866(n+1)]+1`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A053868

/-- `eq[n%2, A053866(n+1)]+1` -/
def P14125084353672620264.Spec : Prop :=
  ∀ n, (P14125084353672620264.a n : ℤ) = A053868 (n + 1)

theorem P14125084353672620264.correct : P14125084353672620264.Spec := by
  intro n
  simp only [A053868, Nat.add_sub_cancel]

end A053868

/-! ## A053868.P14633632108409414185

`lt[and(1, n-A000203(n+1)), 1]+1`
-/

namespace A053868.P14633632108409414185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ((n : ℤ) - A000203 (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A053868.P14633632108409414185

namespace A053868

/-- `lt[and(1, n-A000203(n+1)), 1]+1` -/
def P14633632108409414185.Spec : Prop :=
  ∀ n, (P14633632108409414185.a n : ℤ) = A053868 (n + 1)

end A053868

/-! ## A053868.P12493284579026350395

`∪[A088827(n+1), A088828(n+1)]`
-/

namespace A053868.P12493284579026350395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088827 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088828 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A053868.P12493284579026350395

namespace A053868

/-- `∪[A088827(n+1), A088828(n+1)]` -/
def P12493284579026350395.Spec : Prop :=
  ∀ n, (P12493284579026350395.a n : ℤ) = A053868 (n + 1)

end A053868

/-! ## A053868.P15696969615358616296

`∪[A088827(n+1), A374475(n+1)]`
-/

namespace A053868.P15696969615358616296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088827 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374475 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A053868.P15696969615358616296

namespace A053868

/-- `∪[A088827(n+1), A374475(n+1)]` -/
def P15696969615358616296.Spec : Prop :=
  ∀ n, (P15696969615358616296.a n : ℤ) = A053868 (n + 1)

end A053868

/-! ## A053868.P8605548832047524601

`eq[2, A020639(A000203(n+1)+n)]+1`
-/

namespace A053868.P8605548832047524601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000203 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A053868.P8605548832047524601

namespace A053868

/-- `eq[2, A020639(A000203(n+1)+n)]+1` -/
def P8605548832047524601.Spec : Prop :=
  ∀ n, (P8605548832047524601.a n : ℤ) = A053868 (n + 1)

end A053868

/-! ## A053868.P11478260975124670177

`lt[1, A005117(val(A000203(n+1)+n, 2)+1)]+1`
-/

namespace A053868.P11478260975124670177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (SequenceMachineLib.valuation (A000203 (n + 1) + (n : ℤ)).toNat 2 + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A053868.P11478260975124670177

namespace A053868

/-- `lt[1, A005117(val(A000203(n+1)+n, 2)+1)]+1` -/
def P11478260975124670177.Spec : Prop :=
  ∀ n, (P11478260975124670177.a n : ℤ) = A053868 (n + 1)

end A053868

/-! ## A053868.P13573816641520306896

`eq[1, A053867(n+1)]+1`
-/

namespace A053868.P13573816641520306896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053867 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A053868.P13573816641520306896

namespace A053868

/-- `eq[1, A053867(n+1)]+1` -/
def P13573816641520306896.Spec : Prop :=
  ∀ n, (P13573816641520306896.a n : ℤ) = A053868 (n + 1)

end A053868

/-! ## A053868.P5529430277537673858

`record[(n+2)*A053867(n+2)]`
-/

namespace A053868.P5529430277537673858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A053867 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053868.P5529430277537673858

namespace A053868

/-- `record[(n+2)*A053867(n+2)]` -/
def P5529430277537673858.Spec : Prop :=
  ∀ n, P5529430277537673858.a n = A053868 (n + 1)

end A053868

/-! ## A053868.P1673397875624234452

`eq[1, gcd(2, A336646(n+1))]+1`
-/

namespace A053868.P1673397875624234452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A336646 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A053868.P1673397875624234452

namespace A053868

/-- `eq[1, gcd(2, A336646(n+1))]+1` -/
def P1673397875624234452.Spec : Prop :=
  ∀ n, (P1673397875624234452.a n : ℤ) = A053868 (n + 1)

end A053868

/-! ## A053868.P17738338816082479003

`eq[1, val(A091818(n+2), 2)]+2`
-/

namespace A053868.P17738338816082479003
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A091818 (n + 2)).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A053868.P17738338816082479003

namespace A053868

/-- `eq[1, val(A091818(n+2), 2)]+2` -/
def P17738338816082479003.Spec : Prop :=
  ∀ n, (P17738338816082479003.a n : ℤ) = A053868 (n + 1)

end A053868

/-! ## A053868.P6017356576336129398

`filter[A344180(n), A053867(#)]`
-/

namespace A053868.P6017356576336129398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053867 (f1 j).toNat = 1) n)

end

end A053868.P6017356576336129398

namespace A053868

/-- `filter[A344180(n), A053867(#)]` -/
def P6017356576336129398.Spec : Prop :=
  ∀ n, P6017356576336129398.a n = A053868 (n + 1)

end A053868

/-! ## A053868.P1669495688796115656

`filter[A263715(n+2), A053867(#)]`
-/

namespace A053868.P1669495688796115656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263715 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053867 (f1 j).toNat = 1) n)

end

end A053868.P1669495688796115656

namespace A053868

/-- `filter[A263715(n+2), A053867(#)]` -/
def P1669495688796115656.Spec : Prop :=
  ∀ n, P1669495688796115656.a n = A053868 (n + 1)

end A053868

/-! ## A053868.P135806319995635570

`filter[A079298(n+2), A053867(#)]`
-/

namespace A053868.P135806319995635570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079298 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053867 (f1 j).toNat = 1) n)

end

end A053868.P135806319995635570

namespace A053868

/-- `filter[A079298(n+2), A053867(#)]` -/
def P135806319995635570.Spec : Prop :=
  ∀ n, P135806319995635570.a n = A053868 (n + 1)

end A053868

/-! ## A053868.P17998920078052825668

`filter[A047595(n+2), A053867(#)]`
-/

namespace A053868.P17998920078052825668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047595 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053867 (f1 j).toNat = 1) n)

end

end A053868.P17998920078052825668

namespace A053868

/-- `filter[A047595(n+2), A053867(#)]` -/
def P17998920078052825668.Spec : Prop :=
  ∀ n, P17998920078052825668.a n = A053868 (n + 1)

end A053868

/-! ## A053868.P12005758657265389898

`filter[A000401(n+2), A053867(#)]`
-/

namespace A053868.P12005758657265389898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000401 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053867 (f1 j).toNat = 1) n)

end

end A053868.P12005758657265389898

namespace A053868

/-- `filter[A000401(n+2), A053867(#)]` -/
def P12005758657265389898.Spec : Prop :=
  ∀ n, P12005758657265389898.a n = A053868 (n + 1)

end A053868

/-! ## A053868.P12695212214909762473

`filter[A129487(n+1), A053867(#)]`
-/

namespace A053868.P12695212214909762473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129487 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053867 (f1 j).toNat = 1) n)

end

end A053868.P12695212214909762473

namespace A053868

/-- `filter[A129487(n+1), A053867(#)]` -/
def P12695212214909762473.Spec : Prop :=
  ∀ n, P12695212214909762473.a n = A053868 (n + 1)

end A053868

/-! ## A053868.P15257402142440344584

`filter[A230308(n+1), A053867(#)]`
-/

namespace A053868.P15257402142440344584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230308 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053867 (f1 j).toNat = 1) n)

end

end A053868.P15257402142440344584

namespace A053868

/-- `filter[A230308(n+1), A053867(#)]` -/
def P15257402142440344584.Spec : Prop :=
  ∀ n, P15257402142440344584.a n = A053868 (n + 1)

end A053868

/-! ## A053868.P14814030280263421488

`filter[A054027(n+1), A053867(#)]`
-/

namespace A053868.P14814030280263421488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054027 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053867 (f1 j).toNat = 1) n)

end

end A053868.P14814030280263421488

namespace A053868

/-- `filter[A054027(n+1), A053867(#)]` -/
def P14814030280263421488.Spec : Prop :=
  ∀ n, P14814030280263421488.a n = A053868 (n + 1)

end A053868

/-! ## A053868.P4295849069001767517

`filter[A132999(n+1), A053867(#)]`
-/

namespace A053868.P4295849069001767517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053867 (f1 j).toNat = 1) n)

end

end A053868.P4295849069001767517

namespace A053868

/-- `filter[A132999(n+1), A053867(#)]` -/
def P4295849069001767517.Spec : Prop :=
  ∀ n, P4295849069001767517.a n = A053868 (n + 1)

end A053868

/-!
# A053869: Sum of divisors of n less than n is even.

The programs for A053869, the canonical program `A053869.P16130474736849272143` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053869 has offset 1).

The definition of A053869 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053869.P229760306598271634

`∪[2*comp[∪[2*n², n²]], Δ[n²]²]`
-/

namespace A053869.P229760306598271634
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f3 j = x) ∨ ∃ j, f4 j = x) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f5 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f6 (n + 1) : ℤ) - (f6 n : ℤ)) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f5 j = (x : ℤ)) n

end

end A053869.P229760306598271634

namespace A053869

/-- `∪[2*comp[∪[2*n², n²]], Δ[n²]²]` -/
def P229760306598271634.Spec : Prop :=
  ∀ n, (P229760306598271634.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P16130474736849272143

`eq[1, (A000203(n+1)+n)%2]+1`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A053869

/-- `eq[1, (A000203(n+1)+n)%2]+1` -/
def P16130474736849272143.Spec : Prop :=
  ∀ n, (P16130474736849272143.a n : ℤ) = A053869 (n + 1)

theorem P16130474736849272143.correct : P16130474736849272143.Spec := by
  intro n
  simp only [A053869, Nat.add_sub_cancel]

end A053869

/-! ## A053869.P16140621405957039389

`∪[A088829(n+1), A016754(n)]`
-/

namespace A053869.P16140621405957039389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088829 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016754 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A053869.P16140621405957039389

namespace A053869

/-- `∪[A088829(n+1), A016754(n)]` -/
def P16140621405957039389.Spec : Prop :=
  ∀ n, (P16140621405957039389.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P7751038184835017856

`∪[A088829(n+1), A216780(n+1)]`
-/

namespace A053869.P7751038184835017856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088829 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216780 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A053869.P7751038184835017856

namespace A053869

/-- `∪[A088829(n+1), A216780(n+1)]` -/
def P7751038184835017856.Spec : Prop :=
  ∀ n, (P7751038184835017856.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P12511256123804680472

`eq[A323158(2*(n+1)), A323158(n+1)]+1`
-/

namespace A053869.P12511256123804680472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323158 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323158 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A053869.P12511256123804680472

namespace A053869

/-- `eq[A323158(2*(n+1)), A323158(n+1)]+1` -/
def P12511256123804680472.Spec : Prop :=
  ∀ n, (P12511256123804680472.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P6065750170531475164

`eq[2, A020639(A155085(n+1))]+1`
-/

namespace A053869.P6065750170531475164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A155085 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A053869.P6065750170531475164

namespace A053869

/-- `eq[2, A020639(A155085(n+1))]+1` -/
def P6065750170531475164.Spec : Prop :=
  ∀ n, (P6065750170531475164.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P9071770966828220425

`eq[1, A053867(n+1)+1]+1`
-/

namespace A053869.P9071770966828220425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053867 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A053869.P9071770966828220425

namespace A053869

/-- `eq[1, A053867(n+1)+1]+1` -/
def P9071770966828220425.Spec : Prop :=
  ∀ n, (P9071770966828220425.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P3572913491020205327

`eq[2, gcd(2, A169813(n+1))]+1`
-/

namespace A053869.P3572913491020205327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A169813 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A053869.P3572913491020205327

namespace A053869

/-- `eq[2, gcd(2, A169813(n+1))]+1` -/
def P3572913491020205327.Spec : Prop :=
  ∀ n, (P3572913491020205327.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P878715228747582405

`lt[(n+1+A082071(n+1))%2, 1]+1`
-/

namespace A053869.P878715228747582405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n + 1 : ℤ) + A082071 (n + 1)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A053869.P878715228747582405

namespace A053869

/-- `lt[(n+1+A082071(n+1))%2, 1]+1` -/
def P878715228747582405.Spec : Prop :=
  ∀ n, (P878715228747582405.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P15084157208893636899

`eq[and(1, n), A093709(n)]`
-/

namespace A053869.P15084157208893636899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093709 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A053869.P15084157208893636899

namespace A053869

/-- `eq[and(1, n), A093709(n)]` -/
def P15084157208893636899.Spec : Prop :=
  ∀ n, (P15084157208893636899.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P14827687757021170811

`eq[1, gcd(8, n+A069283(n))]`
-/

namespace A053869.P14827687757021170811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 8 ((n : ℤ) + A069283 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A053869.P14827687757021170811

namespace A053869

/-- `eq[1, gcd(8, n+A069283(n))]` -/
def P14827687757021170811.Spec : Prop :=
  ∀ n, (P14827687757021170811.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P16856642123662846496

`eq[0, A001065(1+n)%2]+1`
-/

namespace A053869.P16856642123662846496
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001065 (1 + n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A053869.P16856642123662846496

namespace A053869

/-- `eq[0, A001065(1+n)%2]+1` -/
def P16856642123662846496.Spec : Prop :=
  ∀ n, (P16856642123662846496.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P18195341112553723264

`lt[(A039653(n)+n+1)%2, 1]`
-/

namespace A053869.P18195341112553723264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A039653 n + (n + 1 : ℤ)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A053869.P18195341112553723264

namespace A053869

/-- `lt[(A039653(n)+n+1)%2, 1]` -/
def P18195341112553723264.Spec : Prop :=
  ∀ n, (P18195341112553723264.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P10999160991289921587

`eq[1, (A237588(abs(1-n)+1)+n)%2]`
-/

namespace A053869.P10999160991289921587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A237588 (|1 - (n : ℤ)| + 1).toNat + (n : ℤ)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A053869.P10999160991289921587

namespace A053869

/-- `eq[1, (A237588(abs(1-n)+1)+n)%2]` -/
def P10999160991289921587.Spec : Prop :=
  ∀ n, (P10999160991289921587.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P82918484842050861

`lt[val(n+2-A001227(n+1), 2), 1]+1`
-/

namespace A053869.P82918484842050861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((n + 2 : ℤ) - A001227 (n + 1)).toNat 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A053869.P82918484842050861

namespace A053869

/-- `lt[val(n+2-A001227(n+1), 2), 1]+1` -/
def P82918484842050861.Spec : Prop :=
  ∀ n, (P82918484842050861.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P11089935275529503077

`eq[A000035(n), A093709(n)]`
-/

namespace A053869.P11089935275529503077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093709 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A053869.P11089935275529503077

namespace A053869

/-- `eq[A000035(n), A093709(n)]` -/
def P11089935275529503077.Spec : Prop :=
  ∀ n, (P11089935275529503077.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P13386492374823931262

`eq[A091337(n), A093709(n)]`
-/

namespace A053869.P13386492374823931262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091337 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093709 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A053869.P13386492374823931262

namespace A053869

/-- `eq[A091337(n), A093709(n)]` -/
def P13386492374823931262.Spec : Prop :=
  ∀ n, (P13386492374823931262.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P7568985073895500599

`eq[A093709(n), A101455(n)]`
-/

namespace A053869.P7568985073895500599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093709 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101455 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A053869.P7568985073895500599

namespace A053869

/-- `eq[A093709(n), A101455(n)]` -/
def P7568985073895500599.Spec : Prop :=
  ∀ n, (P7568985073895500599.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P17400916699326701729

`eq[A093709(n), A109718(n)]`
-/

namespace A053869.P17400916699326701729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093709 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109718 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A053869.P17400916699326701729

namespace A053869

/-- `eq[A093709(n), A109718(n)]` -/
def P17400916699326701729.Spec : Prop :=
  ∀ n, (P17400916699326701729.a n : ℤ) = A053869 (n + 1)

end A053869

/-! ## A053869.P5563819624424744571

`eq[A093709(n), A109753(n)]`
-/

namespace A053869.P5563819624424744571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093709 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109753 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A053869.P5563819624424744571

namespace A053869

/-- `eq[A093709(n), A109753(n)]` -/
def P5563819624424744571.Spec : Prop :=
  ∀ n, (P5563819624424744571.a n : ℤ) = A053869 (n + 1)

end A053869

/-!
# A053871: a(n) = 2*(n-1)*(a(n-1) + a(n-2)), starting a(0) = 1; a(1) = 0.

The programs for A053871, the canonical program `A053871.P1440432695858852688` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053871 has offset 0).

The definition of A053871 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n-1)*(a(n-1)+a(n-2))` (program `A053871.P1440432695858852688`, by `A053871.P1440432695858852688.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A053871.P1440432695858852688

`2*(n-1)*(a(n-1)+a(n-2))` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A053871

/-- `2*(n-1)*(a(n-1)+a(n-2))` -/
def P1440432695858852688.Spec : Prop :=
  ∀ n, P1440432695858852688.a n = A053871 n

theorem P1440432695858852688.correct : P1440432695858852688.Spec := by
  intro n
  simp only [A053871]

end A053871

/-! ## A053871.P4774877599911584859

`∑{#}[n, A395454(C(n+1, 2)+#)]`
-/

namespace A053871.P4774877599911584859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A395454 (Nat.choose (n + 1) 2 + k)

end

end A053871.P4774877599911584859

namespace A053871

/-- `∑{#}[n, A395454(C(n+1, 2)+#)]` -/
def P4774877599911584859.Spec : Prop :=
  ∀ n, P4774877599911584859.a n = A053871 n

end A053871

/-! ## A053871.P902975043202527785

`A054479(n)/A001147(n)`
-/

namespace A053871.P902975043202527785
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054479 n : ℚ) / (A001147 n : ℚ)

end

end A053871.P902975043202527785

namespace A053871

/-- `A054479(n)/A001147(n)` -/
def P902975043202527785.Spec : Prop :=
  ∀ n, P902975043202527785.a n = (A053871 n : ℚ)

end A053871

/-! ## A053871.P12120247564253278514

`A055140(∑[n])`
-/

namespace A053871.P12120247564253278514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055140 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A053871.P12120247564253278514

namespace A053871

/-- `A055140(∑[n])` -/
def P12120247564253278514.Spec : Prop :=
  ∀ n, P12120247564253278514.a n = A053871 n

end A053871

/-! ## A053871.P12368028308855213923

`A165968(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A053871.P12368028308855213923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A165968 (n + 1) - a (n - 1)

end

end A053871.P12368028308855213923

namespace A053871

/-- `A165968(n+1)-a(n-1)` -/
def P12368028308855213923.Spec : Prop :=
  ∀ n, P12368028308855213923.a n = A053871 n

end A053871

/-! ## A053871.P14707983636635133229

`(a(n-1)+a(n-2))*A004275(n)` with `a(0)=1, a(1)=0`
-/

namespace A053871.P14707983636635133229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  (a (n - 1) + a (n - 2)) * A004275 n

end

end A053871.P14707983636635133229

namespace A053871

/-- `(a(n-1)+a(n-2))*A004275(n)` -/
def P14707983636635133229.Spec : Prop :=
  ∀ n, P14707983636635133229.a n = A053871 n

end A053871

/-! ## A053871.P3740876564009663175

`∑{#}[n, (-1)^(n-#)*C(n, #)*A001147(#)]`
-/

namespace A053871.P3740876564009663175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A001147 k : ℚ)

end

end A053871.P3740876564009663175

namespace A053871

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A001147(#)]` -/
def P3740876564009663175.Spec : Prop :=
  ∀ n, P3740876564009663175.a n = (A053871 n : ℚ)

end A053871

/-! ## A053871.P17538649161802047324

`A001147(n)-A370253(n)`
-/

namespace A053871.P17538649161802047324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001147 n - A370253 n

end

end A053871.P17538649161802047324

namespace A053871

/-- `A001147(n)-A370253(n)` -/
def P17538649161802047324.Spec : Prop :=
  ∀ n, P17538649161802047324.a n = A053871 n

/-- Found by the tactic `unfold_references`. -/
theorem P17538649161802047324.correct : P17538649161802047324.Spec := by
  intro n
  simp only [A053871, Nat.add_sub_cancel, A053871.P17538649161802047324.a, A053871.P1440432695858852688.a, A001147, A001147.P13514244325274963007.a, A370253, A370253.P12966461108388290693.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A053871

/-!
# A053872: Primes arising in A053782.

The programs for A053872, the canonical program `A053872.P7328213607598435328` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053872 has offset 1).

The definition of A053872 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 606 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A053872.P7328213607598435328

`A053767(A053782(1+n))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A053872

/-- `A053767(A053782(1+n))` -/
def P7328213607598435328.Spec : Prop :=
  ∀ n, P7328213607598435328.a n = A053872 (n + 1)

theorem P7328213607598435328.correct : P7328213607598435328.Spec := by
  intro n
  simp only [A053872, Nat.add_sub_cancel]

end A053872

/-! ## A053872.P10063015427419025806

`A051349(A053782(1+n)+1)-1`
-/

namespace A053872.P10063015427419025806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 (A053782 (1 + n) + 1).toNat - 1

end

end A053872.P10063015427419025806

namespace A053872

/-- `A051349(A053782(1+n)+1)-1` -/
def P10063015427419025806.Spec : Prop :=
  ∀ n, P10063015427419025806.a n = A053872 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10063015427419025806.correct : P10063015427419025806.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A053872] [A053872.P10063015427419025806.a, A053872.P7328213607598435328.a] [A051349, A051349.P2414547720400107792.a, A053767, A053767.P11805917997260904903.a, A053782, A053782.P13361747422942204501.f1, A053782.P13361747422942204501.a, A013919, A013919.P4603668033826040602.f1, A013919.P4603668033826040602.a, A018252, A018252.P12209368398324920531.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a, A227314, A227314.P12819489629831864701.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a]

end A053872

/-! ## A053872.P724413134733095794

`p?[A053767(n)]`
-/

namespace A053872.P724413134733095794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053872.P724413134733095794

namespace A053872

/-- `p?[A053767(n)]` -/
def P724413134733095794.Spec : Prop :=
  ∀ n, P724413134733095794.a n = A053872 (n + 1)

end A053872

/-! ## A053872.P15227288118350630162

`p?[A051349(n)-1]`
-/

namespace A053872.P15227288118350630162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053872.P15227288118350630162

namespace A053872

/-- `p?[A051349(n)-1]` -/
def P15227288118350630162.Spec : Prop :=
  ∀ n, P15227288118350630162.a n = A053872 (n + 1)

end A053872

/-! ## A053872.P9642353619431353585

`p?[∑[A002808(n+1)]]`
-/

namespace A053872.P9642353619431353585
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053872.P9642353619431353585

namespace A053872

/-- `p?[∑[A002808(n+1)]]` -/
def P9642353619431353585.Spec : Prop :=
  ∀ n, P9642353619431353585.a n = A053872 (n + 1)

end A053872

/-! ## A053872.P16971722504400777259

`p?[∑[A018252(n+2)]]`
-/

namespace A053872.P16971722504400777259
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053872.P16971722504400777259

namespace A053872

/-- `p?[∑[A018252(n+2)]]` -/
def P16971722504400777259.Spec : Prop :=
  ∀ n, P16971722504400777259.a n = A053872 (n + 1)

end A053872

/-! ## A053872.P4256834691229031473

`p?[Δ[A023539(n+1)]]`
-/

namespace A053872.P4256834691229031473
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023539 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053872.P4256834691229031473

namespace A053872

/-- `p?[Δ[A023539(n+1)]]` -/
def P4256834691229031473.Spec : Prop :=
  ∀ n, P4256834691229031473.a n = A053872 (n + 1)

end A053872

/-! ## A053872.P14348354897314528931

`p?[∑[A065090(n+3)]]`
-/

namespace A053872.P14348354897314528931
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053872.P14348354897314528931

namespace A053872

/-- `p?[∑[A065090(n+3)]]` -/
def P14348354897314528931.Spec : Prop :=
  ∀ n, P14348354897314528931.a n = A053872 (n + 1)

end A053872

/-! ## A053872.P555049868859468757

`p?[∑[A141468(n+3)]]`
-/

namespace A053872.P555049868859468757
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053872.P555049868859468757

namespace A053872

/-- `p?[∑[A141468(n+3)]]` -/
def P555049868859468757.Spec : Prop :=
  ∀ n, P555049868859468757.a n = A053872 (n + 1)

end A053872

/-! ## A053872.P15502394998079220587

`p?[A175967(n+1)-2]`
-/

namespace A053872.P15502394998079220587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175967 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053872.P15502394998079220587

namespace A053872

/-- `p?[A175967(n+1)-2]` -/
def P15502394998079220587.Spec : Prop :=
  ∀ n, P15502394998079220587.a n = A053872 (n + 1)

end A053872

/-! ## A053872.P13787662708047294697

`p?[∑[comp[A006530(n+1)]]]`
-/

namespace A053872.P13787662708047294697
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A053872.P13787662708047294697

namespace A053872

/-- `p?[∑[comp[A006530(n+1)]]]` -/
def P13787662708047294697.Spec : Prop :=
  ∀ n, (P13787662708047294697.a n : ℤ) = A053872 (n + 1)

end A053872

/-! ## A053872.P8894015871251520259

`p?[∑[comp[A008578(n+1)]]]`
-/

namespace A053872.P8894015871251520259
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A053872.P8894015871251520259

namespace A053872

/-- `p?[∑[comp[A008578(n+1)]]]` -/
def P8894015871251520259.Spec : Prop :=
  ∀ n, (P8894015871251520259.a n : ℤ) = A053872 (n + 1)

end A053872

/-! ## A053872.P5256698133741446109

`p?[∑[comp[A014963(n+1)]]]`
-/

namespace A053872.P5256698133741446109
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A053872.P5256698133741446109

namespace A053872

/-- `p?[∑[comp[A014963(n+1)]]]` -/
def P5256698133741446109.Spec : Prop :=
  ∀ n, (P5256698133741446109.a n : ℤ) = A053872 (n + 1)

end A053872

/-! ## A053872.P13351413969919541531

`p?[∑[comp[A020639(n+1)]]]`
-/

namespace A053872.P13351413969919541531
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A053872.P13351413969919541531

namespace A053872

/-- `p?[∑[comp[A020639(n+1)]]]` -/
def P13351413969919541531.Spec : Prop :=
  ∀ n, (P13351413969919541531.a n : ℤ) = A053872 (n + 1)

end A053872

/-! ## A053872.P1483061408287270064

`p?[∑[comp[A025473(n+1)]]]`
-/

namespace A053872.P1483061408287270064
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025473 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A053872.P1483061408287270064

namespace A053872

/-- `p?[∑[comp[A025473(n+1)]]]` -/
def P1483061408287270064.Spec : Prop :=
  ∀ n, (P1483061408287270064.a n : ℤ) = A053872 (n + 1)

end A053872

/-! ## A053872.P15151345010248478005

`p?[∑[comp[A089026(n+1)]]]`
-/

namespace A053872.P15151345010248478005
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089026 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A053872.P15151345010248478005

namespace A053872

/-- `p?[∑[comp[A089026(n+1)]]]` -/
def P15151345010248478005.Spec : Prop :=
  ∀ n, (P15151345010248478005.a n : ℤ) = A053872 (n + 1)

end A053872

/-! ## A053872.P2568961354335109710

`p?[∑[A072668(n+1)+1]]`
-/

namespace A053872.P2568961354335109710
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 (n + 1) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053872.P2568961354335109710

namespace A053872

/-- `p?[∑[A072668(n+1)+1]]` -/
def P2568961354335109710.Spec : Prop :=
  ∀ n, P2568961354335109710.a n = A053872 (n + 1)

end A053872

/-! ## A053872.P12148141499156639255

`p?[∑[A129131(2*n+1)]]`
-/

namespace A053872.P12148141499156639255
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129131 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053872.P12148141499156639255

namespace A053872

/-- `p?[∑[A129131(2*n+1)]]` -/
def P12148141499156639255.Spec : Prop :=
  ∀ n, P12148141499156639255.a n = A053872 (n + 1)

end A053872

/-! ## A053872.P3363954032794586405

`p?[A018252(n)+a(n-1)]` with `a(0)=0, a(1)=0`
-/

namespace A053872.P3363954032794586405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  A018252 n + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A053872.P3363954032794586405

namespace A053872

/-- `p?[A018252(n)+a(n-1)]` -/
def P3363954032794586405.Spec : Prop :=
  ∀ n, P3363954032794586405.a n = A053872 (n + 1)

end A053872

/-!
# A053873: Numbers n such that OEIS sequence A_n contains n.

The programs for A053873, there is no canonical definition to state claims against.
-/

/-! ## A053873.P3022509756805402728

`lt[0, A250221(n+1)]+1`
-/

namespace A053873.P3022509756805402728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250221 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A053873.P3022509756805402728

/-! ## A053873.P2580207471459101293

`lt[(-1)^n, A250221(A028310(n))]`
-/

namespace A053873.P2580207471459101293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250221 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A053873.P2580207471459101293

/-!
# A053874: Triangle T(n,k) = number of Boolean functions mapping {0,1}^n to {0,1}^n with image of size k (k = 0...2^n) under action of GL(n,2).

The programs for A053874, there is no canonical definition to state claims against.
-/

/-! ## A053874.P17078156558862964661

`A000030(gcd(A074398(n+1), A292781(n)))`
-/

namespace A053874.P17078156558862964661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000030 (Int.gcd (A074398 (n + 1)) (A292781 n))

end

end A053874.P17078156558862964661

/-! ## A053874.P3398332807822811765

`A183198(A033324(n+1)+A022166(n))`
-/

namespace A053874.P3398332807822811765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183198 (A033324 (n + 1) + A022166 n).toNat

end

end A053874.P3398332807822811765

/-! ## A053874.P184431834377661689

`gcd(A183198(A022166(n)), A204442(n+1))`
-/

namespace A053874.P184431834377661689
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A183198 (A022166 n).toNat) (A204442 (n + 1))

end

end A053874.P184431834377661689

/-! ## A053874.P1074093010156351394

`∑{p}[A061810(n+1)+A027298(n), A001222(#)]`
-/

namespace A053874.P1074093010156351394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061810 (n + 1) + A027298 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 p

end

end A053874.P1074093010156351394

/-! ## A053874.P9376504454278266801

`A001221(A157162(2*n+1)+A001248(n+1))`
-/

namespace A053874.P9376504454278266801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A157162 (2 * n + 1) + A001248 (n + 1)).toNat

end

end A053874.P9376504454278266801

/-!
# A053875: Number of elements of order 4 in GL(n,2).

The programs for A053875, there is no canonical definition to state claims against.
-/

/-! ## A053875.P11751632371143254208

`A053718(1+n)-A053722(n+1)`
-/

namespace A053875.P11751632371143254208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053718 (1 + n) - A053722 (n + 1)

end

end A053875.P11751632371143254208

/-! ## A053875.P15503396548160846270

`A053718(n+1)-(A346214(A133263(n))+A057427(n))`
-/

namespace A053875.P15503396548160846270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053718 (n + 1) - (A346214 (A133263 n).toNat + A057427 n)

end

end A053875.P15503396548160846270

/-! ## A053875.P5239407454248009956

`A053718(n+1)+A057428(n)-A346214(A133263(n))`
-/

namespace A053875.P5239407454248009956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053718 (n + 1) + (A057428 n - A346214 (A133263 n).toNat)

end

end A053875.P5239407454248009956

/-!
# A053876: Number of elements of order 6 in GL(n,2).

The programs for A053876, there is no canonical definition to state claims against.
-/

/-! ## A053876.P15681778973719684721

`A000142(n+4)*A127788(A389174(n))`
-/

namespace A053876.P15681778973719684721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (n + 4) * A127788 (A389174 n).toNat

end

end A053876.P15681778973719684721

/-!
# A053878: Difference between numerator and denominator of lowest terms fraction from division of a highly composite number (1) by its predecessor.

The programs for A053878, there is no canonical definition to state claims against.
-/

/-! ## A053878.P17538094284141540863

`A054483(n+2)-A054482(n+2)`
-/

namespace A053878.P17538094284141540863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054483 (n + 2) - A054482 (n + 2)

end

end A053878.P17538094284141540863

/-! ## A053878.P2641421448821253364

`(A002182(n+2)-A002182(n+1))/A054481(n+2)`
-/

namespace A053878.P2641421448821253364
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002182 (n + 2) - A002182 (n + 1) : ℚ) / (A054481 (n + 2) : ℚ)

end

end A053878.P2641421448821253364

/-! ## A053878.P18266778161638332408

`A262501(n+1)/A054481(n+2)`
-/

namespace A053878.P18266778161638332408
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A262501 (n + 1) : ℚ) / (A054481 (n + 2) : ℚ)

end

end A053878.P18266778161638332408

/-! ## A053878.P14465752234668466505

`Δ[A002182(n+1)]/A054481(n+2)`
-/

namespace A053878.P14465752234668466505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002182 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A054481 (n + 2) : ℚ)

end

end A053878.P14465752234668466505

/-! ## A053878.P9663529801353208752

`Δ[A135372(n+1)]/A054481(n+2)`
-/

namespace A053878.P9663529801353208752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135372 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A054481 (n + 2) : ℚ)

end

end A053878.P9663529801353208752

/-! ## A053878.P4782483641450339397

`Δ[sqrt(A046952(n+1))]/A054481(n+2)`
-/

namespace A053878.P4782483641450339397
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A046952 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) / (A054481 (n + 2) : ℝ)

end

end A053878.P4782483641450339397

/-! ## A053878.P2226946557974987579

`Δ[A025487(A306802(n+1))]/A054481(n+2)`
-/

namespace A053878.P2226946557974987579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (A306802 (n + 1)).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A054481 (n + 2) : ℚ)

end

end A053878.P2226946557974987579

/-! ## A053878.P3309143828010153740

`A262501(n+1)/gcd(A002182(n+1), A262501(n+1))`
-/

namespace A053878.P3309143828010153740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A262501 (n + 1) : ℚ) / (Int.gcd (A002182 (n + 1)) (A262501 (n + 1)) : ℚ)

end

end A053878.P3309143828010153740

/-! ## A053878.P11051518019138872926

`A014963(A124318(n+3))`
-/

namespace A053878.P11051518019138872926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A124318 (n + 3)).toNat

end

end A053878.P11051518019138872926

/-! ## A053878.P7567614993519808102

`A002533(A124182(A124182(A124182(n+1))))`
-/

namespace A053878.P7567614993519808102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002533 (A124182 (A124182 (A124182 (n + 1)).toNat).toNat).toNat

end

end A053878.P7567614993519808102

/-!
# A053879: a(n) = n^2 mod 7.

The programs for A053879, the canonical program `A053879.P11789573427963369252` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A053879 has offset 0).

The definition of A053879 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²%7` (program `A053879.P11789573427963369252`, by `A053879.P11789573427963369252.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A053879.P11789573427963369252

`n²%7`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A053879

/-- `n²%7` -/
def P11789573427963369252.Spec : Prop :=
  ∀ n, (P11789573427963369252.a n : ℤ) = A053879 n

theorem P11789573427963369252.correct : P11789573427963369252.Spec := by
  intro n
  simp only [A053879]

end A053879

/-!
# A053880: Numbers k such that k^2 contains only digits {1,2,4}.

The programs for A053880, there is no canonical definition to state claims against.
-/

/-! ## A053880.P4863914324922376176

`sqrt(A053881(n+1))`
-/

namespace A053880.P4863914324922376176
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A053881 (n + 1) : ℝ)

end

end A053880.P4863914324922376176

/-! ## A053880.P15103344990181403367

`root(A053881(n+1), A178815(n+1))`
-/

namespace A053880.P15103344990181403367
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053881 (n + 1) : ℝ) ^ (1 / (A178815 (n + 1) : ℝ))

end

end A053880.P15103344990181403367

/-! ## A053880.P4992077993634616633

`∩[A061677(n+1), A252495(n+1)]`
-/

namespace A053880.P4992077993634616633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061677 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252495 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053880.P4992077993634616633

/-!
# A053881: Squares composed of digits {1,2,4}.

The programs for A053881, there is no canonical definition to state claims against.
-/

/-! ## A053881.P3196559173796430850

`A053880(n+1)²`
-/

namespace A053881.P3196559173796430850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053880 (n + 1) ^ 2

end

end A053881.P3196559173796430850

/-! ## A053881.P1522395971757107886

`record[A053880(col(n)+1)^2]`
-/

namespace A053881.P1522395971757107886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053880 (SequenceMachineLib.triCol n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053881.P1522395971757107886

/-! ## A053881.P1511213230177220721

`A053880(n+1)^(A000007(n)+2)`
-/

namespace A053881.P1511213230177220721
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053880 (n + 1) : ℚ) ^ (A000007 n + 2 : ℤ)

end

end A053881.P1511213230177220721

/-! ## A053881.P7781318945557459239

`∩[A158082(n+1), A272884(n+1)]`
-/

namespace A053881.P7781318945557459239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158082 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272884 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053881.P7781318945557459239

/-! ## A053881.P14439724594728062819

`∩[A158082(n+1), A385351(n+1)]`
-/

namespace A053881.P14439724594728062819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158082 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385351 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A053881.P14439724594728062819

/-!
# A053882: Numbers k such that k^2 contains only digits {1,2,6}.

The programs for A053882, there is no canonical definition to state claims against.
-/

/-! ## A053882.P15508873540543738148

`sqrt(A053883(n+1))`
-/

namespace A053882.P15508873540543738148
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A053883 (n + 1) : ℝ)

end

end A053882.P15508873540543738148

/-! ## A053882.P11251298494135506900

`root(A053883(n+1), A040000(n))`
-/

namespace A053882.P11251298494135506900
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053883 (n + 1) : ℝ) ^ (1 / (A040000 n : ℝ))

end

end A053882.P11251298494135506900

/-! ## A053882.P7593032282303584676

`A053883(n+1)^(A053878(n+2)/2)`
-/

namespace A053882.P7593032282303584676
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053883 (n + 1) : ℝ) ^ ((A053878 (n + 2) : ℚ) / 2 : ℝ)

end

end A053882.P7593032282303584676

/-! ## A053882.P9784261259311159850

`root(A053883(n+1), A053868(gcd(n+1, n+2)))`
-/

namespace A053882.P9784261259311159850
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053883 (n + 1) : ℝ) ^ (1 / (A053868 (Nat.gcd (n + 1) (n + 2)) : ℝ))

end

end A053882.P9784261259311159850

/-! ## A053882.P395405375722093628

`root(A053883(n+1), A174354(A174354(n)))`
-/

namespace A053882.P395405375722093628
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053883 (n + 1) : ℝ) ^ (1 / (A174354 (A174354 n).toNat : ℝ))

end

end A053882.P395405375722093628

/-!
# A053883: Squares composed of digits {1,2,6}.

The programs for A053883, there is no canonical definition to state claims against.
-/

/-! ## A053883.P16681343076788499278

`A053882(n+1)²`
-/

namespace A053883.P16681343076788499278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053882 (n + 1) ^ 2

end

end A053883.P16681343076788499278

/-! ## A053883.P14498270327949521826

`A053882(n+1)^(A000007(n)+2)`
-/

namespace A053883.P14498270327949521826
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053882 (n + 1) : ℚ) ^ (A000007 n + 2 : ℤ)

end

end A053883.P14498270327949521826

/-! ## A053883.P9065505441655407591

`A053882(n+1)^A151963(2^val(n+1, 3))`
-/

namespace A053883.P9065505441655407591
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053882 (n + 1) : ℚ) ^ (A151963 (2 ^ SequenceMachineLib.valuation (n + 1) 3) : ℤ)

end

end A053883.P9065505441655407591

/-! ## A053883.P18083468217765005033

`A053882(n+1)^A151963(ceil(∏{e}[n+1, #+1]/2))`
-/

namespace A053883.P18083468217765005033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053882 (n + 1) : ℚ) ^ (A151963 ⌈((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℚ) / 2⌉.toNat : ℤ)

end

end A053883.P18083468217765005033

/-! ## A053883.P6139103688674895843

`A053882(n+1)^A020639(A008458(n))`
-/

namespace A053883.P6139103688674895843
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053882 (n + 1) : ℚ) ^ (A020639 (A008458 n).toNat : ℤ)

end

end A053883.P6139103688674895843

/-!
# A053884: Numbers k such that k^2 contains only digits {1,2,7}.

The programs for A053884, there is no canonical definition to state claims against.
-/

/-! ## A053884.P15327360608073113289

`sqrt(A053885(n+1))`
-/

namespace A053884.P15327360608073113289
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A053885 (n + 1) : ℝ)

end

end A053884.P15327360608073113289

/-!
# A053885: Squares composed of digits {1,2,7}.

The programs for A053885, there is no canonical definition to state claims against.
-/

/-! ## A053885.P10718007052854272723

`A053884(n+1)²`
-/

namespace A053885.P10718007052854272723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053884 (n + 1) ^ 2

end

end A053885.P10718007052854272723

/-!
# A053886: Numbers k such that k^2 contains only digits {1,2,8}.

The programs for A053886, there is no canonical definition to state claims against.
-/

/-! ## A053886.P15364499172655472234

`sqrt(A053887(n+1))`
-/

namespace A053886.P15364499172655472234
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A053887 (n + 1) : ℝ)

end

end A053886.P15364499172655472234

/-!
# A053887: Squares composed of digits {1,2,8}.

The programs for A053887, there is no canonical definition to state claims against.
-/

/-! ## A053887.P10265841934986321498

`A053886(n+1)²`
-/

namespace A053887.P10265841934986321498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053886 (n + 1) ^ 2

end

end A053887.P10265841934986321498

/-! ## A053887.P4054051680074781125

`A053886(n+1)^(A000007(n)+2)`
-/

namespace A053887.P4054051680074781125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053886 (n + 1) : ℚ) ^ (A000007 n + 2 : ℤ)

end

end A053887.P4054051680074781125

/-! ## A053887.P18035212095016128131

`A053886(A000027(n+1))*A053886(n+1)`
-/

namespace A053887.P18035212095016128131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053886 (A000027 (n + 1)).toNat * A053886 (n + 1)

end

end A053887.P18035212095016128131

/-!
# A053888: Numbers k such that k^2 contains only digits {1,2,9}.

The programs for A053888, there is no canonical definition to state claims against.
-/

/-! ## A053888.P7753928294622291889

`sqrt(A053889(n+1))`
-/

namespace A053888.P7753928294622291889
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A053889 (n + 1) : ℝ)

end

end A053888.P7753928294622291889

/-! ## A053888.P10837713607058686846

`root(A053889(n+1), A040000(n))`
-/

namespace A053888.P10837713607058686846
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053889 (n + 1) : ℝ) ^ (1 / (A040000 n : ℝ))

end

end A053888.P10837713607058686846

/-! ## A053888.P16427693717630148346

`root(A053889(n+1), A000007(n)+2)`
-/

namespace A053888.P16427693717630148346
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053889 (n + 1) : ℝ) ^ (1 / (A000007 n + 2 : ℝ))

end

end A053888.P16427693717630148346

/-! ## A053888.P7945778710560871670

`root(A053889(n+1), gcd(2, A000079(n)))`
-/

namespace A053888.P7945778710560871670
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053889 (n + 1) : ℝ) ^ (1 / (Int.gcd 2 (A000079 n) : ℝ))

end

end A053888.P7945778710560871670

/-! ## A053888.P1719648284888255575

`root(A053889(n+1), A014963(4*n+2)+1)`
-/

namespace A053888.P1719648284888255575
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053889 (n + 1) : ℝ) ^ (1 / (A014963 (4 * n + 2) + 1 : ℝ))

end

end A053888.P1719648284888255575

/-!
# A053889: Squares composed of digits {1,2,9}.

The programs for A053889, there is no canonical definition to state claims against.
-/

/-! ## A053889.P4482756768951766997

`A053888(n+1)²`
-/

namespace A053889.P4482756768951766997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053888 (n + 1) ^ 2

end

end A053889.P4482756768951766997

/-! ## A053889.P13467987935781523241

`A053888(n+1)^A020639(A008458(n))`
-/

namespace A053889.P13467987935781523241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053888 (n + 1) : ℚ) ^ (A020639 (A008458 n).toNat : ℤ)

end

end A053889.P13467987935781523241

/-! ## A053889.P14760277828754737940

`A053888(n+1)^A001227(A000040(n+1))`
-/

namespace A053889.P14760277828754737940
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053888 (n + 1) : ℚ) ^ (A001227 (A000040 (n + 1)).toNat : ℤ)

end

end A053889.P14760277828754737940

/-! ## A053889.P8812672816650619584

`A053888(n+1)^A001227(A007519(n+1))`
-/

namespace A053889.P8812672816650619584
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053888 (n + 1) : ℚ) ^ (A001227 (A007519 (n + 1)).toNat : ℤ)

end

end A053889.P8812672816650619584

/-! ## A053889.P2149436935686528669

`A053888(n+1)^A001227(A086361(n+1))`
-/

namespace A053889.P2149436935686528669
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053888 (n + 1) : ℚ) ^ (A001227 (A086361 (n + 1)).toNat : ℤ)

end

end A053889.P2149436935686528669

/-!
# A053890: Numbers k such that k^2 contains only digits {1,3,4}.

The programs for A053890, there is no canonical definition to state claims against.
-/

/-! ## A053890.P3873804738661409950

`sqrt(A053891(n+1))`
-/

namespace A053890.P3873804738661409950
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A053891 (n + 1) : ℝ)

end

end A053890.P3873804738661409950

/-! ## A053890.P15625369090387927790

`root(A053891(n+1), A040000(n))`
-/

namespace A053890.P15625369090387927790
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053891 (n + 1) : ℝ) ^ (1 / (A040000 n : ℝ))

end

end A053890.P15625369090387927790

/-! ## A053890.P7736285788231396056

`root(A053891(n+1), dr(A053848(n+1)))`
-/

namespace A053890.P7736285788231396056
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053891 (n + 1) : ℝ) ^ (1 / (SequenceMachineLib.digitalRoot (A053848 (n + 1)) : ℝ))

end

end A053890.P7736285788231396056

/-! ## A053890.P2772276188770059612

`root(A053891(n+1), 2%A053388(n+1))`
-/

namespace A053890.P2772276188770059612
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053891 (n + 1) : ℝ) ^ (1 / (Int.tmod 2 (A053388 (n + 1)) : ℝ))

end

end A053890.P2772276188770059612

/-! ## A053890.P5601548648468661447

`root(A053891(n+1), A174354(A174354(n)))`
-/

namespace A053890.P5601548648468661447
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053891 (n + 1) : ℝ) ^ (1 / (A174354 (A174354 n).toNat : ℝ))

end

end A053890.P5601548648468661447

/-!
# A053891: Squares composed of digits {1,3,4}.

The programs for A053891, there is no canonical definition to state claims against.
-/

/-! ## A053891.P14172235543986620849

`A053890(n+1)²`
-/

namespace A053891.P14172235543986620849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053890 (n + 1) ^ 2

end

end A053891.P14172235543986620849

/-! ## A053891.P5917720164137982990

`record[A053890(A000119(n))²]`
-/

namespace A053891.P5917720164137982990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053890 (A000119 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A053891.P5917720164137982990

/-! ## A053891.P16640097289157825236

`A053890(n+1)^dr(A040000(n))`
-/

namespace A053891.P16640097289157825236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053890 (n + 1) ^ SequenceMachineLib.digitalRoot (A040000 n)

end

end A053891.P16640097289157825236

/-! ## A053891.P14531451897492500976

`A053890(n+1)^dr(A053848(n+1))`
-/

namespace A053891.P14531451897492500976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053890 (n + 1) ^ SequenceMachineLib.digitalRoot (A053848 (n + 1))

end

end A053891.P14531451897492500976

/-! ## A053891.P5292399351236991468

`A053890(n+1)^A174354(2*(n+2))`
-/

namespace A053891.P5292399351236991468
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053890 (n + 1) : ℚ) ^ (A174354 (2 * (n + 2)) : ℤ)

end

end A053891.P5292399351236991468

/-!
# A053892: Numbers k such that k^2 contains only digits {1,3,6}.

The programs for A053892, there is no canonical definition to state claims against.
-/

/-! ## A053892.P9385885907366035820

`sqrt(A053893(n+1))`
-/

namespace A053892.P9385885907366035820
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A053893 (n + 1) : ℝ)

end

end A053892.P9385885907366035820

/-! ## A053892.P2470545370328662517

`root(A053893(n+1), A040001(2*n))`
-/

namespace A053892.P2470545370328662517
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053893 (n + 1) : ℝ) ^ (1 / (A040001 (2 * n) : ℝ))

end

end A053892.P2470545370328662517

/-!
# A053893: Squares composed of digits {1,3,6}.

The programs for A053893, there is no canonical definition to state claims against.
-/

/-! ## A053893.P15366539085917949530

`A053892(n+1)²`
-/

namespace A053893.P15366539085917949530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053892 (n + 1) ^ 2

end

end A053893.P15366539085917949530

/-! ## A053893.P6889520821343375007

`A053892(n+1)^(A000007(n)+2)`
-/

namespace A053893.P6889520821343375007
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053892 (n + 1) : ℚ) ^ (A000007 n + 2 : ℤ)

end

end A053893.P6889520821343375007

/-!
# A053894: Numbers k such that k^2 contains only digits {1,3,8}.

The programs for A053894, there is no canonical definition to state claims against.
-/

/-! ## A053894.P12894362736514595980

`sqrt(A053895(n+1))`
-/

namespace A053894.P12894362736514595980
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A053895 (n + 1) : ℝ)

end

end A053894.P12894362736514595980

/-!
# A053895: Squares composed of digits {1,3,8}.

The programs for A053895, there is no canonical definition to state claims against.
-/

/-! ## A053895.P5572546880293850350

`A053894(n+1)²`
-/

namespace A053895.P5572546880293850350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053894 (n + 1) ^ 2

end

end A053895.P5572546880293850350

/-!
# A053896: Numbers k such that k^2 contains only digits {1,4,5}.

The programs for A053896, there is no canonical definition to state claims against.
-/

/-! ## A053896.P1762984062613774447

`sqrt(A053897(n+1))`
-/

namespace A053896.P1762984062613774447
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A053897 (n + 1) : ℝ)

end

end A053896.P1762984062613774447

/-! ## A053896.P354122407836159301

`root(A053897(n+1), A040000(n))`
-/

namespace A053896.P354122407836159301
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053897 (n + 1) : ℝ) ^ (1 / (A040000 n : ℝ))

end

end A053896.P354122407836159301

/-! ## A053896.P13354593531038580541

`root(A053897(n+1), p?[A124766(n)])`
-/

namespace A053896.P13354593531038580541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124766 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053897 (n + 1) : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A053896.P13354593531038580541

/-! ## A053896.P17790467171345411376

`root(A053897(n+1), A036453(n+1))`
-/

namespace A053896.P17790467171345411376
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053897 (n + 1) : ℝ) ^ (1 / (A036453 (n + 1) : ℝ))

end

end A053896.P17790467171345411376

/-!
# A053897: Squares composed of digits {1,4,5}.

The programs for A053897, there is no canonical definition to state claims against.
-/

/-! ## A053897.P4329286700293465673

`A053896(n+1)²`
-/

namespace A053897.P4329286700293465673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053896 (n + 1) ^ 2

end

end A053897.P4329286700293465673

/-! ## A053897.P1837753386518173043

`A053896(A000027(n+1))^2`
-/

namespace A053897.P1837753386518173043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053896 (A000027 (n + 1)).toNat ^ 2

end

end A053897.P1837753386518173043

/-! ## A053897.P2023932066462055714

`A053896(n+1)^(A000007(n)+2)`
-/

namespace A053897.P2023932066462055714
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053896 (n + 1) : ℚ) ^ (A000007 n + 2 : ℤ)

end

end A053897.P2023932066462055714

/-! ## A053897.P5776433946095112229

`A053896(n+1)^dr(A053848(n+1))`
-/

namespace A053897.P5776433946095112229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053896 (n + 1) ^ SequenceMachineLib.digitalRoot (A053848 (n + 1))

end

end A053897.P5776433946095112229

/-! ## A053897.P14455739329788739348

`A053896(n+1)^A014963(A000079(n))`
-/

namespace A053897.P14455739329788739348
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053896 (n + 1) : ℚ) ^ (A014963 (A000079 n).toNat : ℤ)

end

end A053897.P14455739329788739348

/-!
# A053898: Numbers k such that k^2 contains only digits {1,4,7}.

The programs for A053898, there is no canonical definition to state claims against.
-/

/-! ## A053898.P11669994339619595040

`sqrt(A053899(n+1))`
-/

namespace A053898.P11669994339619595040
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A053899 (n + 1) : ℝ)

end

end A053898.P11669994339619595040

/-! ## A053898.P971449718620313364

`root(A053899(n+1), p?[A006464(n)])`
-/

namespace A053898.P971449718620313364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006464 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053899 (n + 1) : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A053898.P971449718620313364

/-! ## A053898.P7942590303525262666

`root(A053899(n+1), p?[A105551(n)])`
-/

namespace A053898.P7942590303525262666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105551 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053899 (n + 1) : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A053898.P7942590303525262666

/-! ## A053898.P2188141234731930019

`root(A053899(n+1), p?[A165190(n)])`
-/

namespace A053898.P2188141234731930019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165190 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053899 (n + 1) : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A053898.P2188141234731930019

/-! ## A053898.P9258886498232527252

`root(A053899(n+1), p?[A202053(n+1)])`
-/

namespace A053898.P9258886498232527252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202053 (n + 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A053899 (n + 1) : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A053898.P9258886498232527252

/-!
# A053899: Squares composed of digits {1,4,7}.

The programs for A053899, there is no canonical definition to state claims against.
-/

/-! ## A053899.P10750419267747382851

`A053898(n+1)²`
-/

namespace A053899.P10750419267747382851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053898 (n + 1) ^ 2

end

end A053899.P10750419267747382851

/-! ## A053899.P8812487451650783800

`A053898(n+1)^(A000007(n)+2)`
-/

namespace A053899.P8812487451650783800
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053898 (n + 1) : ℚ) ^ (A000007 n + 2 : ℤ)

end

end A053899.P8812487451650783800

/-! ## A053899.P3379324688918001682

`A053898(n+1)^A014963(A000079(n))`
-/

namespace A053899.P3379324688918001682
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053898 (n + 1) : ℚ) ^ (A014963 (A000079 n).toNat : ℤ)

end

end A053899.P3379324688918001682

/-! ## A053899.P3339832240011473123

`A053898(n+1)^A014963(A001316(n))`
-/

namespace A053899.P3339832240011473123
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053898 (n + 1) : ℚ) ^ (A014963 (A001316 n).toNat : ℤ)

end

end A053899.P3339832240011473123

/-! ## A053899.P12870057305956943444

`A053898(n+1)^A020639(A008458(n))`
-/

namespace A053899.P12870057305956943444
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053898 (n + 1) : ℚ) ^ (A020639 (A008458 n).toNat : ℤ)

end

end A053899.P12870057305956943444

