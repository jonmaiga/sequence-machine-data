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
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C039
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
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
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B008.C000
import Seq.B009.C000
import Seq.B010.C000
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
import Seq.Opaque.C012
import Seq.Opaque.C013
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
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A069403: a(n) = 2*Fibonacci(2*n+1) - 1.

The programs for A069403, the canonical program `A069403.P14733193405726380108` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069403 has offset 0).

The definition of A069403 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*A000045(2*n+1)-1` (program `A069403.P14733193405726380108`, by `A069403.P14733193405726380108.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A069403.P12995985100828454193

`ogf((1-x+x^2)/(1-4x+4x^2-x^3))`
-/

namespace A069403.P12995985100828454193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1] [1, -4, 4, -1] n

end

end A069403.P12995985100828454193

namespace A069403

/-- `ogf((1-x+x^2)/(1-4x+4x^2-x^3))` -/
def P12995985100828454193.Spec : Prop :=
  ∀ n, P12995985100828454193.a n = A069403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12995985100828454193.correct : P12995985100828454193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069403] [A069403.P12995985100828454193.a, A069403.P14733193405726380108.a] [A000045, A000045.P11838749114346432762.a]

end A069403

/-! ## A069403.P9469960685264620895

`3*a(n-1)-a(n-2)+1` with `a(0)=1, a(1)=3`
-/

namespace A069403.P9469960685264620895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  3 * a (n - 1) - a (n - 2) + 1

end

end A069403.P9469960685264620895

namespace A069403

/-- `3*a(n-1)-a(n-2)+1` -/
def P9469960685264620895.Spec : Prop :=
  ∀ n, P9469960685264620895.a n = A069403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9469960685264620895.correct : P9469960685264620895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069403] [A069403.P9469960685264620895.a, A069403.P14733193405726380108.a] [A000045, A000045.P11838749114346432762.a]

end A069403

/-! ## A069403.P2022651199511081233

`1+2*A027941(n)`
-/

namespace A069403.P2022651199511081233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A027941 n

end

end A069403.P2022651199511081233

namespace A069403

/-- `1+2*A027941(n)` -/
def P2022651199511081233.Spec : Prop :=
  ∀ n, P2022651199511081233.a n = A069403 n

/-- Found by the tactic `unfold_references`. -/
theorem P2022651199511081233.correct : P2022651199511081233.Spec := by
  intro n
  simp only [A069403, Nat.add_sub_cancel, A069403.P2022651199511081233.a, A069403.P14733193405726380108.a, A000045, A000045.P11838749114346432762.a, A027941, A027941.P8226647174057246379.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069403

/-! ## A069403.P14733193405726380108

`2*A000045(2*n+1)-1`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A069403

/-- `2*A000045(2*n+1)-1` -/
def P14733193405726380108.Spec : Prop :=
  ∀ n, P14733193405726380108.a n = A069403 n

theorem P14733193405726380108.correct : P14733193405726380108.Spec := by
  intro n
  simp only [A069403]

end A069403

/-! ## A069403.P4122809750898455963

`∑[ogf((1-x+x^2)/(1-3x+x^2))]`
-/

namespace A069403.P4122809750898455963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1] [1, -3, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A069403.P4122809750898455963

namespace A069403

/-- `∑[ogf((1-x+x^2)/(1-3x+x^2))]` -/
def P4122809750898455963.Spec : Prop :=
  ∀ n, P4122809750898455963.a n = A069403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4122809750898455963.correct : P4122809750898455963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069403] [A069403.P4122809750898455963.f1, A069403.P4122809750898455963.a, A069403.P14733193405726380108.a] [A000045, A000045.P11838749114346432762.a]

end A069403

/-! ## A069403.P13493312152171781408

`or(1, ceil(ϕ²*a(n-1)))` with `a(0)=1`
-/

namespace A069403.P13493312152171781408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor 1 ⌈Real.goldenRatio ^ 2 * (a (n - 1) : ℝ)⌉

end

end A069403.P13493312152171781408

namespace A069403

/-- `or(1, ceil(ϕ²*a(n-1)))` -/
def P13493312152171781408.Spec : Prop :=
  ∀ n, P13493312152171781408.a n = A069403 n

end A069403

/-! ## A069403.P5056795751440364606

`∑[ceil(ϕ²*a(n-1))]` with `a(0)=1, a(1)=2`
-/

namespace A069403.P5056795751440364606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  ⌈Real.goldenRatio ^ 2 * (f1 (n - 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A069403.P5056795751440364606

namespace A069403

/-- `∑[ceil(ϕ²*a(n-1))]` -/
def P5056795751440364606.Spec : Prop :=
  ∀ n, P5056795751440364606.a n = A069403 n

end A069403

/-! ## A069403.P934412905508581338

`∑[ceil(a(n-1)/(2-ϕ))]` with `a(0)=1, a(1)=2`
-/

namespace A069403.P934412905508581338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  ⌈(f1 (n - 1) : ℝ) / (2 - Real.goldenRatio)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A069403.P934412905508581338

namespace A069403

/-- `∑[ceil(a(n-1)/(2-ϕ))]` -/
def P934412905508581338.Spec : Prop :=
  ∀ n, P934412905508581338.a n = A069403 n

end A069403

/-! ## A069403.P7335017590287243106

`record[a(n-2)-(a(n-1)+1)]` with `a(0)=1, a(1)=1`
-/

namespace A069403.P7335017590287243106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) - (f1 (n - 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069403.P7335017590287243106

namespace A069403

/-- `record[a(n-2)-(a(n-1)+1)]` -/
def P7335017590287243106.Spec : Prop :=
  ∀ n, P7335017590287243106.a n = A069403 n

end A069403

/-! ## A069403.P7822204812658594464

`record[a(n-2)-1-a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A069403.P7822204812658594464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) - 1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069403.P7822204812658594464

namespace A069403

/-- `record[a(n-2)-1-a(n-1)]` -/
def P7822204812658594464.Spec : Prop :=
  ∀ n, P7822204812658594464.a n = A069403 n

end A069403

/-! ## A069403.P4911706290922416047

`3*a(n-1)+1-a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A069403.P4911706290922416047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  3 * a (n - 1) + 1 - a (n - 2)

end

end A069403.P4911706290922416047

namespace A069403

/-- `3*a(n-1)+1-a(n-2)` -/
def P4911706290922416047.Spec : Prop :=
  ∀ n, P4911706290922416047.a n = A069403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4911706290922416047.correct : P4911706290922416047.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069403] [A069403.P4911706290922416047.a, A069403.P14733193405726380108.a] [A000045, A000045.P11838749114346432762.a]

end A069403

/-! ## A069403.P10019794711176247619

`1-(a(n-2)-3*a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A069403.P10019794711176247619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  1 - (a (n - 2) - 3 * a (n - 1))

end

end A069403.P10019794711176247619

namespace A069403

/-- `1-(a(n-2)-3*a(n-1))` -/
def P10019794711176247619.Spec : Prop :=
  ∀ n, P10019794711176247619.a n = A069403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10019794711176247619.correct : P10019794711176247619.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069403] [A069403.P10019794711176247619.a, A069403.P14733193405726380108.a] [A000045, A000045.P11838749114346432762.a]

end A069403

/-! ## A069403.P14075979138193812414

`a(n-1)+1+a(n-1)+a(n-1)-a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A069403.P14075979138193812414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + 1 + (a (n - 1) + (a (n - 1) - a (n - 2)))

end

end A069403.P14075979138193812414

namespace A069403

/-- `a(n-1)+1+a(n-1)+a(n-1)-a(n-2)` -/
def P14075979138193812414.Spec : Prop :=
  ∀ n, P14075979138193812414.a n = A069403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14075979138193812414.correct : P14075979138193812414.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069403] [A069403.P14075979138193812414.a, A069403.P14733193405726380108.a] [A000045, A000045.P11838749114346432762.a]

end A069403

/-! ## A069403.P15096751964416429243

`1-(a(n-2)-a(n-1)-a(n-1)-a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A069403.P15096751964416429243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  1 - (a (n - 2) - a (n - 1) - a (n - 1) - a (n - 1))

end

end A069403.P15096751964416429243

namespace A069403

/-- `1-(a(n-2)-a(n-1)-a(n-1)-a(n-1))` -/
def P15096751964416429243.Spec : Prop :=
  ∀ n, P15096751964416429243.a n = A069403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15096751964416429243.correct : P15096751964416429243.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069403] [A069403.P15096751964416429243.a, A069403.P14733193405726380108.a] [A000045, A000045.P11838749114346432762.a]

end A069403

/-! ## A069403.P12365742762066991555

`Δ[A141752(n)]`
-/

namespace A069403.P12365742762066991555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141752 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069403.P12365742762066991555

namespace A069403

/-- `Δ[A141752(n)]` -/
def P12365742762066991555.Spec : Prop :=
  ∀ n, P12365742762066991555.a n = A069403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12365742762066991555.correct : P12365742762066991555.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069403] [A069403.P12365742762066991555.f1, A069403.P12365742762066991555.a, A069403.P14733193405726380108.a] [A000045, A000045.P11838749114346432762.a, A141752, A141752.P6112027645984727575.a]

end A069403

/-! ## A069403.P7508536548486935925

`A001595(2*n)`
-/

namespace A069403.P7508536548486935925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 (2 * n)

end

end A069403.P7508536548486935925

namespace A069403

/-- `A001595(2*n)` -/
def P7508536548486935925.Spec : Prop :=
  ∀ n, P7508536548486935925.a n = A069403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7508536548486935925.correct : P7508536548486935925.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069403] [A069403.P7508536548486935925.a, A069403.P14733193405726380108.a] [A000045, A000045.P11838749114346432762.a, A001595, A001595.P7415644279485961533.a]

end A069403

/-! ## A069403.P4652809282346611788

`A062114(Δ[n²])`
-/

namespace A069403.P4652809282346611788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062114 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A069403.P4652809282346611788

namespace A069403

/-- `A062114(Δ[n²])` -/
def P4652809282346611788.Spec : Prop :=
  ∀ n, P4652809282346611788.a n = A069403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4652809282346611788.correct : P4652809282346611788.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069403] [A069403.P4652809282346611788.f1, A069403.P4652809282346611788.a, A069403.P14733193405726380108.a] [A000045, A000045.P11838749114346432762.a, A062114, A062114.P6297935527570528798.a]

end A069403

/-! ## A069403.P13051021262871770396

`∑[A111282(n+1)]`
-/

namespace A069403.P13051021262871770396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111282 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A069403.P13051021262871770396

namespace A069403

/-- `∑[A111282(n+1)]` -/
def P13051021262871770396.Spec : Prop :=
  ∀ n, P13051021262871770396.a n = A069403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13051021262871770396.correct : P13051021262871770396.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069403] [A069403.P13051021262871770396.f1, A069403.P13051021262871770396.a, A069403.P14733193405726380108.a] [A000045, A000045.P11838749114346432762.a, A111282, A111282.P8020910357550751149.a]

end A069403

/-! ## A069403.P325809622943753344

`∑[A055389(2*n)]`
-/

namespace A069403.P325809622943753344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055389 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A069403.P325809622943753344

namespace A069403

/-- `∑[A055389(2*n)]` -/
def P325809622943753344.Spec : Prop :=
  ∀ n, P325809622943753344.a n = A069403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P325809622943753344.correct : P325809622943753344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069403] [A069403.P325809622943753344.f1, A069403.P325809622943753344.a, A069403.P14733193405726380108.a] [A000045, A000045.P11838749114346432762.a, A055389, A055389.P6564026117531553464.a]

end A069403

/-! ## A069403.P5749970176227237751

`record[A128587(n+1)]`
-/

namespace A069403.P5749970176227237751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128587 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069403.P5749970176227237751

namespace A069403

/-- `record[A128587(n+1)]` -/
def P5749970176227237751.Spec : Prop :=
  ∀ n, P5749970176227237751.a n = A069403 n

end A069403

/-!
# A069404: Half the number of n X 4 binary arrays with a path of adjacent 1's and a path of adjacent 0's from top row to bottom row.

The programs for A069404, there is no canonical definition to state claims against.
-/

/-! ## A069404.P15808209426855713300

`(A069379(n+1)-A069424(n+1))/2`
-/

namespace A069404.P15808209426855713300
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069379 (n + 1) - A069424 (n + 1) : ℚ) / 2

end

end A069404.P15808209426855713300

/-!
# A069405: Half the number of n X 5 binary arrays with a path of adjacent 1's and a path of adjacent 0's from top row to bottom row.

The programs for A069405, there is no canonical definition to state claims against.
-/

/-! ## A069405.P10192771421274854271

`(A069380(n+1)-A069425(n+1))/2`
-/

namespace A069405.P10192771421274854271
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069380 (n + 1) - A069425 (n + 1) : ℚ) / 2

end

end A069405.P10192771421274854271

/-! ## A069405.P10400490798035514651

`(A359576(A000124(n+5)-5)-A069425(n+1))/2`
-/

namespace A069405.P10400490798035514651
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A359576 (A000124 (n + 5) - 5).toNat - A069425 (n + 1) : ℚ) / 2

end

end A069405.P10400490798035514651

/-!
# A069406: Half the number of n X 6 binary arrays with a path of adjacent 1's and a path of adjacent 0's from top row to bottom row.

The programs for A069406, there is no canonical definition to state claims against.
-/

/-! ## A069406.P5790958932022547604

`(A069381(n+1)-A069426(n+1))/2`
-/

namespace A069406.P5790958932022547604
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069381 (n + 1) - A069426 (n + 1) : ℚ) / 2

end

end A069406.P5790958932022547604

/-!
# A069407: Half the number of n X 7 binary arrays with a path of adjacent 1's and a path of adjacent 0's from top row to bottom row.

The programs for A069407, there is no canonical definition to state claims against.
-/

/-! ## A069407.P3615830838024397845

`(A069382(n+1)-A069427(n+1))/2`
-/

namespace A069407.P3615830838024397845
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069382 (n + 1) - A069427 (n + 1) : ℚ) / 2

end

end A069407.P3615830838024397845

/-!
# A069417: Number of 3 X n binary arrays with a path of adjacent 1's and no path of adjacent 0's from top row to bottom row.

The programs for A069417, the canonical program `A069417.P18000622858781628013` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069417 has offset 1).

The definition of A069417 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069417.P18000622858781628013

`ogf((1+2x)/(1-13x+48x^2-40x^3+8x^4))`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A069417

/-- `ogf((1+2x)/(1-13x+48x^2-40x^3+8x^4))` -/
def P18000622858781628013.Spec : Prop :=
  ∀ n, P18000622858781628013.a n = A069417 (n + 1)

theorem P18000622858781628013.correct : P18000622858781628013.Spec := by
  intro n
  simp only [A069417, Nat.add_sub_cancel]

end A069417

/-! ## A069417.P12511793630070403258

`A186446(n+1)-2*A069429(n+1)`
-/

namespace A069417.P12511793630070403258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186446 (n + 1) - 2 * A069429 (n + 1)

end

end A069417.P12511793630070403258

namespace A069417

/-- `A186446(n+1)-2*A069429(n+1)` -/
def P12511793630070403258.Spec : Prop :=
  ∀ n, P12511793630070403258.a n = A069417 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P12511793630070403258.correct : P12511793630070403258.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A069417, Nat.add_sub_cancel, A069417.P12511793630070403258.a, A069417.P18000622858781628013.a, A069429, A069429.P3153427674443216276.a, A186446, A186446.P8770449267148380804.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2] [1, -13, 48, -40, 8] [1] [1, -13, 48, -40, 8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -7, 2] [1, -6, 4] [1, -13, 48, -40, 8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [3, -2] [1, -6, 4] [1, -7, 2] [1, -13, 48, -40, 8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A069417

/-!
# A069423: Number of n X 3 binary arrays with a path of adjacent 1's and no path of adjacent 0's from top row to bottom row.

The programs for A069423, the canonical program `A069423.P12813101597163158030` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069423 has offset 1).

The definition of A069423 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069423.P12813101597163158030

`A069378(n+1)-2*A069403(n+1)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A069423

/-- `A069378(n+1)-2*A069403(n+1)` -/
def P12813101597163158030.Spec : Prop :=
  ∀ n, P12813101597163158030.a n = A069423 (n + 1)

theorem P12813101597163158030.correct : P12813101597163158030.Spec := by
  intro n
  simp only [A069423, Nat.add_sub_cancel]

end A069423

/-! ## A069423.P12138608015153043490

`ogf((1+8x-21x^2+5x^3+18x^4-23x^5+10x^6-2x^7)/(1-11x+41x^2-64x^3+35x^4+13x^5-25x^6+12x^7-2x^8))`
-/

namespace A069423.P12138608015153043490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8, -21, 5, 18, -23, 10, -2] [1, -11, 41, -64, 35, 13, -25, 12, -2] n

end

end A069423.P12138608015153043490

namespace A069423

/-- `ogf((1+8x-21x^2+5x^3+18x^4-23x^5+10x^6-2x^7)/(1-11x+41x^2-64x^3+35x^4+13x^5-25x^6+12x^7-2x^8))` -/
def P12138608015153043490.Spec : Prop :=
  ∀ n, P12138608015153043490.a n = A069423 (n + 1)

end A069423

/-!
# A069424: Number of n X 4 binary arrays with a path of adjacent 1's and no path of adjacent 0's from top row to bottom row.

The programs for A069424, there is no canonical definition to state claims against.
-/

/-! ## A069424.P11071814041769210440

`A069379(n+1)-2*A069404(n+1)`
-/

namespace A069424.P11071814041769210440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069379 (n + 1) - 2 * A069404 (n + 1)

end

end A069424.P11071814041769210440

/-! ## A069424.P7214849795929641229

`A359576(A141214(n+1))-2*A069404(n+1)`
-/

namespace A069424.P7214849795929641229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359576 (A141214 (n + 1)).toNat - 2 * A069404 (n + 1)

end

end A069424.P7214849795929641229

/-! ## A069424.P2298190777936409041

`A359576(eq[3, A193592(n)])-2*A069404(n+1)`
-/

namespace A069424.P2298190777936409041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359576 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) - 2 * A069404 (n + 1)

end

end A069424.P2298190777936409041

/-!
# A069425: Number of n X 5 binary arrays with a path of adjacent 1's and no path of adjacent 0's from top row to bottom row.

The programs for A069425, there is no canonical definition to state claims against.
-/

/-! ## A069425.P3840639785840152378

`A069380(n+1)-2*A069405(n+1)`
-/

namespace A069425.P3840639785840152378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069380 (n + 1) - 2 * A069405 (n + 1)

end

end A069425.P3840639785840152378

/-! ## A069425.P9702676636386760798

`A359576(A000124(n+5)-5)-2*A069405(n+1)`
-/

namespace A069425.P9702676636386760798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359576 (A000124 (n + 5) - 5).toNat - 2 * A069405 (n + 1)

end

end A069425.P9702676636386760798

/-!
# A069426: Number of n X 6 binary arrays with a path of adjacent 1's and no path of adjacent 0's from top row to bottom row.

The programs for A069426, there is no canonical definition to state claims against.
-/

/-! ## A069426.P5621639850617580913

`A069381(n+1)-2*A069406(n+1)`
-/

namespace A069426.P5621639850617580913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069381 (n + 1) - 2 * A069406 (n + 1)

end

end A069426.P5621639850617580913

/-!
# A069427: Number of n X 7 binary arrays with a path of adjacent 1's and no path of adjacent 0's from top row to bottom row.

The programs for A069427, there is no canonical definition to state claims against.
-/

/-! ## A069427.P5065673245203260570

`A069382(n+1)-2*A069407(n+1)`
-/

namespace A069427.P5065673245203260570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069382 (n + 1) - 2 * A069407 (n + 1)

end

end A069427.P5065673245203260570

/-!
# A069429: Half the number of 3 X n binary arrays with no path of adjacent 1's or adjacent 0's from top row to bottom row.

The programs for A069429, the canonical program `A069429.P3153427674443216276` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069429 has offset 1).

The definition of A069429 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069429.P6108181977743523963

`2^n*A000045(2*(n+1)+2)`
-/

namespace A069429.P6108181977743523963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A000045 (2 * (n + 1) + 2)

end

end A069429.P6108181977743523963

namespace A069429

/-- `2^n*A000045(2*(n+1)+2)` -/
def P6108181977743523963.Spec : Prop :=
  ∀ n, P6108181977743523963.a n = A069429 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6108181977743523963.correct : P6108181977743523963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069429] [A069429.P6108181977743523963.a, A069429.P3153427674443216276.a] [A000045, A000045.P11838749114346432762.a]

end A069429

/-! ## A069429.P11282281024164806613

`A084326(n+2)/2`
-/

namespace A069429.P11282281024164806613
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084326 (n + 2) : ℚ) / 2

end

end A069429.P11282281024164806613

namespace A069429

/-- `A084326(n+2)/2` -/
def P11282281024164806613.Spec : Prop :=
  ∀ n, P11282281024164806613.a n = (A069429 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11282281024164806613.correct : P11282281024164806613.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A069429, Nat.add_sub_cancel, A069429.P11282281024164806613.a, A069429.P3153427674443216276.a, A084326, A084326.P16392447023451147105.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [3, -2] [1, -6, 4] [1] [1, -6, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A069429

/-! ## A069429.P3153427674443216276

`ogf((3-2x)/(1-6x+4x^2))`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A069429

/-- `ogf((3-2x)/(1-6x+4x^2))` -/
def P3153427674443216276.Spec : Prop :=
  ∀ n, P3153427674443216276.a n = A069429 (n + 1)

theorem P3153427674443216276.correct : P3153427674443216276.Spec := by
  intro n
  simp only [A069429, Nat.add_sub_cancel]

end A069429

/-! ## A069429.P2611376216349263759

`3*A084326(n+1)-2*A084326(n)`
-/

namespace A069429.P2611376216349263759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A084326 (n + 1) - 2 * A084326 n

end

end A069429.P2611376216349263759

namespace A069429

/-- `3*A084326(n+1)-2*A084326(n)` -/
def P2611376216349263759.Spec : Prop :=
  ∀ n, P2611376216349263759.a n = A069429 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P2611376216349263759.correct : P2611376216349263759.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A069429, Nat.add_sub_cancel, A069429.P2611376216349263759.a, A069429.P3153427674443216276.a, A084326, A084326.P16392447023451147105.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [3, -2] [1, -6, 4] [1] [1, -6, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A069429

/-! ## A069429.P16505284455355015762

`ceil((sqrt(5)+3)*a(n-1))` with `a(0)=3`
-/

namespace A069429.P16505284455355015762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  ⌈(Real.sqrt (5 : ℝ) + 3) * (a (n - 1) : ℝ)⌉

end

end A069429.P16505284455355015762

namespace A069429

/-- `ceil((sqrt(5)+3)*a(n-1))` -/
def P16505284455355015762.Spec : Prop :=
  ∀ n, P16505284455355015762.a n = A069429 (n + 1)

end A069429

/-! ## A069429.P13776649869044745119

`round((sqrt(5)+3)*a(n-1))` with `a(0)=3`
-/

namespace A069429.P13776649869044745119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  SequenceMachineLib.roundAway ((Real.sqrt (5 : ℝ) + 3) * (a (n - 1) : ℝ))

end

end A069429.P13776649869044745119

namespace A069429

/-- `round((sqrt(5)+3)*a(n-1))` -/
def P13776649869044745119.Spec : Prop :=
  ∀ n, P13776649869044745119.a n = A069429 (n + 1)

end A069429

/-! ## A069429.P12443515557391413095

`ceil(2*ϕ²*a(n-1))` with `a(0)=3`
-/

namespace A069429.P12443515557391413095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  ⌈2 * (Real.goldenRatio ^ 2 * (a (n - 1) : ℝ))⌉

end

end A069429.P12443515557391413095

namespace A069429

/-- `ceil(2*ϕ²*a(n-1))` -/
def P12443515557391413095.Spec : Prop :=
  ∀ n, P12443515557391413095.a n = A069429 (n + 1)

end A069429

/-! ## A069429.P14742494826360493025

`round(2*ϕ²*a(n-1))` with `a(0)=3`
-/

namespace A069429.P14742494826360493025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  SequenceMachineLib.roundAway (2 * (Real.goldenRatio ^ 2 * (a (n - 1) : ℝ)))

end

end A069429.P14742494826360493025

namespace A069429

/-- `round(2*ϕ²*a(n-1))` -/
def P14742494826360493025.Spec : Prop :=
  ∀ n, P14742494826360493025.a n = A069429 (n + 1)

end A069429

/-! ## A069429.P2487605236793001223

`Δ[2*floor(ϕ²*a(n-1))]` with `a(0)=1`
-/

namespace A069429.P2487605236793001223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * ⌊Real.goldenRatio ^ 2 * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069429.P2487605236793001223

namespace A069429

/-- `Δ[2*floor(ϕ²*a(n-1))]` -/
def P2487605236793001223.Spec : Prop :=
  ∀ n, P2487605236793001223.a n = A069429 (n + 1)

end A069429

/-! ## A069429.P11535454135975661394

`6*a(n-1)-4*a(n-2)` with `a(0)=3, a(1)=16`
-/

namespace A069429.P11535454135975661394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 16] fun n a =>
  6 * a (n - 1) - 4 * a (n - 2)

end

end A069429.P11535454135975661394

namespace A069429

/-- `6*a(n-1)-4*a(n-2)` -/
def P11535454135975661394.Spec : Prop :=
  ∀ n, P11535454135975661394.a n = A069429 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11535454135975661394.correct : P11535454135975661394.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A069429, Nat.add_sub_cancel, A069429.P11535454135975661394.a, A069429.P3153427674443216276.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A069429

/-! ## A069429.P4795850182816439090

`Δ[A082761(n)]`
-/

namespace A069429.P4795850182816439090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082761 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069429.P4795850182816439090

namespace A069429

/-- `Δ[A082761(n)]` -/
def P4795850182816439090.Spec : Prop :=
  ∀ n, P4795850182816439090.a n = A069429 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P4795850182816439090.correct : P4795850182816439090.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A069429, Nat.add_sub_cancel, A069429.P4795850182816439090.f1, A069429.P4795850182816439090.a, A069429.P3153427674443216276.a, A082761, A082761.P12374787569396649815.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [3, -2] [1, -6, 4] [1] [1, -6, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A069429

/-! ## A069429.P18103267103342106344

`A337129(∑[n+2])`
-/

namespace A069429.P18103267103342106344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337129 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A069429.P18103267103342106344

namespace A069429

/-- `A337129(∑[n+2])` -/
def P18103267103342106344.Spec : Prop :=
  ∀ n, P18103267103342106344.a n = A069429 (n + 1)

end A069429

/-! ## A069429.P7872942074619650778

`Δ[A099603(2*n)]`
-/

namespace A069429.P7872942074619650778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099603 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069429.P7872942074619650778

namespace A069429

/-- `Δ[A099603(2*n)]` -/
def P7872942074619650778.Spec : Prop :=
  ∀ n, P7872942074619650778.a n = A069429 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7872942074619650778.correct : P7872942074619650778.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069429] [A069429.P7872942074619650778.f1, A069429.P7872942074619650778.a, A069429.P3153427674443216276.a] [A099603, A099603.P14264822919074225184.a]

end A069429

/-! ## A069429.P5961946305158854096

`Δ[A080878(Δ[n²])]`
-/

namespace A069429.P5961946305158854096
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080878 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069429.P5961946305158854096

namespace A069429

/-- `Δ[A080878(Δ[n²])]` -/
def P5961946305158854096.Spec : Prop :=
  ∀ n, P5961946305158854096.a n = A069429 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5961946305158854096.correct : P5961946305158854096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069429] [A069429.P5961946305158854096.f2, A069429.P5961946305158854096.f1, A069429.P5961946305158854096.a, A069429.P3153427674443216276.a] [A080878, A080878.P2200094174464789267.a]

end A069429

/-! ## A069429.P6928325502298523487

`2^n*A001906(n+2)`
-/

namespace A069429.P6928325502298523487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A001906 (n + 2)

end

end A069429.P6928325502298523487

namespace A069429

/-- `2^n*A001906(n+2)` -/
def P6928325502298523487.Spec : Prop :=
  ∀ n, P6928325502298523487.a n = A069429 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6928325502298523487.correct : P6928325502298523487.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069429] [A069429.P6928325502298523487.a, A069429.P3153427674443216276.a] [A001906, A001906.P15149022156944616941.a]

end A069429

/-! ## A069429.P7850733248992440460

`2^n*A088305(n+2)`
-/

namespace A069429.P7850733248992440460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A088305 (n + 2)

end

end A069429.P7850733248992440460

namespace A069429

/-- `2^n*A088305(n+2)` -/
def P7850733248992440460.Spec : Prop :=
  ∀ n, P7850733248992440460.a n = A069429 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7850733248992440460.correct : P7850733248992440460.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069429] [A069429.P7850733248992440460.a, A069429.P3153427674443216276.a] [A088305, A088305.P15158109030213123408.a]

end A069429

/-! ## A069429.P13691282648319909638

`2^n*A020701(2*n)`
-/

namespace A069429.P13691282648319909638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A020701 (2 * n)

end

end A069429.P13691282648319909638

namespace A069429

/-- `2^n*A020701(2*n)` -/
def P13691282648319909638.Spec : Prop :=
  ∀ n, P13691282648319909638.a n = A069429 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13691282648319909638.correct : P13691282648319909638.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069429] [A069429.P13691282648319909638.a, A069429.P3153427674443216276.a] [A020701, A020701.P3023773977330208485.a]

end A069429

/-! ## A069429.P12082492200635724892

`2^(n-1)*A025169(n+1)`
-/

namespace A069429.P12082492200635724892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A025169 (n + 1) : ℚ)

end

end A069429.P12082492200635724892

namespace A069429

/-- `2^(n-1)*A025169(n+1)` -/
def P12082492200635724892.Spec : Prop :=
  ∀ n, P12082492200635724892.a n = (A069429 (n + 1) : ℚ)

end A069429

/-! ## A069429.P3718173107305169797

`2^(n-1)*A111282(n+3)`
-/

namespace A069429.P3718173107305169797
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A111282 (n + 3) : ℚ)

end

end A069429.P3718173107305169797

namespace A069429

/-- `2^(n-1)*A111282(n+3)` -/
def P3718173107305169797.Spec : Prop :=
  ∀ n, P3718173107305169797.a n = (A069429 (n + 1) : ℚ)

end A069429

/-! ## A069429.P18279763456275126079

`∑{#}[n+1, C(n+1, #)*A110679(#)]`
-/

namespace A069429.P18279763456275126079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A110679 k

end

end A069429.P18279763456275126079

namespace A069429

/-- `∑{#}[n+1, C(n+1, #)*A110679(#)]` -/
def P18279763456275126079.Spec : Prop :=
  ∀ n, P18279763456275126079.a n = A069429 (n + 1)

end A069429

/-!
# A069430: Half the number of 4 X n binary arrays with no path of adjacent 1's or adjacent 0's from top row to bottom row.

The programs for A069430, there is no canonical definition to state claims against.
-/

/-! ## A069430.P5776216599033294163

`ogf((7-45x+88x^2-40x^3-8x^4)/(1-19x+98x^2-180x^3+80x^4+16x^5))`
-/

namespace A069430.P5776216599033294163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -45, 88, -40, -8] [1, -19, 98, -180, 80, 16] n

end

end A069430.P5776216599033294163

/-!
# A069440: Half the number of n X 2 binary arrays with no path of adjacent 1's or adjacent 0's from top row to bottom row.

The programs for A069440, the canonical program `A069440.P8022658432027792083` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069440 has offset 1).

The definition of A069440 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069440.P5525399482816595176

`ogf((2x+2x^2+2x^3)/(1-7x+13x^2-3x^3-4x^4))`
-/

namespace A069440.P5525399482816595176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 2, 2] [1, -7, 13, -3, -4] n

end

end A069440.P5525399482816595176

namespace A069440

/-- `ogf((2x+2x^2+2x^3)/(1-7x+13x^2-3x^3-4x^4))` -/
def P5525399482816595176.Spec : Prop :=
  ∀ n, P5525399482816595176.a n = A069440 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5525399482816595176.correct : P5525399482816595176.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A069440, Nat.add_sub_cancel, A069440.P5525399482816595176.a, A069440.P8022658432027792083.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A069440

/-! ## A069440.P8022658432027792083

`7*a(n-1)-13*a(n-2)+3*a(n-3)+4*a(n-4)` with `a(0)=0, a(1)=2, a(2)=16, a(3)=88`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A069440

/-- `7*a(n-1)-13*a(n-2)+3*a(n-3)+4*a(n-4)` -/
def P8022658432027792083.Spec : Prop :=
  ∀ n, P8022658432027792083.a n = A069440 (n + 1)

theorem P8022658432027792083.correct : P8022658432027792083.Spec := by
  intro n
  simp only [A069440, Nat.add_sub_cancel]

end A069440

/-! ## A069440.P16993237184470761870

`2^(2*(n+1)-1)-A001333(n+2)+1`
-/

namespace A069440.P16993237184470761870
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((2 * (n + 1) : ℤ) - 1 : ℤ) - (A001333 (n + 2) : ℚ) + 1

end

end A069440.P16993237184470761870

namespace A069440

/-- `2^(2*(n+1)-1)-A001333(n+2)+1` -/
def P16993237184470761870.Spec : Prop :=
  ∀ n, P16993237184470761870.a n = (A069440 (n + 1) : ℚ)

end A069440

/-! ## A069440.P17410071253036165643

`A092440(n)-A106514(n)`
-/

namespace A069440.P17410071253036165643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092440 n - A106514 n

end

end A069440.P17410071253036165643

namespace A069440

/-- `A092440(n)-A106514(n)` -/
def P17410071253036165643.Spec : Prop :=
  ∀ n, P17410071253036165643.a n = A069440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17410071253036165643.correct : P17410071253036165643.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069440] [A069440.P17410071253036165643.a, A069440.P8022658432027792083.a] [A092440, A092440.P9739041573880748262.a, A106514, A106514.P12457227440976886463.a]

end A069440

/-! ## A069440.P16904368833374012341

`A083420(n)-A034182(n+1)`
-/

namespace A069440.P16904368833374012341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083420 n - A034182 (n + 1)

end

end A069440.P16904368833374012341

namespace A069440

/-- `A083420(n)-A034182(n+1)` -/
def P16904368833374012341.Spec : Prop :=
  ∀ n, P16904368833374012341.a n = A069440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16904368833374012341.correct : P16904368833374012341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069440] [A069440.P16904368833374012341.a, A069440.P8022658432027792083.a] [A034182, A034182.P10462263895861616260.a, A083420, A083420.P7041071117902394658.a]

end A069440

/-! ## A069440.P17289018484472305584

`A081654(n)-A213667(n+1)`
-/

namespace A069440.P17289018484472305584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081654 n - A213667 (n + 1)

end

end A069440.P17289018484472305584

namespace A069440

/-- `A081654(n)-A213667(n+1)` -/
def P17289018484472305584.Spec : Prop :=
  ∀ n, P17289018484472305584.a n = A069440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17289018484472305584.correct : P17289018484472305584.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069440] [A069440.P17289018484472305584.a, A069440.P8022658432027792083.a] [A081654, A081654.P4228247074488378027.a, A213667, A213667.P10737519175379480549.a]

end A069440

/-! ## A069440.P2471616906142350857

`A000051(2*n+1)-A078057(n+1)`
-/

namespace A069440.P2471616906142350857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (2 * n + 1) - A078057 (n + 1)

end

end A069440.P2471616906142350857

namespace A069440

/-- `A000051(2*n+1)-A078057(n+1)` -/
def P2471616906142350857.Spec : Prop :=
  ∀ n, P2471616906142350857.a n = A069440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2471616906142350857.correct : P2471616906142350857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069440] [A069440.P2471616906142350857.a, A069440.P8022658432027792083.a] [A000051, A000051.P14067217022188782580.a, A078057, A078057.P11711622473166393026.a]

end A069440

/-! ## A069440.P2481526134756612157

`A083318(2*n+1)-A078057(n+1)`
-/

namespace A069440.P2481526134756612157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083318 (2 * n + 1) - A078057 (n + 1)

end

end A069440.P2481526134756612157

namespace A069440

/-- `A083318(2*n+1)-A078057(n+1)` -/
def P2481526134756612157.Spec : Prop :=
  ∀ n, P2481526134756612157.a n = A069440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2481526134756612157.correct : P2481526134756612157.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069440] [A069440.P2481526134756612157.a, A069440.P8022658432027792083.a] [A078057, A078057.P11711622473166393026.a, A083318, A083318.P12261063635234226654.a]

end A069440

/-! ## A069440.P11885992971056099535

`A151821(2*n+1)-A213667(n+1)`
-/

namespace A069440.P11885992971056099535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151821 (2 * n + 1) - A213667 (n + 1)

end

end A069440.P11885992971056099535

namespace A069440

/-- `A151821(2*n+1)-A213667(n+1)` -/
def P11885992971056099535.Spec : Prop :=
  ∀ n, P11885992971056099535.a n = A069440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11885992971056099535.correct : P11885992971056099535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069440] [A069440.P11885992971056099535.a, A069440.P8022658432027792083.a] [A151821, A151821.P6425832466505603123.a, A213667, A213667.P10737519175379480549.a]

end A069440

/-! ## A069440.P13081157480006344942

`A000051(2*n+1)-A001333(n+2)`
-/

namespace A069440.P13081157480006344942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (2 * n + 1) - A001333 (n + 2)

end

end A069440.P13081157480006344942

namespace A069440

/-- `A000051(2*n+1)-A001333(n+2)` -/
def P13081157480006344942.Spec : Prop :=
  ∀ n, P13081157480006344942.a n = A069440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13081157480006344942.correct : P13081157480006344942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069440] [A069440.P13081157480006344942.a, A069440.P8022658432027792083.a] [A000051, A000051.P14067217022188782580.a, A001333, A001333.P7655660048620087713.a]

end A069440

/-! ## A069440.P18380731904756554336

`A000079(2*n+1)-A293004(n+2)`
-/

namespace A069440.P18380731904756554336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * n + 1) - A293004 (n + 2)

end

end A069440.P18380731904756554336

namespace A069440

/-- `A000079(2*n+1)-A293004(n+2)` -/
def P18380731904756554336.Spec : Prop :=
  ∀ n, P18380731904756554336.a n = A069440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18380731904756554336.correct : P18380731904756554336.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069440] [A069440.P18380731904756554336.a, A069440.P8022658432027792083.a] [A000079, A000079.P10855139691139572931.a, A293004, A293004.P2859193245018456132.a]

end A069440

/-! ## A069440.P10246306390232908075

`A000079(2*n+1)-∑[A052542(n+1)]`
-/

namespace A069440.P10246306390232908075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052542 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A069440.P10246306390232908075

namespace A069440

/-- `A000079(2*n+1)-∑[A052542(n+1)]` -/
def P10246306390232908075.Spec : Prop :=
  ∀ n, P10246306390232908075.a n = A069440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10246306390232908075.correct : P10246306390232908075.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069440] [A069440.P10246306390232908075.f1, A069440.P10246306390232908075.a, A069440.P8022658432027792083.a] [A000079, A000079.P10855139691139572931.a, A052542, A052542.P15719751164566101536.a]

end A069440

/-! ## A069440.P10600234057282087470

`A000051(2*n+1)-A135246(2*n+1)`
-/

namespace A069440.P10600234057282087470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (2 * n + 1) - A135246 (2 * n + 1)

end

end A069440.P10600234057282087470

namespace A069440

/-- `A000051(2*n+1)-A135246(2*n+1)` -/
def P10600234057282087470.Spec : Prop :=
  ∀ n, P10600234057282087470.a n = A069440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10600234057282087470.correct : P10600234057282087470.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069440] [A069440.P10600234057282087470.a, A069440.P8022658432027792083.a] [A000051, A000051.P14067217022188782580.a, A135246, A135246.P2869966664397965136.a]

end A069440

/-! ## A069440.P7236195158532349884

`A000051(2*n+1)-A143607(2*(n+1))`
-/

namespace A069440.P7236195158532349884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (2 * n + 1) - A143607 (2 * (n + 1))

end

end A069440.P7236195158532349884

namespace A069440

/-- `A000051(2*n+1)-A143607(2*(n+1))` -/
def P7236195158532349884.Spec : Prop :=
  ∀ n, P7236195158532349884.a n = A069440 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7236195158532349884.correct : P7236195158532349884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069440] [A069440.P7236195158532349884.a, A069440.P8022658432027792083.a] [A000051, A000051.P14067217022188782580.a, A143607, A143607.P7330589250483350144.a]

end A069440

/-!
# A069441: Half the number of n X 3 binary arrays with no path of adjacent 1's or adjacent 0's from top row to bottom row.

The programs for A069441, the canonical program `A069441.P4592904592668661953` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069441 has offset 1).

The definition of A069441 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069441.P4592904592668661953

`2^(3*(n+1)-1)-A069378(n+1)+A069403(n+1)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A069441

/-- `2^(3*(n+1)-1)-A069378(n+1)+A069403(n+1)` -/
def P4592904592668661953.Spec : Prop :=
  ∀ n, P4592904592668661953.a n = (A069441 (n + 1) : ℚ)

end A069441

/-!
# A069442: Half the number of n X 4 binary arrays with no path of adjacent 1's or adjacent 0's from top row to bottom row.

The programs for A069442, there is no canonical definition to state claims against.
-/

/-! ## A069442.P3638401404832753913

`2^(4*(n+1)-1)-A069379(n+1)+A069404(n+1)`
-/

namespace A069442.P3638401404832753913
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((4 * (n + 1) : ℤ) - 1 : ℤ) - (A069379 (n + 1) : ℚ) + (A069404 (n + 1) : ℚ)

end

end A069442.P3638401404832753913

/-!
# A069443: Half the number of n X 5 binary arrays with no path of adjacent 1's or adjacent 0's from top row to bottom row.

The programs for A069443, there is no canonical definition to state claims against.
-/

/-! ## A069443.P13897812677999658870

`2^(5*(n+1)-1)-A069380(n+1)+A069405(n+1)`
-/

namespace A069443.P13897812677999658870
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((5 * (n + 1) : ℤ) - 1 : ℤ) - (A069380 (n + 1) : ℚ) + (A069405 (n + 1) : ℚ)

end

end A069443.P13897812677999658870

/-!
# A069453: Lonely twin primes.

The programs for A069453, there is no canonical definition to state claims against.
-/

/-! ## A069453.P8644964695272036525

`A035789(A008619(n))+Δ[or(1, n)]`
-/

namespace A069453.P8644964695272036525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035789 (A008619 n).toNat + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A069453.P8644964695272036525

/-! ## A069453.P3809486572051619265

`∪[A035789(n+1), A069455(n+1)]`
-/

namespace A069453.P3809486572051619265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035789 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069455 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A069453.P3809486572051619265

/-!
# A069455: Greater of lonely twin primes.

The programs for A069455, there is no canonical definition to state claims against.
-/

/-! ## A069455.P7930963975527780005

`A035789(1+n)+2`
-/

namespace A069455.P7930963975527780005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035789 (1 + n) + 2

end

end A069455.P7930963975527780005

/-! ## A069455.P459450465140227895

`A069453(2*(1+n))`
-/

namespace A069455.P459450465140227895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (2 * (1 + n))

end

end A069455.P459450465140227895

/-! ## A069455.P10145829714328838790

`A069453(Δ[n²])+2`
-/

namespace A069455.P10145829714328838790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 2

end

end A069455.P10145829714328838790

/-! ## A069455.P14372613913264500657

`p?[A069453(n+1)+2]`
-/

namespace A069455.P14372613913264500657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A069455.P14372613913264500657

/-! ## A069455.P14463535349390574117

`∩[A006512(n+1), A069453(n+1)]`
-/

namespace A069455.P14463535349390574117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069455.P14463535349390574117

/-! ## A069455.P17469196731723120808

`∩[A067829(n+1), A069453(n+1)]`
-/

namespace A069455.P17469196731723120808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067829 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069455.P17469196731723120808

/-! ## A069455.P368837942341082947

`∩[A069453(n+1), A172057(n+1)]`
-/

namespace A069455.P368837942341082947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172057 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069455.P368837942341082947

/-! ## A069455.P112045780894944267

`∩[A069453(n+1), A206023(n+1)]`
-/

namespace A069455.P112045780894944267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206023 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069455.P112045780894944267

/-! ## A069455.P14469698073210443064

`∩[A001359(n+1)+2, A069453(n+1)]`
-/

namespace A069455.P14469698073210443064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069455.P14469698073210443064

/-! ## A069455.P13116349922422030032

`∩[A001838(n+1)+2, A069453(n+1)]`
-/

namespace A069455.P13116349922422030032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001838 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069455.P13116349922422030032

/-! ## A069455.P1690768940999488828

`∩[A054799(n+1)+2, A069453(n+1)]`
-/

namespace A069455.P1690768940999488828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069455.P1690768940999488828

/-! ## A069455.P14093494651990125762

`∩[A069453(n+1), A274212(n+1)]+2`
-/

namespace A069455.P14093494651990125762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274212 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A069455.P14093494651990125762

/-! ## A069455.P6269517306564637791

`∩[A069453(n+1), A139690(n+1)]`
-/

namespace A069455.P6269517306564637791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139690 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069455.P6269517306564637791

/-! ## A069455.P17110457251447714313

`∩[A069453(n+1), A218011(n+1)]`
-/

namespace A069455.P17110457251447714313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218011 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069455.P17110457251447714313

/-! ## A069455.P17493968132008472188

`∩[A051634(n+1)+2, A069453(n+1)]`
-/

namespace A069455.P17493968132008472188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051634 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069455.P17493968132008472188

/-! ## A069455.P9242602972229203980

`∩[A051635(n+1), A069453(n+1)]`
-/

namespace A069455.P9242602972229203980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051635 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069455.P9242602972229203980

/-! ## A069455.P16377156735288148592

`∩[A068828(n+1), A069453(n+1)]`
-/

namespace A069455.P16377156735288148592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068828 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069455.P16377156735288148592

/-! ## A069455.P5681149731822323283

`∩[A002476(n+1), A069453(n+1)]`
-/

namespace A069455.P5681149731822323283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002476 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069455.P5681149731822323283

/-! ## A069455.P16210752378320560117

`∩[A007645(n+1), A069453(n+1)]`
-/

namespace A069455.P16210752378320560117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007645 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069455.P16210752378320560117

/-! ## A069455.P11079107615032467256

`∩[A045375(n+1), A069453(n+1)]`
-/

namespace A069455.P11079107615032467256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069455.P11079107615032467256

/-!
# A069457: Lowest primes in twin packs.

The programs for A069457, there is no canonical definition to state claims against.
-/

/-! ## A069457.P403862149678875401

`∩[A069458(n+1), A167278(n+1)]`
-/

namespace A069457.P403862149678875401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069458 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167278 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069457.P403862149678875401

/-! ## A069457.P12012145840701876859

`∩[A167278(n+1), A089628(n+3)]`
-/

namespace A069457.P12012145840701876859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167278 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089628 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069457.P12012145840701876859

/-!
# A069458: Twin pack primes.

The programs for A069458, there is no canonical definition to state claims against.
-/

/-! ## A069458.P13849761595415037082

`record[A136142(floor(n/3)+1)-A000038(n)]`
-/

namespace A069458.P13849761595415037082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136142 (⌊(n : ℚ) / 3⌋ + 1).toNat - A000038 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069458.P13849761595415037082

/-! ## A069458.P923006987666134525

`A001097(∑[A176410(A008311(n))])`
-/

namespace A069458.P923006987666134525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176410 (A008311 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A069458.P923006987666134525

/-! ## A069458.P10500022269983108167

`A001097(∑[A014491(A156137(n))])`
-/

namespace A069458.P10500022269983108167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014491 (A156137 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A069458.P10500022269983108167

/-! ## A069458.P15309169787204067407

`record[p?[A275413(n+3)]]`
-/

namespace A069458.P15309169787204067407
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275413 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069458.P15309169787204067407

/-!
# A069459: a(n) = prime(n)^n - 1.

The programs for A069459, the canonical program `A069459.P14865939856817708401` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069459 has offset 1).

The definition of A069459 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+1)^(n+1)-1` (program `A069459.P14865939856817708401`, by `A069459.P14865939856817708401.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A069459.P14865939856817708401

`A000040(n+1)^(n+1)-1`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A069459

/-- `A000040(n+1)^(n+1)-1` -/
def P14865939856817708401.Spec : Prop :=
  ∀ n, P14865939856817708401.a n = A069459 (n + 1)

theorem P14865939856817708401.correct : P14865939856817708401.Spec := by
  intro n
  simp only [A069459, Nat.add_sub_cancel]

end A069459

/-! ## A069459.P1837074966771842259

`p?[comp[n²]]^(n+1)-1`
-/

namespace A069459.P1837074966771842259
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ (n + 1) : ℤ) - 1

end

end A069459.P1837074966771842259

namespace A069459

/-- `p?[comp[n²]]^(n+1)-1` -/
def P1837074966771842259.Spec : Prop :=
  ∀ n, P1837074966771842259.a n = A069459 (n + 1)

end A069459

/-! ## A069459.P6207887626754677974

`eq[1, ∑{e}[n, #]]^(n+1)-1`
-/

namespace A069459.P6207887626754677974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n ^ (n + 1) : ℤ) - 1

end

end A069459.P6207887626754677974

namespace A069459

/-- `eq[1, ∑{e}[n, #]]^(n+1)-1` -/
def P6207887626754677974.Spec : Prop :=
  ∀ n, P6207887626754677974.a n = A069459 (n + 1)

end A069459

/-! ## A069459.P12368706649708262892

`record[∑{p}[2+n, #]]^(n+1)-1`
-/

namespace A069459.P12368706649708262892
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ (n + 1) : ℤ) - 1

end

end A069459.P12368706649708262892

namespace A069459

/-- `record[∑{p}[2+n, #]]^(n+1)-1` -/
def P12368706649708262892.Spec : Prop :=
  ∀ n, P12368706649708262892.a n = A069459 (n + 1)

end A069459

/-! ## A069459.P1406518483231619427

`eq[2, ∏{e}[n², #]]^(n+1)-1`
-/

namespace A069459.P1406518483231619427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n ^ (n + 1) : ℤ) - 1

end

end A069459.P1406518483231619427

namespace A069459

/-- `eq[2, ∏{e}[n², #]]^(n+1)-1` -/
def P1406518483231619427.Spec : Prop :=
  ∀ n, P1406518483231619427.a n = A069459 (n + 1)

end A069459

/-!
# A069460: Greatest prime factor of prime(n)^n - 1.

The programs for A069460, there is no canonical definition to state claims against.
-/

/-! ## A069460.P15458673340122618246

`A006530(A070522(n+2))`
-/

namespace A069460.P15458673340122618246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A070522 (n + 2)).toNat

end

end A069460.P15458673340122618246

/-!
# A069463: Greatest prime factor of prime(n)^n+1.

The programs for A069463, there is no canonical definition to state claims against.
-/

/-! ## A069463.P4729705520080824465

`record[A191546(A008315(n))]`
-/

namespace A069463.P4729705520080824465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191546 (A008315 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069463.P4729705520080824465

/-! ## A069463.P5522017312492393142

`record[A191546(A066099(n+1))]`
-/

namespace A069463.P5522017312492393142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191546 (A066099 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069463.P5522017312492393142

/-! ## A069463.P1679162551905346618

`A191546((n+1)^A326976(n+1))`
-/

namespace A069463.P1679162551905346618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191546 (SequenceMachineLib.roundAway ((n + 1 : ℚ) ^ (A326976 (n + 1) : ℤ))).toNat

end

end A069463.P1679162551905346618

/-!
# A069464: Number of distinct prime factors of prime(n)^n+1.

The programs for A069464, there is no canonical definition to state claims against.
-/

/-! ## A069464.P13394320377197746387

`A137672(A005100(n+1)*A079017(n+1))`
-/

namespace A069464.P13394320377197746387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137672 (A005100 (n + 1) * A079017 (n + 1)).toNat

end

end A069464.P13394320377197746387

/-! ## A069464.P1194957501140376792

`A000120(A000959(n+1)*A194540(n+1))`
-/

namespace A069464.P1194957501140376792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A000959 (n + 1) * A194540 (n + 1)).toNat

end

end A069464.P1194957501140376792

/-! ## A069464.P8259518487709183267

`A001222(A336534(n)*A340018(3*(n+1)))`
-/

namespace A069464.P8259518487709183267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A336534 n * A340018 (3 * (n + 1))).toNat

end

end A069464.P8259518487709183267

/-! ## A069464.P6188572766432837603

`A106469(A292717(n)^4)+A007895(A219642(n))`
-/

namespace A069464.P6188572766432837603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106469 (A292717 n ^ 4).toNat + A007895 (A219642 n).toNat

end

end A069464.P6188572766432837603

/-!
# A069466: Triangle T(n, k) of numbers of square lattice walks that start and end at origin after 2*n steps and contain exactly k steps to the east, possibly touching origin at intermediate stages.

The programs for A069466, the canonical program `A069466.P15633261900193676959` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069466 has offset 0).

The definition of A069466 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069466.P15633261900193676959

`C(2*row(n), row(n))*C(row(n), col(n))²`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A069466

/-- `C(2*row(n), row(n))*C(row(n), col(n))²` -/
def P15633261900193676959.Spec : Prop :=
  ∀ n, (P15633261900193676959.a n : ℤ) = A069466 n

theorem P15633261900193676959.correct : P15633261900193676959.Spec := by
  intro n
  simp only [A069466]

end A069466

/-! ## A069466.P16321243777718505989

`C(2*row(n), 2*col(n))*C(2*(row(n)-col(n)), row(n)-col(n))*C(2*col(n), col(n))`
-/

namespace A069466.P16321243777718505989
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * SequenceMachineLib.triRow n) (2 * SequenceMachineLib.triCol n) * Nat.choose (2 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat * Nat.choose (2 * SequenceMachineLib.triCol n) (SequenceMachineLib.triCol n)

end

end A069466.P16321243777718505989

namespace A069466

/-- `C(2*row(n), 2*col(n))*C(2*(row(n)-col(n)), row(n)-col(n))*C(2*col(n), col(n))` -/
def P16321243777718505989.Spec : Prop :=
  ∀ n, (P16321243777718505989.a n : ℤ) = A069466 n

end A069466

/-! ## A069466.P7506651800026465994

`(2*row(n))!/((row(n)-col(n))!*col(n)!)²`
-/

namespace A069466.P7506651800026465994
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * SequenceMachineLib.triRow n) : ℚ) / ((Nat.factorial ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat * Nat.factorial (SequenceMachineLib.triCol n)) ^ 2 : ℚ)

end

end A069466.P7506651800026465994

namespace A069466

/-- `(2*row(n))!/((row(n)-col(n))!*col(n)!)²` -/
def P7506651800026465994.Spec : Prop :=
  ∀ n, P7506651800026465994.a n = (A069466 n : ℚ)

end A069466

/-! ## A069466.P3006236265230059881

`A046521(n)*A098473(n)`
-/

namespace A069466.P3006236265230059881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046521 n * A098473 n

end

end A069466.P3006236265230059881

namespace A069466

/-- `A046521(n)*A098473(n)` -/
def P3006236265230059881.Spec : Prop :=
  ∀ n, P3006236265230059881.a n = A069466 n

end A069466

/-! ## A069466.P16891646356280959536

`A067804(n)*A086645(n)`
-/

namespace A069466.P16891646356280959536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067804 n * A086645 n

end

end A069466.P16891646356280959536

namespace A069466

/-- `A067804(n)*A086645(n)` -/
def P16891646356280959536.Spec : Prop :=
  ∀ n, P16891646356280959536.a n = A069466 n

end A069466

/-! ## A069466.P13876609692809110125

`A046899(n)*A110608(n)`
-/

namespace A069466.P13876609692809110125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046899 n * A110608 n

end

end A069466.P13876609692809110125

namespace A069466

/-- `A046899(n)*A110608(n)` -/
def P13876609692809110125.Spec : Prop :=
  ∀ n, P13876609692809110125.a n = A069466 n

end A069466

/-! ## A069466.P6308304556747780151

`A063007(n)*A094527(n)`
-/

namespace A069466.P6308304556747780151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063007 n * A094527 n

end

end A069466.P6308304556747780151

namespace A069466

/-- `A063007(n)*A094527(n)` -/
def P6308304556747780151.Spec : Prop :=
  ∀ n, P6308304556747780151.a n = A069466 n

end A069466

/-! ## A069466.P5913794013808933104

`A062344(n)*A104684(n)`
-/

namespace A069466.P5913794013808933104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062344 n * A104684 n

end

end A069466.P5913794013808933104

namespace A069466

/-- `A062344(n)*A104684(n)` -/
def P5913794013808933104.Spec : Prop :=
  ∀ n, P5913794013808933104.a n = A069466 n

end A069466

/-! ## A069466.P12678313972021493683

`A054142(n)*A142243(n)`
-/

namespace A069466.P12678313972021493683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054142 n * A142243 n

end

end A069466.P12678313972021493683

namespace A069466

/-- `A054142(n)*A142243(n)` -/
def P12678313972021493683.Spec : Prop :=
  ∀ n, P12678313972021493683.a n = A069466 n

end A069466

/-! ## A069466.P14088177444910550522

`A068555(n)*A155495(n)`
-/

namespace A069466.P14088177444910550522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068555 n * A155495 n

end

end A069466.P14088177444910550522

namespace A069466

/-- `A068555(n)*A155495(n)` -/
def P14088177444910550522.Spec : Prop :=
  ∀ n, P14088177444910550522.a n = A069466 n

end A069466

/-! ## A069466.P7467789448500642559

`A007318(n)*A356546(n)`
-/

namespace A069466.P7467789448500642559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A356546 n

end

end A069466.P7467789448500642559

namespace A069466

/-- `A007318(n)*A356546(n)` -/
def P7467789448500642559.Spec : Prop :=
  ∀ n, P7467789448500642559.a n = A069466 n

/-- Found by the tactic `unfold_references`. -/
theorem P7467789448500642559.correct : P7467789448500642559.Spec := by
  intro n
  simp only [A069466, Nat.add_sub_cancel, A069466.P7467789448500642559.a, A069466.P15633261900193676959.a, A007318, A007318.P11755526479805562006.a, A356546, A356546.P18305772047715710542.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A069466

/-! ## A069466.P14019248089877744380

`A134058(n)*A258758(n)`
-/

namespace A069466.P14019248089877744380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134058 n * A258758 n

end

end A069466.P14019248089877744380

namespace A069466

/-- `A134058(n)*A258758(n)` -/
def P14019248089877744380.Spec : Prop :=
  ∀ n, P14019248089877744380.a n = A069466 n

end A069466

/-! ## A069466.P18144834624697987039

`A003506(n+1)*A085880(n)`
-/

namespace A069466.P18144834624697987039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003506 (n + 1) * A085880 n

end

end A069466.P18144834624697987039

namespace A069466

/-- `A003506(n+1)*A085880(n)` -/
def P18144834624697987039.Spec : Prop :=
  ∀ n, P18144834624697987039.a n = A069466 n

end A069466

/-! ## A069466.P16111468275944923047

`A003991(n+1)*A342982(n)`
-/

namespace A069466.P16111468275944923047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) * A342982 n

end

end A069466.P16111468275944923047

namespace A069466

/-- `A003991(n+1)*A342982(n)` -/
def P16111468275944923047.Spec : Prop :=
  ∀ n, P16111468275944923047.a n = A069466 n

end A069466

/-! ## A069466.P15847105847178420339

`A093375(n+1)*A368745(n)`
-/

namespace A069466.P15847105847178420339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093375 (n + 1) * A368745 n

end

end A069466.P15847105847178420339

namespace A069466

/-- `A093375(n+1)*A368745(n)` -/
def P15847105847178420339.Spec : Prop :=
  ∀ n, P15847105847178420339.a n = A069466 n

end A069466

/-! ## A069466.P8149445575519877493

`A000984(row(n))*A008459(C(row(n)+1, 2)+col(n))`
-/

namespace A069466.P8149445575519877493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 (SequenceMachineLib.triRow n) * A008459 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n)

end

end A069466.P8149445575519877493

namespace A069466

/-- `A000984(row(n))*A008459(C(row(n)+1, 2)+col(n))` -/
def P8149445575519877493.Spec : Prop :=
  ∀ n, P8149445575519877493.a n = A069466 n

end A069466

/-! ## A069466.P6741168522806776861

`A000984(A003056(n))*A008459(n)`
-/

namespace A069466.P6741168522806776861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 (A003056 n).toNat * A008459 n

end

end A069466.P6741168522806776861

namespace A069466

/-- `A000984(A003056(n))*A008459(n)` -/
def P6741168522806776861.Spec : Prop :=
  ∀ n, P6741168522806776861.a n = A069466 n

end A069466

/-! ## A069466.P1945629146139776779

`A008459(n)*A117852(A057944(n))`
-/

namespace A069466.P1945629146139776779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008459 n * A117852 (A057944 n).toNat

end

end A069466.P1945629146139776779

namespace A069466

/-- `A008459(n)*A117852(A057944(n))` -/
def P1945629146139776779.Spec : Prop :=
  ∀ n, P1945629146139776779.a n = A069466 n

end A069466

/-! ## A069466.P12043190816568180109

`A007318(n)²*A000984(A003056(n))`
-/

namespace A069466.P12043190816568180109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n ^ 2 * A000984 (A003056 n).toNat

end

end A069466.P12043190816568180109

namespace A069466

/-- `A007318(n)²*A000984(A003056(n))` -/
def P12043190816568180109.Spec : Prop :=
  ∀ n, P12043190816568180109.a n = A069466 n

end A069466

/-! ## A069466.P6619879277600198371

`A092392(A057944(n))*A124428(A061885(n))`
-/

namespace A069466.P6619879277600198371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092392 (A057944 n).toNat * A124428 (A061885 n).toNat

end

end A069466.P6619879277600198371

namespace A069466

/-- `A092392(A057944(n))*A124428(A061885(n))` -/
def P6619879277600198371.Spec : Prop :=
  ∀ n, P6619879277600198371.a n = A069466 n

end A069466

/-!
# A069467: Twin primes belonging to packs of three or more twin pairs.

The programs for A069467, there is no canonical definition to state claims against.
-/

/-! ## A069467.P15928435545332556618

`record[A136144(A008619(n))-A000038(n)]`
-/

namespace A069467.P15928435545332556618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136144 (A008619 n).toNat - A000038 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069467.P15928435545332556618

/-! ## A069467.P5185938139145250026

`record[A136144(A344180(n))-A000038(n)]`
-/

namespace A069467.P5185938139145250026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136144 (A344180 n).toNat - A000038 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069467.P5185938139145250026

/-! ## A069467.P2223750124954082033

`record[A136144(A156061(n+1))-A000038(n)]`
-/

namespace A069467.P2223750124954082033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136144 (A156061 (n + 1)).toNat - A000038 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069467.P2223750124954082033

/-! ## A069467.P8384464584075378979

`record[A136144(A156061(n+1))+A002448(n+1)]`
-/

namespace A069467.P8384464584075378979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136144 (A156061 (n + 1)).toNat + A002448 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069467.P8384464584075378979

/-!
# A069468: Number of ways writing n! as a product of some other numbers which has no digits equal to 1.

The programs for A069468, there is no canonical definition to state claims against.
-/

/-! ## A069468.P12375081180720897622

`A067734((n+1)!)`
-/

namespace A069468.P12375081180720897622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067734 (Nat.factorial (n + 1))

end

end A069468.P12375081180720897622

/-!
# A069469: Numbers k such that prime(reversal(k)) = reversal(prime(k)). Ignore leading 0's.

The programs for A069469, there is no canonical definition to state claims against.
-/

/-! ## A069469.P17179006287358786594

`A348370(record[∏{p}[n+1, #*val(n+1, #)]])`
-/

namespace A069469.P17179006287358786594
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p * SequenceMachineLib.valuation (n + 1) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348370 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A069469.P17179006287358786594

/-!
# A069470: a(n) = Sum_{k>=1} floor(n/(k*(k+1)/2)).

The programs for A069470, the canonical program `A069470.P7953847650601744514` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069470 has offset 0).

The definition of A069470 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069470.P7953847650601744514

`a(n-1)+A007862(n)` with `a(0)=0`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A069470

/-- `a(n-1)+A007862(n)` -/
def P7953847650601744514.Spec : Prop :=
  ∀ n, P7953847650601744514.a n = A069470 n

theorem P7953847650601744514.correct : P7953847650601744514.Spec := by
  intro n
  simp only [A069470]

end A069470

/-! ## A069470.P3792684037266394898

`∑[A325334(n)]+n`
-/

namespace A069470.P3792684037266394898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325334 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A069470.P3792684037266394898

namespace A069470

/-- `∑[A325334(n)]+n` -/
def P3792684037266394898.Spec : Prop :=
  ∀ n, P3792684037266394898.a n = A069470 n

end A069470

/-! ## A069470.P12535891882141060414

`∑[∑{d}[n, A010054(#)]]`
-/

namespace A069470.P12535891882141060414
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A010054 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A069470.P12535891882141060414

namespace A069470

/-- `∑[∑{d}[n, A010054(#)]]` -/
def P12535891882141060414.Spec : Prop :=
  ∀ n, P12535891882141060414.a n = A069470 n

end A069470

/-! ## A069470.P14766733721728122068

`∑[∑{d}[n, A073423(#)]]`
-/

namespace A069470.P14766733721728122068
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A073423 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A069470.P14766733721728122068

namespace A069470

/-- `∑[∑{d}[n, A073423(#)]]` -/
def P14766733721728122068.Spec : Prop :=
  ∀ n, P14766733721728122068.a n = A069470 n

end A069470

/-! ## A069470.P4149778448326366190

`∑[∑{d}[n, A073424(#)]]`
-/

namespace A069470.P4149778448326366190
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A073424 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A069470.P4149778448326366190

namespace A069470

/-- `∑[∑{d}[n, A073424(#)]]` -/
def P4149778448326366190.Spec : Prop :=
  ∀ n, P4149778448326366190.a n = A069470 n

end A069470

/-! ## A069470.P11649333395565317643

`∑[∑{d}[n, A018900(#+1)%2]]`
-/

namespace A069470.P11649333395565317643
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), Int.tmod (A018900 (d + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A069470.P11649333395565317643

namespace A069470

/-- `∑[∑{d}[n, A018900(#+1)%2]]` -/
def P11649333395565317643.Spec : Prop :=
  ∀ n, P11649333395565317643.a n = A069470 n

end A069470

/-! ## A069470.P8913757084255430392

`∑[A007862(n+1)]-A007862(n+1)`
-/

namespace A069470.P8913757084255430392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007862 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A007862 (n + 1)

end

end A069470.P8913757084255430392

namespace A069470

/-- `∑[A007862(n+1)]-A007862(n+1)` -/
def P8913757084255430392.Spec : Prop :=
  ∀ n, P8913757084255430392.a n = A069470 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8913757084255430392.correct : P8913757084255430392.Spec := by
  sequence_tactic Tactics.keepers_merged [A069470] [A069470.P8913757084255430392.f1, A069470.P8913757084255430392.a, A069470.P7953847650601744514.a] []

end A069470

/-! ## A069470.P13504798792615774792

`eq[1, A383855(n+1)]`
-/

namespace A069470.P13504798792615774792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383855 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A069470.P13504798792615774792

namespace A069470

/-- `eq[1, A383855(n+1)]` -/
def P13504798792615774792.Spec : Prop :=
  ∀ n, (P13504798792615774792.a n : ℤ) = A069470 n

end A069470

/-! ## A069470.P5354902296809814807

`∑[A129308(floor(acot(n))+2*n)]`
-/

namespace A069470.P5354902296809814807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129308 (⌊SequenceMachineLib.acot (n : ℝ)⌋ + (2 * n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A069470.P5354902296809814807

namespace A069470

/-- `∑[A129308(floor(acot(n))+2*n)]` -/
def P5354902296809814807.Spec : Prop :=
  ∀ n, P5354902296809814807.a n = A069470 n

end A069470

/-! ## A069470.P11798710292536659872

`A129308(2*n)+a(n-1)` with `a(0)=0`
-/

namespace A069470.P11798710292536659872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A129308 (2 * n) + a (n - 1)

end

end A069470.P11798710292536659872

namespace A069470

/-- `A129308(2*n)+a(n-1)` -/
def P11798710292536659872.Spec : Prop :=
  ∀ n, P11798710292536659872.a n = A069470 n

end A069470

/-! ## A069470.P8643074552891973646

`∑[A129308(record[n*n%2]+1)]`
-/

namespace A069470.P8643074552891973646
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n % 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129308 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A069470.P8643074552891973646

namespace A069470

/-- `∑[A129308(record[n*n%2]+1)]` -/
def P8643074552891973646.Spec : Prop :=
  ∀ n, P8643074552891973646.a n = A069470 n

end A069470

/-! ## A069470.P17594559083105386976

`∑[A129308(A004277(n))]`
-/

namespace A069470.P17594559083105386976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129308 (A004277 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A069470.P17594559083105386976

namespace A069470

/-- `∑[A129308(A004277(n))]` -/
def P17594559083105386976.Spec : Prop :=
  ∀ n, P17594559083105386976.a n = A069470 n

end A069470

/-! ## A069470.P12185711870232165253

`record[∑[A129308(n+1)]-A129308(n+1)²]`
-/

namespace A069470.P12185711870232165253
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129308 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A129308 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069470.P12185711870232165253

namespace A069470

/-- `record[∑[A129308(n+1)]-A129308(n+1)²]` -/
def P12185711870232165253.Spec : Prop :=
  ∀ n, P12185711870232165253.a n = A069470 n

end A069470

/-! ## A069470.P7325427331848207167

`∑[A129308(2*(n+1))]-A129308(2*(n+1))`
-/

namespace A069470.P7325427331848207167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129308 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A129308 (2 * (n + 1))

end

end A069470.P7325427331848207167

namespace A069470

/-- `∑[A129308(2*(n+1))]-A129308(2*(n+1))` -/
def P7325427331848207167.Spec : Prop :=
  ∀ n, P7325427331848207167.a n = A069470 n

end A069470

/-!
# A069471: Stirling transform of squares of Bell numbers: a(0)=1, a(n) = Sum_{k=1..n} Stirling2(n,k)*(bell(k))^2.

The programs for A069471, there is no canonical definition to state claims against.
-/

/-! ## A069471.P16447413146083945411

`A083055(3+Δ[11*a(n-1)])` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A069471.P16447413146083945411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n f1 =>
  11 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083055 (3 + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A069471.P16447413146083945411

/-!
# A069473: First differences of (n+1)^6-n^6 (A022522).

The programs for A069473, the canonical program `A069473.P14246622697866425335` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069473 has offset 0).

The definition of A069473 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069473.P5307477237769678032

`ogf((62+292x+312x^2+52x^3+2x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A069473.P5307477237769678032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [62, 292, 312, 52, 2] [1, -5, 10, -10, 5, -1] n

end

end A069473.P5307477237769678032

namespace A069473

/-- `ogf((62+292x+312x^2+52x^3+2x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P5307477237769678032.Spec : Prop :=
  ∀ n, P5307477237769678032.a n = A069473 n

/-- Found by the tactic `generating_function`. -/
theorem P5307477237769678032.correct : P5307477237769678032.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A069473, Nat.add_sub_cancel, A069473.P5307477237769678032.a, A069473.P14246622697866425335.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A069473

/-! ## A069473.P14246622697866425335

`30*n^4+120*n^3+210*n²+180*n+62`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A069473

/-- `30*n^4+120*n^3+210*n²+180*n+62` -/
def P14246622697866425335.Spec : Prop :=
  ∀ n, (P14246622697866425335.a n : ℤ) = A069473 n

theorem P14246622697866425335.correct : P14246622697866425335.Spec := by
  intro n
  simp only [A069473]

end A069473

/-! ## A069473.P5401928608251801157

`lcm(2, Δ[Δ[n^6]])`
-/

namespace A069473.P5401928608251801157
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 6

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (f1 (n + 1) - f1 n)

end

end A069473.P5401928608251801157

namespace A069473

/-- `lcm(2, Δ[Δ[n^6]])` -/
def P5401928608251801157.Spec : Prop :=
  ∀ n, (P5401928608251801157.a n : ℤ) = A069473 n

end A069473

/-! ## A069473.P12795779517551918684

`Δ[or(1, Δ[n^6])]`
-/

namespace A069473.P12795779517551918684
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 6

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069473.P12795779517551918684

namespace A069473

/-- `Δ[or(1, Δ[n^6])]` -/
def P12795779517551918684.Spec : Prop :=
  ∀ n, P12795779517551918684.a n = A069473 n

end A069473

/-! ## A069473.P7971389103707858156

`Δ[xor(1, Δ[n^6])]`
-/

namespace A069473.P7971389103707858156
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 6

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069473.P7971389103707858156

namespace A069473

/-- `Δ[xor(1, Δ[n^6])]` -/
def P7971389103707858156.Spec : Prop :=
  ∀ n, P7971389103707858156.a n = A069473 n

end A069473

/-! ## A069473.P18287616123059717095

`Δ[Δ[Δ[C(n, 2)²]²]]`
-/

namespace A069473.P18287616123059717095
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f3 (n + 1) : ℤ) - (f3 n : ℤ)) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069473.P18287616123059717095

namespace A069473

/-- `Δ[Δ[Δ[C(n, 2)²]²]]` -/
def P18287616123059717095.Spec : Prop :=
  ∀ n, P18287616123059717095.a n = A069473 n

/-- Found by the tactic `unfold_references`. -/
theorem P18287616123059717095.correct : P18287616123059717095.Spec := by
  intro n
  simp only [A069473, Nat.add_sub_cancel, A069473.P18287616123059717095.f3, A069473.P18287616123059717095.f2, A069473.P18287616123059717095.f1, A069473.P18287616123059717095.a, A069473.P14246622697866425335.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A069473

/-! ## A069473.P9831291247363564494

`or(2, Δ[Δ[(n*n²)²]])`
-/

namespace A069473.P9831291247363564494
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n * n ^ 2) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (f1 (n + 1) - f1 n)

end

end A069473.P9831291247363564494

namespace A069473

/-- `or(2, Δ[Δ[(n*n²)²]])` -/
def P9831291247363564494.Spec : Prop :=
  ∀ n, P9831291247363564494.a n = A069473 n

end A069473

/-! ## A069473.P1625556817758664665

`Δ[A022522(n)]`
-/

namespace A069473.P1625556817758664665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022522 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069473.P1625556817758664665

namespace A069473

/-- `Δ[A022522(n)]` -/
def P1625556817758664665.Spec : Prop :=
  ∀ n, P1625556817758664665.a n = A069473 n

/-- Found by the tactic `unfold_references`. -/
theorem P1625556817758664665.correct : P1625556817758664665.Spec := by
  intro n
  simp only [A069473, Nat.add_sub_cancel, A069473.P1625556817758664665.f1, A069473.P1625556817758664665.a, A069473.P14246622697866425335.a, A022522, A022522.P16854360949907572851.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069473

/-! ## A069473.P12984319495173453898

`Δ[Δ[A131472(n)]]`
-/

namespace A069473.P12984319495173453898
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131472 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069473.P12984319495173453898

namespace A069473

/-- `Δ[Δ[A131472(n)]]` -/
def P12984319495173453898.Spec : Prop :=
  ∀ n, P12984319495173453898.a n = A069473 n

/-- Found by the tactic `unfold_references`. -/
theorem P12984319495173453898.correct : P12984319495173453898.Spec := by
  intro n
  simp only [A069473, Nat.add_sub_cancel, A069473.P12984319495173453898.f2, A069473.P12984319495173453898.f1, A069473.P12984319495173453898.a, A069473.P14246622697866425335.a, A131472, A131472.P7274504250054804871.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069473

/-! ## A069473.P11117066158053319538

`Δ[Δ[A131473(n)]]`
-/

namespace A069473.P11117066158053319538
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131473 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069473.P11117066158053319538

namespace A069473

/-- `Δ[Δ[A131473(n)]]` -/
def P11117066158053319538.Spec : Prop :=
  ∀ n, P11117066158053319538.a n = A069473 n

/-- Found by the tactic `unfold_references`. -/
theorem P11117066158053319538.correct : P11117066158053319538.Spec := by
  intro n
  simp only [A069473, Nat.add_sub_cancel, A069473.P11117066158053319538.f2, A069473.P11117066158053319538.f1, A069473.P11117066158053319538.a, A069473.P14246622697866425335.a, A131473, A131473.P9501383633566754885.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069473

/-! ## A069473.P3188967782024581380

`Δ[Δ[A000578(n)²]]`
-/

namespace A069473.P3188967782024581380
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069473.P3188967782024581380

namespace A069473

/-- `Δ[Δ[A000578(n)²]]` -/
def P3188967782024581380.Spec : Prop :=
  ∀ n, P3188967782024581380.a n = A069473 n

/-- Found by the tactic `unfold_references`. -/
theorem P3188967782024581380.correct : P3188967782024581380.Spec := by
  intro n
  simp only [A069473, Nat.add_sub_cancel, A069473.P3188967782024581380.f2, A069473.P3188967782024581380.f1, A069473.P3188967782024581380.a, A069473.P14246622697866425335.a, A000578, A000578.P12162961755414704816.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069473

/-! ## A069473.P909979998689088958

`Δ[Δ[A001014(n)]]`
-/

namespace A069473.P909979998689088958
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001014 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069473.P909979998689088958

namespace A069473

/-- `Δ[Δ[A001014(n)]]` -/
def P909979998689088958.Spec : Prop :=
  ∀ n, P909979998689088958.a n = A069473 n

/-- Found by the tactic `unfold_references`. -/
theorem P909979998689088958.correct : P909979998689088958.Spec := by
  intro n
  simp only [A069473, Nat.add_sub_cancel, A069473.P909979998689088958.f2, A069473.P909979998689088958.f1, A069473.P909979998689088958.a, A069473.P14246622697866425335.a, A001014, A001014.P10270364271630987481.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069473

/-! ## A069473.P17940019872308140901

`Δ[Δ[A002604(n)]]`
-/

namespace A069473.P17940019872308140901
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002604 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069473.P17940019872308140901

namespace A069473

/-- `Δ[Δ[A002604(n)]]` -/
def P17940019872308140901.Spec : Prop :=
  ∀ n, P17940019872308140901.a n = A069473 n

/-- Found by the tactic `unfold_references`. -/
theorem P17940019872308140901.correct : P17940019872308140901.Spec := by
  intro n
  simp only [A069473, Nat.add_sub_cancel, A069473.P17940019872308140901.f2, A069473.P17940019872308140901.f1, A069473.P17940019872308140901.a, A069473.P14246622697866425335.a, A002604, A002604.P7413616626921950618.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069473

/-! ## A069473.P17396940460359406662

`Δ[Δ[A180356(n)]]`
-/

namespace A069473.P17396940460359406662
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180356 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069473.P17396940460359406662

namespace A069473

/-- `Δ[Δ[A180356(n)]]` -/
def P17396940460359406662.Spec : Prop :=
  ∀ n, P17396940460359406662.a n = A069473 n

/-- Found by the tactic `unfold_references`. -/
theorem P17396940460359406662.correct : P17396940460359406662.Spec := by
  intro n
  simp only [A069473, Nat.add_sub_cancel, A069473.P17396940460359406662.f2, A069473.P17396940460359406662.f1, A069473.P17396940460359406662.a, A069473.P14246622697866425335.a, A180356, A180356.P12617326361927608292.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069473

/-!
# A069474: First differences of A069473.

The programs for A069474, the canonical program `A069474.P3030932707550304372` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069474 has offset 0).

The definition of A069474 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069474.P16659946335266651403

`ogf((540-60x+300x^2-60x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A069474.P16659946335266651403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [540, -60, 300, -60] [1, -4, 6, -4, 1] n

end

end A069474.P16659946335266651403

namespace A069474

/-- `ogf((540-60x+300x^2-60x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P16659946335266651403.Spec : Prop :=
  ∀ n, P16659946335266651403.a n = A069474 n

/-- Found by the tactic `generating_function`. -/
theorem P16659946335266651403.correct : P16659946335266651403.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A069474, Nat.add_sub_cancel, A069474.P16659946335266651403.a, A069474.P3030932707550304372.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A069474

/-! ## A069474.P3030932707550304372

`120*n^3+540*n²+900*n+540`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A069474

/-- `120*n^3+540*n²+900*n+540` -/
def P3030932707550304372.Spec : Prop :=
  ∀ n, (P3030932707550304372.a n : ℤ) = A069474 n

theorem P3030932707550304372.correct : P3030932707550304372.Spec := by
  intro n
  simp only [A069474]

end A069474

/-! ## A069474.P11587708483833829946

`lcm(3, Δ[Δ[Δ[n^6]]])`
-/

namespace A069474.P11587708483833829946
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (f1 (n + 1) - f1 n)

end

end A069474.P11587708483833829946

namespace A069474

/-- `lcm(3, Δ[Δ[Δ[n^6]]])` -/
def P11587708483833829946.Spec : Prop :=
  ∀ n, (P11587708483833829946.a n : ℤ) = A069474 n

end A069474

/-! ## A069474.P17844506479783491181

`Δ[Δ[Δ[xor(2, n^6)]]]`
-/

namespace A069474.P17844506479783491181
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (n ^ 6)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069474.P17844506479783491181

namespace A069474

/-- `Δ[Δ[Δ[xor(2, n^6)]]]` -/
def P17844506479783491181.Spec : Prop :=
  ∀ n, P17844506479783491181.a n = A069474 n

end A069474

/-! ## A069474.P5525808822946663880

`or(4, Δ[Δ[Δ[n^6]]])`
-/

namespace A069474.P5525808822946663880
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 4 (f1 (n + 1) - f1 n)

end

end A069474.P5525808822946663880

namespace A069474

/-- `or(4, Δ[Δ[Δ[n^6]]])` -/
def P5525808822946663880.Spec : Prop :=
  ∀ n, P5525808822946663880.a n = A069474 n

end A069474

/-! ## A069474.P7321247875293632259

`Δ[xor(1, Δ[Δ[(n*n²)²]])]`
-/

namespace A069474.P7321247875293632259
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n * n ^ 2) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069474.P7321247875293632259

namespace A069474

/-- `Δ[xor(1, Δ[Δ[(n*n²)²]])]` -/
def P7321247875293632259.Spec : Prop :=
  ∀ n, P7321247875293632259.a n = A069474 n

end A069474

/-! ## A069474.P1730031522407168030

`Δ[A069473(n)]`
-/

namespace A069474.P1730031522407168030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069473 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069474.P1730031522407168030

namespace A069474

/-- `Δ[A069473(n)]` -/
def P1730031522407168030.Spec : Prop :=
  ∀ n, P1730031522407168030.a n = A069474 n

/-- Found by the tactic `unfold_references`. -/
theorem P1730031522407168030.correct : P1730031522407168030.Spec := by
  intro n
  simp only [A069474, Nat.add_sub_cancel, A069474.P1730031522407168030.f1, A069474.P1730031522407168030.a, A069474.P3030932707550304372.a, A069473, A069473.P14246622697866425335.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069474

/-! ## A069474.P2877003199341596735

`Δ[Δ[A022522(n)]]`
-/

namespace A069474.P2877003199341596735
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022522 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069474.P2877003199341596735

namespace A069474

/-- `Δ[Δ[A022522(n)]]` -/
def P2877003199341596735.Spec : Prop :=
  ∀ n, P2877003199341596735.a n = A069474 n

/-- Found by the tactic `unfold_references`. -/
theorem P2877003199341596735.correct : P2877003199341596735.Spec := by
  intro n
  simp only [A069474, Nat.add_sub_cancel, A069474.P2877003199341596735.f2, A069474.P2877003199341596735.f1, A069474.P2877003199341596735.a, A069474.P3030932707550304372.a, A022522, A022522.P16854360949907572851.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069474

/-! ## A069474.P14244974578653067656

`15*A173961(n+2)`
-/

namespace A069474.P14244974578653067656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A173961 (n + 2)

end

end A069474.P14244974578653067656

namespace A069474

/-- `15*A173961(n+2)` -/
def P14244974578653067656.Spec : Prop :=
  ∀ n, P14244974578653067656.a n = A069474 n

/-- Found by the tactic `unfold_references`. -/
theorem P14244974578653067656.correct : P14244974578653067656.Spec := by
  intro n
  simp only [A069474, Nat.add_sub_cancel, A069474.P14244974578653067656.a, A069474.P3030932707550304372.a, A173961, A173961.P6149960164284469960.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069474

/-! ## A069474.P10148908814192461721

`A005898(n+1)*60`
-/

namespace A069474.P10148908814192461721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005898 (n + 1) * 60

end

end A069474.P10148908814192461721

namespace A069474

/-- `A005898(n+1)*60` -/
def P10148908814192461721.Spec : Prop :=
  ∀ n, P10148908814192461721.a n = A069474 n

/-- Found by the tactic `unfold_references`. -/
theorem P10148908814192461721.correct : P10148908814192461721.Spec := by
  intro n
  simp only [A069474, Nat.add_sub_cancel, A069474.P10148908814192461721.a, A069474.P3030932707550304372.a, A005898, A005898.P8127451400230703254.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069474

/-!
# A069475: First differences of A069474, successive differences of (n+1)^6-n^6.

The programs for A069475, the canonical program `A069475.P16115383178570612089` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069475 has offset 0).

The definition of A069475 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069475.P16115383178570612089

`120*A056107(n+2)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A069475

/-- `120*A056107(n+2)` -/
def P16115383178570612089.Spec : Prop :=
  ∀ n, P16115383178570612089.a n = A069475 n

theorem P16115383178570612089.correct : P16115383178570612089.Spec := by
  intro n
  simp only [A069475]

end A069475

/-! ## A069475.P14963663029692283191

`Δ[Δ[Δ[Δ[n^6]]]]`
-/

namespace A069475.P14963663029692283191
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 6

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f4 (n + 1) : ℤ) - (f4 n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069475.P14963663029692283191

namespace A069475

/-- `Δ[Δ[Δ[Δ[n^6]]]]` -/
def P14963663029692283191.Spec : Prop :=
  ∀ n, P14963663029692283191.a n = A069475 n

/-- Found by the tactic `unfold_references`. -/
theorem P14963663029692283191.correct : P14963663029692283191.Spec := by
  intro n
  simp only [A069475, Nat.add_sub_cancel, A069475.P14963663029692283191.f4, A069475.P14963663029692283191.f3, A069475.P14963663029692283191.f2, A069475.P14963663029692283191.f1, A069475.P14963663029692283191.a, A069475.P16115383178570612089.a, A056107, A056107.P16256314836093114361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069475

/-! ## A069475.P4927827295692919746

`60*A005897(n+2)`
-/

namespace A069475.P4927827295692919746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  60 * A005897 (n + 2)

end

end A069475.P4927827295692919746

namespace A069475

/-- `60*A005897(n+2)` -/
def P4927827295692919746.Spec : Prop :=
  ∀ n, P4927827295692919746.a n = A069475 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4927827295692919746.correct : P4927827295692919746.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069475] [A069475.P4927827295692919746.a, A069475.P16115383178570612089.a] [A005897, A005897.P17448091336519590882.a, A056107, A056107.P16256314836093114361.a]

end A069475

/-! ## A069475.P18421654799668924100

`1-Δ[n+1-A069474(n)]`
-/

namespace A069475.P18421654799668924100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A069474 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A069475.P18421654799668924100

namespace A069475

/-- `1-Δ[n+1-A069474(n)]` -/
def P18421654799668924100.Spec : Prop :=
  ∀ n, P18421654799668924100.a n = A069475 n

/-- Found by the tactic `unfold_references`. -/
theorem P18421654799668924100.correct : P18421654799668924100.Spec := by
  intro n
  simp only [A069475, Nat.add_sub_cancel, A069475.P18421654799668924100.f1, A069475.P18421654799668924100.a, A069475.P16115383178570612089.a, A056107, A056107.P16256314836093114361.a, A069474, A069474.P3030932707550304372.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069475

/-! ## A069475.P13349085657670757572

`A069474(n+1)-A069474(n)`
-/

namespace A069475.P13349085657670757572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069474 (n + 1) - A069474 n

end

end A069475.P13349085657670757572

namespace A069475

/-- `A069474(n+1)-A069474(n)` -/
def P13349085657670757572.Spec : Prop :=
  ∀ n, P13349085657670757572.a n = A069475 n

/-- Found by the tactic `unfold_references`. -/
theorem P13349085657670757572.correct : P13349085657670757572.Spec := by
  intro n
  simp only [A069475, Nat.add_sub_cancel, A069475.P13349085657670757572.a, A069475.P16115383178570612089.a, A056107, A056107.P16256314836093114361.a, A069474, A069474.P3030932707550304372.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069475

/-! ## A069475.P15594900913691132288

`20*(A010008(n+2)+4)`
-/

namespace A069475.P15594900913691132288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  20 * (A010008 (n + 2) + 4)

end

end A069475.P15594900913691132288

namespace A069475

/-- `20*(A010008(n+2)+4)` -/
def P15594900913691132288.Spec : Prop :=
  ∀ n, P15594900913691132288.a n = A069475 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15594900913691132288.correct : P15594900913691132288.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069475] [A069475.P15594900913691132288.a, A069475.P16115383178570612089.a] [A010008, A010008.P3457364330003034057.a, A056107, A056107.P16256314836093114361.a]

end A069475

/-! ## A069475.P2671238161440795930

`30*(A067707(2*(n+1))+16)`
-/

namespace A069475.P2671238161440795930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  30 * (A067707 (2 * (n + 1)) + 16)

end

end A069475.P2671238161440795930

namespace A069475

/-- `30*(A067707(2*(n+1))+16)` -/
def P2671238161440795930.Spec : Prop :=
  ∀ n, P2671238161440795930.a n = A069475 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2671238161440795930.correct : P2671238161440795930.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069475] [A069475.P2671238161440795930.a, A069475.P16115383178570612089.a] [A056107, A056107.P16256314836093114361.a, A067707, A067707.P5911507643238364005.a]

end A069475

/-! ## A069475.P5992354764670607083

`A069478(A080663(n+2))`
-/

namespace A069475.P5992354764670607083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069478 (A080663 (n + 2)).toNat

end

end A069475.P5992354764670607083

namespace A069475

/-- `A069478(A080663(n+2))` -/
def P5992354764670607083.Spec : Prop :=
  ∀ n, P5992354764670607083.a n = A069475 n

end A069475

/-! ## A069475.P6641729230367625168

`A101095(A290325(n+2))`
-/

namespace A069475.P6641729230367625168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101095 (A290325 (n + 2)).toNat

end

end A069475.P6641729230367625168

namespace A069475

/-- `A101095(A290325(n+2))` -/
def P6641729230367625168.Spec : Prop :=
  ∀ n, P6641729230367625168.a n = A069475 n

end A069475

/-!
# A069476: First differences of A069475, successive differences of (n+1)^6 - n^6.

The programs for A069476, the canonical program `A069476.P8053620155685330337` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069476 has offset 0).

The definition of A069476 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069476.P8053620155685330337

`360*(2*n+5)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A069476

/-- `360*(2*n+5)` -/
def P8053620155685330337.Spec : Prop :=
  ∀ n, (P8053620155685330337.a n : ℤ) = A069476 n

theorem P8053620155685330337.correct : P8053620155685330337.Spec := by
  intro n
  simp only [A069476]

end A069476

/-!
# A069477: a(n) = 60*n^2 + 180*n + 150.

The programs for A069477, the canonical program `A069477.P5873570272558288466` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069477 has offset 1).

The definition of A069477 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `60*(n+1)²+180*(n+1)+150` (program `A069477.P5873570272558288466`, by `A069477.P5873570272558288466.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A069477.P17002337468123701615

`ogf((390-420x+150x^2)/(1-3x+3x^2-x^3))`
-/

namespace A069477.P17002337468123701615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [390, -420, 150] [1, -3, 3, -1] n

end

end A069477.P17002337468123701615

namespace A069477

/-- `ogf((390-420x+150x^2)/(1-3x+3x^2-x^3))` -/
def P17002337468123701615.Spec : Prop :=
  ∀ n, P17002337468123701615.a n = A069477 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17002337468123701615.correct : P17002337468123701615.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A069477, Nat.add_sub_cancel, A069477.P17002337468123701615.a, A069477.P5873570272558288466.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A069477

/-! ## A069477.P5873570272558288466

`60*(n+1)²+180*(n+1)+150`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A069477

/-- `60*(n+1)²+180*(n+1)+150` -/
def P5873570272558288466.Spec : Prop :=
  ∀ n, (P5873570272558288466.a n : ℤ) = A069477 (n + 1)

theorem P5873570272558288466.correct : P5873570272558288466.Spec := by
  intro n
  simp only [A069477, Nat.add_sub_cancel]

end A069477

/-! ## A069477.P3696808767686718875

`15*A069894(n+2)`
-/

namespace A069477.P3696808767686718875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A069894 (n + 2)

end

end A069477.P3696808767686718875

namespace A069477

/-- `15*A069894(n+2)` -/
def P3696808767686718875.Spec : Prop :=
  ∀ n, P3696808767686718875.a n = A069477 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3696808767686718875.correct : P3696808767686718875.Spec := by
  intro n
  simp only [A069477, Nat.add_sub_cancel, A069477.P3696808767686718875.a, A069477.P5873570272558288466.a, A069894, A069894.P6207372148760126868.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069477

/-! ## A069477.P15644310874784805814

`30*A001844(n+2)`
-/

namespace A069477.P15644310874784805814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  30 * A001844 (n + 2)

end

end A069477.P15644310874784805814

namespace A069477

/-- `30*A001844(n+2)` -/
def P15644310874784805814.Spec : Prop :=
  ∀ n, P15644310874784805814.a n = A069477 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15644310874784805814.correct : P15644310874784805814.Spec := by
  intro n
  simp only [A069477, Nat.add_sub_cancel, A069477.P15644310874784805814.a, A069477.P5873570272558288466.a, A001844, A001844.P5037395199076350534.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069477

/-! ## A069477.P16836691438474588509

`lcm(2, Δ[Δ[Δ[(n+1)^5]]])`
-/

namespace A069477.P16836691438474588509
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (f1 (n + 1) - f1 n)

end

end A069477.P16836691438474588509

namespace A069477

/-- `lcm(2, Δ[Δ[Δ[(n+1)^5]]])` -/
def P16836691438474588509.Spec : Prop :=
  ∀ n, (P16836691438474588509.a n : ℤ) = A069477 (n + 1)

end A069477

/-! ## A069477.P13777829919747367397

`or(2, Δ[Δ[Δ[(n+1)^5]]])`
-/

namespace A069477.P13777829919747367397
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (f1 (n + 1) - f1 n)

end

end A069477.P13777829919747367397

namespace A069477

/-- `or(2, Δ[Δ[Δ[(n+1)^5]]])` -/
def P13777829919747367397.Spec : Prop :=
  ∀ n, P13777829919747367397.a n = A069477 (n + 1)

end A069477

/-! ## A069477.P17540911679923493011

`30*A099776(n+2)`
-/

namespace A069477.P17540911679923493011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  30 * A099776 (n + 2)

end

end A069477.P17540911679923493011

namespace A069477

/-- `30*A099776(n+2)` -/
def P17540911679923493011.Spec : Prop :=
  ∀ n, P17540911679923493011.a n = A069477 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17540911679923493011.correct : P17540911679923493011.Spec := by
  intro n
  simp only [A069477, Nat.add_sub_cancel, A069477.P17540911679923493011.a, A069477.P5873570272558288466.a, A099776, A099776.P2051460282799887681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069477

/-! ## A069477.P4834611357039415217

`5*6*(A046092(n+2)+1)`
-/

namespace A069477.P4834611357039415217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (6 * (A046092 (n + 2) + 1))

end

end A069477.P4834611357039415217

namespace A069477

/-- `5*6*(A046092(n+2)+1)` -/
def P4834611357039415217.Spec : Prop :=
  ∀ n, P4834611357039415217.a n = A069477 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4834611357039415217.correct : P4834611357039415217.Spec := by
  intro n
  simp only [A069477, Nat.add_sub_cancel, A069477.P4834611357039415217.a, A069477.P5873570272558288466.a, A046092, A046092.P16411658895297056450.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069477

/-! ## A069477.P4464611967962179614

`Δ[A068236(n+1)]`
-/

namespace A069477.P4464611967962179614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068236 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069477.P4464611967962179614

namespace A069477

/-- `Δ[A068236(n+1)]` -/
def P4464611967962179614.Spec : Prop :=
  ∀ n, P4464611967962179614.a n = A069477 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4464611967962179614.correct : P4464611967962179614.Spec := by
  intro n
  simp only [A069477, Nat.add_sub_cancel, A069477.P4464611967962179614.f1, A069477.P4464611967962179614.a, A069477.P5873570272558288466.a, A068236, A068236.P8866221321753829906.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069477

/-! ## A069477.P14066878203426515899

`Δ[Δ[A022521(n+1)]]`
-/

namespace A069477.P14066878203426515899
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022521 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069477.P14066878203426515899

namespace A069477

/-- `Δ[Δ[A022521(n+1)]]` -/
def P14066878203426515899.Spec : Prop :=
  ∀ n, P14066878203426515899.a n = A069477 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14066878203426515899.correct : P14066878203426515899.Spec := by
  intro n
  simp only [A069477, Nat.add_sub_cancel, A069477.P14066878203426515899.f2, A069477.P14066878203426515899.f1, A069477.P14066878203426515899.a, A069477.P5873570272558288466.a, A022521, A022521.P13355079520677844041.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069477

/-! ## A069477.P2776943897183523018

`A101096(n+4)`
-/

namespace A069477.P2776943897183523018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101096 (n + 4)

end

end A069477.P2776943897183523018

namespace A069477

/-- `A101096(n+4)` -/
def P2776943897183523018.Spec : Prop :=
  ∀ n, P2776943897183523018.a n = A069477 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2776943897183523018.correct : P2776943897183523018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069477] [A069477.P2776943897183523018.a, A069477.P5873570272558288466.a] [A101096, A101096.P8068327325144532149.a]

end A069477

/-! ## A069477.P16536236835593660057

`Δ[A101098(n+3)]`
-/

namespace A069477.P16536236835593660057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101098 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069477.P16536236835593660057

namespace A069477

/-- `Δ[A101098(n+3)]` -/
def P16536236835593660057.Spec : Prop :=
  ∀ n, P16536236835593660057.a n = A069477 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16536236835593660057.correct : P16536236835593660057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069477] [A069477.P16536236835593660057.f1, A069477.P16536236835593660057.a, A069477.P5873570272558288466.a] [A101098, A101098.P11972583627002305406.a]

end A069477

/-! ## A069477.P8468824941901009883

`3*A216875(2*n+7)`
-/

namespace A069477.P8468824941901009883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A216875 (2 * n + 7)

end

end A069477.P8468824941901009883

namespace A069477

/-- `3*A216875(2*n+7)` -/
def P8468824941901009883.Spec : Prop :=
  ∀ n, P8468824941901009883.a n = A069477 (n + 1)

end A069477

/-!
# A069478: First differences of A069477, successive differences of (n+1)^5 - n^5.

The programs for A069478, the canonical program `A069478.P7618583102907137042` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069478 has offset 1).

The definition of A069478 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069478.P7618583102907137042

`120*(n+3)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A069478

/-- `120*(n+3)` -/
def P7618583102907137042.Spec : Prop :=
  ∀ n, (P7618583102907137042.a n : ℤ) = A069478 (n + 1)

theorem P7618583102907137042.correct : P7618583102907137042.Spec := by
  intro n
  simp only [A069478, Nat.add_sub_cancel]

end A069478

/-!
# A069480: Determinant of rank n matrix of 1..n^2 filled successively along antidiagonals.

The programs for A069480, the canonical program `A069480.P7367208990281778612` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069480 has offset 1).

The definition of A069480 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069480.P7367208990281778612

`ogf((1-2x-2x^2+x^4)/(1+3x^2+3x^4+x^6))`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A069480

/-- `ogf((1-2x-2x^2+x^4)/(1+3x^2+3x^4+x^6))` -/
def P7367208990281778612.Spec : Prop :=
  ∀ n, P7367208990281778612.a n = A069480 (n + 1)

theorem P7367208990281778612.correct : P7367208990281778612.Spec := by
  intro n
  simp only [A069480, Nat.add_sub_cancel]

end A069480

/-!
# A069482: a(n) = prime(n+1)^2 - prime(n)^2.

The programs for A069482, the canonical program `A069482.P16588716990720648360` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069482 has offset 1).

The definition of A069482 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+2)²-A000040(n+1)²` (program `A069482.P16588716990720648360`, by `A069482.P16588716990720648360.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A069482.P16588716990720648360

`A000040(n+2)²-A000040(n+1)²`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A069482

/-- `A000040(n+2)²-A000040(n+1)²` -/
def P16588716990720648360.Spec : Prop :=
  ∀ n, P16588716990720648360.a n = A069482 (n + 1)

theorem P16588716990720648360.correct : P16588716990720648360.Spec := by
  intro n
  simp only [A069482, Nat.add_sub_cancel]

end A069482

/-! ## A069482.P8415642478111183155

`Δ[A066872(1+n)]`
-/

namespace A069482.P8415642478111183155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066872 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069482.P8415642478111183155

namespace A069482

/-- `Δ[A066872(1+n)]` -/
def P8415642478111183155.Spec : Prop :=
  ∀ n, P8415642478111183155.a n = A069482 (n + 1)

end A069482

/-! ## A069482.P5695975755547000229

`Δ[Δ[A007504(n)]²]`
-/

namespace A069482.P5695975755547000229
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069482.P5695975755547000229

namespace A069482

/-- `Δ[Δ[A007504(n)]²]` -/
def P5695975755547000229.Spec : Prop :=
  ∀ n, P5695975755547000229.a n = A069482 (n + 1)

end A069482

/-! ## A069482.P5593939119928517133

`Δ[(A001748(n+1)/3)²]`
-/

namespace A069482.P5593939119928517133
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A001748 (n + 1) : ℚ) / 3) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069482.P5593939119928517133

namespace A069482

/-- `Δ[(A001748(n+1)/3)²]` -/
def P5593939119928517133.Spec : Prop :=
  ∀ n, P5593939119928517133.a n = (A069482 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5593939119928517133.correct : P5593939119928517133.Spec := by
  intro n
  simp only [A069482, Nat.add_sub_cancel, A069482.P5593939119928517133.f1, A069482.P5593939119928517133.a, A069482.P16588716990720648360.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069482

/-! ## A069482.P12818120500360162521

`Δ[(A001749(n+1)/4)²]`
-/

namespace A069482.P12818120500360162521
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A001749 (n + 1) : ℚ) / 4) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A069482.P12818120500360162521

namespace A069482

/-- `Δ[(A001749(n+1)/4)²]` -/
def P12818120500360162521.Spec : Prop :=
  ∀ n, P12818120500360162521.a n = (A069482 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12818120500360162521.correct : P12818120500360162521.Spec := by
  intro n
  simp only [A069482, Nat.add_sub_cancel, A069482.P12818120500360162521.f1, A069482.P12818120500360162521.a, A069482.P16588716990720648360.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069482

/-! ## A069482.P7594219320835883589

`A040000(n)*A124434(n+1)`
-/

namespace A069482.P7594219320835883589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A124434 (n + 1)

end

end A069482.P7594219320835883589

namespace A069482

/-- `A040000(n)*A124434(n+1)` -/
def P7594219320835883589.Spec : Prop :=
  ∀ n, P7594219320835883589.a n = A069482 (n + 1)

end A069482

/-! ## A069482.P8293337068943912094

`Δ[∪[A042988(n), A042990(n)]²]`
-/

namespace A069482.P8293337068943912094
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042988 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042990 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A069482.P8293337068943912094

namespace A069482

/-- `Δ[∪[A042988(n), A042990(n)]²]` -/
def P8293337068943912094.Spec : Prop :=
  ∀ n, P8293337068943912094.a n = A069482 (n + 1)

end A069482

/-! ## A069482.P18314406063755096741

`A291463(n+1)+A048852(n+1)`
-/

namespace A069482.P18314406063755096741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291463 (n + 1) + A048852 (n + 1)

end

end A069482.P18314406063755096741

namespace A069482

/-- `A291463(n+1)+A048852(n+1)` -/
def P18314406063755096741.Spec : Prop :=
  ∀ n, P18314406063755096741.a n = A069482 (n + 1)

end A069482

/-! ## A069482.P5675765209717028045

`A001248(n+1)-A064051(n+1)`
-/

namespace A069482.P5675765209717028045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1) - A064051 (n + 1)

end

end A069482.P5675765209717028045

namespace A069482

/-- `A001248(n+1)-A064051(n+1)` -/
def P5675765209717028045.Spec : Prop :=
  ∀ n, P5675765209717028045.a n = A069482 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5675765209717028045.correct : P5675765209717028045.Spec := by
  intro n
  simp only [A069482, Nat.add_sub_cancel, A069482.P5675765209717028045.a, A069482.P16588716990720648360.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a, A064051, A064051.P2085852738222052740.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069482

/-! ## A069482.P2002743243909890564

`A069484(n+1)-A079704(n+1)`
-/

namespace A069482.P2002743243909890564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069484 (n + 1) - A079704 (n + 1)

end

end A069482.P2002743243909890564

namespace A069482

/-- `A069484(n+1)-A079704(n+1)` -/
def P2002743243909890564.Spec : Prop :=
  ∀ n, P2002743243909890564.a n = A069482 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2002743243909890564.correct : P2002743243909890564.Spec := by
  intro n
  simp only [A069482, Nat.add_sub_cancel, A069482.P2002743243909890564.a, A069482.P16588716990720648360.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A069484, A069484.P10584348183158188878.a, A079704, A079704.P2518524558801344655.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069482

/-! ## A069482.P7846391399374985285

`A143928(n+1)-A069484(n+1)`
-/

namespace A069482.P7846391399374985285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143928 (n + 1) - A069484 (n + 1)

end

end A069482.P7846391399374985285

namespace A069482

/-- `A143928(n+1)-A069484(n+1)` -/
def P7846391399374985285.Spec : Prop :=
  ∀ n, P7846391399374985285.a n = A069482 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7846391399374985285.correct : P7846391399374985285.Spec := by
  intro n
  simp only [A069482, Nat.add_sub_cancel, A069482.P7846391399374985285.a, A069482.P16588716990720648360.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A069484, A069484.P10584348183158188878.a, A143928, A143928.P14190391261956861434.a, A079704, A079704.P2518524558801344655.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069482

/-! ## A069482.P17633424700028383685

`A261465(n+1)-A036689(n+1)`
-/

namespace A069482.P17633424700028383685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261465 (n + 1) - A036689 (n + 1)

end

end A069482.P17633424700028383685

namespace A069482

/-- `A261465(n+1)-A036689(n+1)` -/
def P17633424700028383685.Spec : Prop :=
  ∀ n, P17633424700028383685.a n = A069482 (n + 1)

end A069482

/-! ## A069482.P10582222846766580308

`A349660(n+1)-A036690(n+1)`
-/

namespace A069482.P10582222846766580308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349660 (n + 1) - A036690 (n + 1)

end

end A069482.P10582222846766580308

namespace A069482

/-- `A349660(n+1)-A036690(n+1)` -/
def P10582222846766580308.Spec : Prop :=
  ∀ n, P10582222846766580308.a n = A069482 (n + 1)

end A069482

/-! ## A069482.P13296641641084423582

`A001043(n+1)*A001223(n+1)`
-/

namespace A069482.P13296641641084423582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1) * A001223 (n + 1)

end

end A069482.P13296641641084423582

namespace A069482

/-- `A001043(n+1)*A001223(n+1)` -/
def P13296641641084423582.Spec : Prop :=
  ∀ n, P13296641641084423582.a n = A069482 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13296641641084423582.correct : P13296641641084423582.Spec := by
  intro n
  simp only [A069482, Nat.add_sub_cancel, A069482.P13296641641084423582.a, A069482.P16588716990720648360.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001043, A001043.P18269783162673735460.a, A001223, A001223.P5034056745985311719.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069482

/-! ## A069482.P9941626000208667819

`A066872(n+2)-A066872(n+1)`
-/

namespace A069482.P9941626000208667819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066872 (n + 2) - A066872 (n + 1)

end

end A069482.P9941626000208667819

namespace A069482

/-- `A066872(n+2)-A066872(n+1)` -/
def P9941626000208667819.Spec : Prop :=
  ∀ n, P9941626000208667819.a n = A069482 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9941626000208667819.correct : P9941626000208667819.Spec := by
  intro n
  simp only [A069482, Nat.add_sub_cancel, A069482.P9941626000208667819.a, A069482.P16588716990720648360.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A066872, A066872.P16166098773502812344.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069482

/-! ## A069482.P9325876871950788658

`A069487(n+1)/A006094(n+1)`
-/

namespace A069482.P9325876871950788658
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069487 (n + 1) : ℚ) / (A006094 (n + 1) : ℚ)

end

end A069482.P9325876871950788658

namespace A069482

/-- `A069487(n+1)/A006094(n+1)` -/
def P9325876871950788658.Spec : Prop :=
  ∀ n, P9325876871950788658.a n = (A069482 (n + 1) : ℚ)

end A069482

/-! ## A069482.P12071323769452160814

`A276963(n+1)/A069484(n+1)`
-/

namespace A069482.P12071323769452160814
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276963 (n + 1) : ℚ) / (A069484 (n + 1) : ℚ)

end

end A069482.P12071323769452160814

namespace A069482

/-- `A276963(n+1)/A069484(n+1)` -/
def P12071323769452160814.Spec : Prop :=
  ∀ n, P12071323769452160814.a n = (A069482 (n + 1) : ℚ)

end A069482

/-! ## A069482.P9213036412247838236

`gcd(A069487(n+1), A276963(n+1))`
-/

namespace A069482.P9213036412247838236
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A069487 (n + 1)) (A276963 (n + 1))

end

end A069482.P9213036412247838236

namespace A069482

/-- `gcd(A069487(n+1), A276963(n+1))` -/
def P9213036412247838236.Spec : Prop :=
  ∀ n, (P9213036412247838236.a n : ℤ) = A069482 (n + 1)

end A069482

/-! ## A069482.P2269967737439908289

`A001223(n+1)+A349660(n+1)-A352851(n+1)`
-/

namespace A069482.P2269967737439908289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1) + (A349660 (n + 1) - A352851 (n + 1))

end

end A069482.P2269967737439908289

namespace A069482

/-- `A001223(n+1)+A349660(n+1)-A352851(n+1)` -/
def P2269967737439908289.Spec : Prop :=
  ∀ n, P2269967737439908289.a n = A069482 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2269967737439908289.correct : P2269967737439908289.Spec := by
  intro n
  simp only [A069482, Nat.add_sub_cancel, A069482.P2269967737439908289.a, A069482.P16588716990720648360.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A349660, A349660.P9981326327431548497.a, A352851, A352851.P9611710498335111080.a, A001248, A001248.P16278241061688229202.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069482

/-! ## A069482.P4607049018501043251

`(A014690(n+1)+A014689(n+1))*A001223(n+1)`
-/

namespace A069482.P4607049018501043251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014690 (n + 1) + A014689 (n + 1)) * A001223 (n + 1)

end

end A069482.P4607049018501043251

namespace A069482

/-- `(A014690(n+1)+A014689(n+1))*A001223(n+1)` -/
def P4607049018501043251.Spec : Prop :=
  ∀ n, P4607049018501043251.a n = A069482 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4607049018501043251.correct : P4607049018501043251.Spec := by
  intro n
  simp only [A069482, Nat.add_sub_cancel, A069482.P4607049018501043251.a, A069482.P16588716990720648360.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A014689, A014689.P6286543075765329050.a, A014690, A014690.P15659938011012629912.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069482

/-! ## A069482.P11875678122156372561

`Δ[p?[comp[n²]]²]`
-/

namespace A069482.P11875678122156372561
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A069482.P11875678122156372561

namespace A069482

/-- `Δ[p?[comp[n²]]²]` -/
def P11875678122156372561.Spec : Prop :=
  ∀ n, P11875678122156372561.a n = A069482 (n + 1)

end A069482

/-!
# A069483: Largest prime factor of prime(n+1)^2 - prime(n)^2.

The programs for A069483, the canonical program `A069483.P18068761225960219392` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069483 has offset 1).

The definition of A069483 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069483.P18068761225960219392

`A006530(A069482(n+1))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A069483

/-- `A006530(A069482(n+1))` -/
def P18068761225960219392.Spec : Prop :=
  ∀ n, P18068761225960219392.a n = A069483 (n + 1)

theorem P18068761225960219392.correct : P18068761225960219392.Spec := by
  intro n
  simp only [A069483, Nat.add_sub_cancel]

end A069483

/-! ## A069483.P9293078525352461898

`A111089(A124434(n+1))`
-/

namespace A069483.P9293078525352461898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111089 (A124434 (n + 1)).toNat

end

end A069483.P9293078525352461898

namespace A069483

/-- `A111089(A124434(n+1))` -/
def P9293078525352461898.Spec : Prop :=
  ∀ n, P9293078525352461898.a n = A069483 (n + 1)

end A069483

/-!
# A069484: a(n) = prime(n+1)^2 + prime(n)^2.

The programs for A069484, the canonical program `A069484.P10584348183158188878` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069484 has offset 1).

The definition of A069484 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+2)²+A000040(n+1)²` (program `A069484.P10584348183158188878`, by `A069484.P10584348183158188878.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A069484.P12309562123868272033

`A048851(n+2)`
-/

namespace A069484.P12309562123868272033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048851 (n + 2)

end

end A069484.P12309562123868272033

namespace A069484

/-- `A048851(n+2)` -/
def P12309562123868272033.Spec : Prop :=
  ∀ n, P12309562123868272033.a n = A069484 (n + 1)

end A069484

/-! ## A069484.P4107524066905152986

`A001248(n+2)+A001248(n+1)`
-/

namespace A069484.P4107524066905152986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 2) + A001248 (n + 1)

end

end A069484.P4107524066905152986

namespace A069484

/-- `A001248(n+2)+A001248(n+1)` -/
def P4107524066905152986.Spec : Prop :=
  ∀ n, P4107524066905152986.a n = A069484 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4107524066905152986.correct : P4107524066905152986.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069484] [A069484.P4107524066905152986.a, A069484.P10584348183158188878.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a]

end A069484

/-! ## A069484.P12764141373660260897

`A000040(n+1)²+A000040(n+2)²`
-/

namespace A069484.P12764141373660260897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) ^ 2 + A000040 (n + 2) ^ 2

end

end A069484.P12764141373660260897

namespace A069484

/-- `A000040(n+1)²+A000040(n+2)²` -/
def P12764141373660260897.Spec : Prop :=
  ∀ n, P12764141373660260897.a n = A069484 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P12764141373660260897.correct : P12764141373660260897.Spec := by
  intro n
  simp only [A069484, Nat.add_sub_cancel, A069484.P12764141373660260897.a, A069484.P10584348183158188878.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A069484

/-! ## A069484.P10584348183158188878

`A000040(n+2)²+A000040(n+1)²`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A069484

/-- `A000040(n+2)²+A000040(n+1)²` -/
def P10584348183158188878.Spec : Prop :=
  ∀ n, P10584348183158188878.a n = A069484 (n + 1)

theorem P10584348183158188878.correct : P10584348183158188878.Spec := by
  intro n
  simp only [A069484, Nat.add_sub_cancel]

end A069484

/-! ## A069484.P14756106155526599629

`A076821(n+1)+A069486(n+1)`
-/

namespace A069484.P14756106155526599629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076821 (n + 1) + A069486 (n + 1)

end

end A069484.P14756106155526599629

namespace A069484

/-- `A076821(n+1)+A069486(n+1)` -/
def P14756106155526599629.Spec : Prop :=
  ∀ n, P14756106155526599629.a n = A069484 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14756106155526599629.correct : P14756106155526599629.Spec := by
  intro n
  simp only [A069484, Nat.add_sub_cancel, A069484.P14756106155526599629.a, A069484.P10584348183158188878.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A069486, A069486.P4196932283638993766.a, A076821, A076821.P15340504469380767190.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069484

/-! ## A069484.P15993383505279498956

`A079704(n+1)+A069482(n+1)`
-/

namespace A069484.P15993383505279498956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079704 (n + 1) + A069482 (n + 1)

end

end A069484.P15993383505279498956

namespace A069484

/-- `A079704(n+1)+A069482(n+1)` -/
def P15993383505279498956.Spec : Prop :=
  ∀ n, P15993383505279498956.a n = A069484 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15993383505279498956.correct : P15993383505279498956.Spec := by
  intro n
  simp only [A069484, Nat.add_sub_cancel, A069484.P15993383505279498956.a, A069484.P10584348183158188878.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A069482, A069482.P16588716990720648360.a, A079704, A079704.P2518524558801344655.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069484

/-! ## A069484.P11821705121331086864

`A261465(n+1)+A036690(n+1)`
-/

namespace A069484.P11821705121331086864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261465 (n + 1) + A036690 (n + 1)

end

end A069484.P11821705121331086864

namespace A069484

/-- `A261465(n+1)+A036690(n+1)` -/
def P11821705121331086864.Spec : Prop :=
  ∀ n, P11821705121331086864.a n = A069484 (n + 1)

end A069484

/-! ## A069484.P16295113969794835562

`A349660(n+1)+A036689(n+1)`
-/

namespace A069484.P16295113969794835562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349660 (n + 1) + A036689 (n + 1)

end

end A069484.P16295113969794835562

namespace A069484

/-- `A349660(n+1)+A036689(n+1)` -/
def P16295113969794835562.Spec : Prop :=
  ∀ n, P16295113969794835562.a n = A069484 (n + 1)

end A069484

/-! ## A069484.P5242749549120818189

`A079705(n+1)-A064051(n+1)`
-/

namespace A069484.P5242749549120818189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079705 (n + 1) - A064051 (n + 1)

end

end A069484.P5242749549120818189

namespace A069484

/-- `A079705(n+1)-A064051(n+1)` -/
def P5242749549120818189.Spec : Prop :=
  ∀ n, P5242749549120818189.a n = A069484 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5242749549120818189.correct : P5242749549120818189.Spec := by
  intro n
  simp only [A069484, Nat.add_sub_cancel, A069484.P5242749549120818189.a, A069484.P10584348183158188878.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A064051, A064051.P2085852738222052740.a, A079705, A079705.P5346247359754052354.a, A001248, A001248.P16278241061688229202.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069484

/-! ## A069484.P14929368953367498270

`A084920(n+1)+A066872(n+2)`
-/

namespace A069484.P14929368953367498270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084920 (n + 1) + A066872 (n + 2)

end

end A069484.P14929368953367498270

namespace A069484

/-- `A084920(n+1)+A066872(n+2)` -/
def P14929368953367498270.Spec : Prop :=
  ∀ n, P14929368953367498270.a n = A069484 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14929368953367498270.correct : P14929368953367498270.Spec := by
  intro n
  simp only [A069484, Nat.add_sub_cancel, A069484.P14929368953367498270.a, A069484.P10584348183158188878.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A066872, A066872.P16166098773502812344.a, A084920, A084920.P13392903182497119137.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069484

/-! ## A069484.P9887449722075890572

`A143928(n+1)-A069482(n+1)`
-/

namespace A069484.P9887449722075890572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143928 (n + 1) - A069482 (n + 1)

end

end A069484.P9887449722075890572

namespace A069484

/-- `A143928(n+1)-A069482(n+1)` -/
def P9887449722075890572.Spec : Prop :=
  ∀ n, P9887449722075890572.a n = A069484 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9887449722075890572.correct : P9887449722075890572.Spec := by
  intro n
  simp only [A069484, Nat.add_sub_cancel, A069484.P9887449722075890572.a, A069484.P10584348183158188878.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A069482, A069482.P16588716990720648360.a, A143928, A143928.P14190391261956861434.a, A079704, A079704.P2518524558801344655.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069484

/-! ## A069484.P488644667635260279

`A276963(n+1)/A069482(n+1)`
-/

namespace A069484.P488644667635260279
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276963 (n + 1) : ℚ) / (A069482 (n + 1) : ℚ)

end

end A069484.P488644667635260279

namespace A069484

/-- `A276963(n+1)/A069482(n+1)` -/
def P488644667635260279.Spec : Prop :=
  ∀ n, P488644667635260279.a n = (A069484 (n + 1) : ℚ)

end A069484

/-! ## A069484.P17579858642187044841

`gcd(A133537(n+1), A276963(n+1))`
-/

namespace A069484.P17579858642187044841
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A133537 (n + 1)) (A276963 (n + 1))

end

end A069484.P17579858642187044841

namespace A069484

/-- `gcd(A133537(n+1), A276963(n+1))` -/
def P17579858642187044841.Spec : Prop :=
  ∀ n, (P17579858642187044841.a n : ℤ) = A069484 (n + 1)

end A069484

/-! ## A069484.P10446915122920900547

`A133529(n+1)-A215848(n+1)²`
-/

namespace A069484.P10446915122920900547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133529 (n + 1) - A215848 (n + 1) ^ 2

end

end A069484.P10446915122920900547

namespace A069484

/-- `A133529(n+1)-A215848(n+1)²` -/
def P10446915122920900547.Spec : Prop :=
  ∀ n, P10446915122920900547.a n = A069484 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10446915122920900547.correct : P10446915122920900547.Spec := by
  intro n
  simp only [A069484, Nat.add_sub_cancel, A069484.P10446915122920900547.a, A069484.P10584348183158188878.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A133529, A133529.P6726527200779118077.a, A215848, A215848.P17068717743202425727.a, A001248, A001248.P16278241061688229202.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069484

/-! ## A069484.P14863495234892990015

`A084920(n+1)+2*A066885(n+2)`
-/

namespace A069484.P14863495234892990015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084920 (n + 1) + 2 * A066885 (n + 2)

end

end A069484.P14863495234892990015

namespace A069484

/-- `A084920(n+1)+2*A066885(n+2)` -/
def P14863495234892990015.Spec : Prop :=
  ∀ n, P14863495234892990015.a n = A069484 (n + 1)

end A069484

/-! ## A069484.P9924274636745135560

`A065091(n+1)²+A273960(n+1)²`
-/

namespace A069484.P9924274636745135560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1) ^ 2 + A273960 (n + 1) ^ 2

end

end A069484.P9924274636745135560

namespace A069484

/-- `A065091(n+1)²+A273960(n+1)²` -/
def P9924274636745135560.Spec : Prop :=
  ∀ n, P9924274636745135560.a n = A069484 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9924274636745135560.correct : P9924274636745135560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069484] [A069484.P9924274636745135560.a, A069484.P10584348183158188878.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a, A273960, A273960.P15155789231442252926.a]

end A069484

/-! ## A069484.P1830521664523197198

`sqrt(A030514(n+1))+A065091(n+1)²`
-/

namespace A069484.P1830521664523197198
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A030514 (n + 1) : ℝ) + (A065091 (n + 1) ^ 2 : ℝ)

end

end A069484.P1830521664523197198

namespace A069484

/-- `sqrt(A030514(n+1))+A065091(n+1)²` -/
def P1830521664523197198.Spec : Prop :=
  ∀ n, P1830521664523197198.a n = (A069484 (n + 1) : ℝ)

end A069484

/-! ## A069484.P7558413027228209450

`A349660(n+1)+A352851(n+1)-A001043(n+1)`
-/

namespace A069484.P7558413027228209450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349660 (n + 1) + (A352851 (n + 1) - A001043 (n + 1))

end

end A069484.P7558413027228209450

namespace A069484

/-- `A349660(n+1)+A352851(n+1)-A001043(n+1)` -/
def P7558413027228209450.Spec : Prop :=
  ∀ n, P7558413027228209450.a n = A069484 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7558413027228209450.correct : P7558413027228209450.Spec := by
  intro n
  simp only [A069484, Nat.add_sub_cancel, A069484.P7558413027228209450.a, A069484.P10584348183158188878.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001043, A001043.P18269783162673735460.a, A349660, A349660.P9981326327431548497.a, A352851, A352851.P9611710498335111080.a, A001248, A001248.P16278241061688229202.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069484

/-! ## A069484.P16158881751626139264

`A066872(n+2)+A006093(n+1)*A008864(n+1)`
-/

namespace A069484.P16158881751626139264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066872 (n + 2) + A006093 (n + 1) * A008864 (n + 1)

end

end A069484.P16158881751626139264

namespace A069484

/-- `A066872(n+2)+A006093(n+1)*A008864(n+1)` -/
def P16158881751626139264.Spec : Prop :=
  ∀ n, P16158881751626139264.a n = A069484 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16158881751626139264.correct : P16158881751626139264.Spec := by
  intro n
  simp only [A069484, Nat.add_sub_cancel, A069484.P16158881751626139264.a, A069484.P10584348183158188878.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A008864, A008864.P9177617808325052279.a, A066872, A066872.P16166098773502812344.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069484

/-! ## A069484.P11525703311108325357

`∑{#}[1, A000040(n+1+#)²]`
-/

namespace A069484.P11525703311108325357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000040 (n + 1 + k) ^ 2

end

end A069484.P11525703311108325357

namespace A069484

/-- `∑{#}[1, A000040(n+1+#)²]` -/
def P11525703311108325357.Spec : Prop :=
  ∀ n, P11525703311108325357.a n = A069484 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P11525703311108325357.correct : P11525703311108325357.Spec := by
  sequence_tactic Tactics.offset_window_closers [A069484] [A069484.P11525703311108325357.f1, A069484.P11525703311108325357.a, A069484.P10584348183158188878.a] []

end A069484

/-!
# A069485: Greatest prime factor of prime(n+1)^2 + prime(n)^2.

The programs for A069485, the canonical program `A069485.P7893629048120254601` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069485 has offset 1).

The definition of A069485 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069485.P7893629048120254601

`A006530(A069484(n+1))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A069485

/-- `A006530(A069484(n+1))` -/
def P7893629048120254601.Spec : Prop :=
  ∀ n, P7893629048120254601.a n = A069485 (n + 1)

theorem P7893629048120254601.correct : P7893629048120254601.Spec := by
  intro n
  simp only [A069485, Nat.add_sub_cancel]

end A069485

/-! ## A069485.P5953689448141319942

`A345931(A048851(n+2))`
-/

namespace A069485.P5953689448141319942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345931 (A048851 (n + 2)).toNat

end

end A069485.P5953689448141319942

namespace A069485

/-- `A345931(A048851(n+2))` -/
def P5953689448141319942.Spec : Prop :=
  ∀ n, P5953689448141319942.a n = A069485 (n + 1)

end A069485

/-! ## A069485.P15670731347756933376

`A002034(A069484(n+1))`
-/

namespace A069485.P15670731347756933376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (A069484 (n + 1)).toNat

end

end A069485.P15670731347756933376

namespace A069485

/-- `A002034(A069484(n+1))` -/
def P15670731347756933376.Spec : Prop :=
  ∀ n, P15670731347756933376.a n = A069485 (n + 1)

end A069485

/-! ## A069485.P8246337508799779412

`A025492(A048851(n+2))`
-/

namespace A069485.P8246337508799779412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025492 (A048851 (n + 2)).toNat

end

end A069485.P8246337508799779412

namespace A069485

/-- `A025492(A048851(n+2))` -/
def P8246337508799779412.Spec : Prop :=
  ∀ n, P8246337508799779412.a n = A069485 (n + 1)

end A069485

/-!
# A069486: a(n) = 2*prime(n)*prime(n+1).

The programs for A069486, the canonical program `A069486.P4196932283638993766` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069486 has offset 1).

The definition of A069486 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*A000040(n+1)*A000040(n+2)` (program `A069486.P4196932283638993766`, by `A069486.P4196932283638993766.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A069486.P4196932283638993766

`2*A000040(n+1)*A000040(n+2)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A069486

/-- `2*A000040(n+1)*A000040(n+2)` -/
def P4196932283638993766.Spec : Prop :=
  ∀ n, P4196932283638993766.a n = A069486 (n + 1)

theorem P4196932283638993766.correct : P4196932283638993766.Spec := by
  intro n
  simp only [A069486, Nat.add_sub_cancel]

end A069486

/-! ## A069486.P8812361772888450184

`2*p?[2*n+1]*p?[floor(2/acot(n))+1]`
-/

namespace A069486.P8812361772888450184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / SequenceMachineLib.acot (n : ℝ)⌋ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) * f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n))

end

end A069486.P8812361772888450184

namespace A069486

/-- `2*p?[2*n+1]*p?[floor(2/acot(n))+1]` -/
def P8812361772888450184.Spec : Prop :=
  ∀ n, P8812361772888450184.a n = A069486 (n + 1)

end A069486

/-! ## A069486.P3441865220721385999

`4*p?[round(8*n/7)]*p?[2*n+1]/2`
-/

namespace A069486.P3441865220721385999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) * ((f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℚ) / 2)

end

end A069486.P3441865220721385999

namespace A069486

/-- `4*p?[round(8*n/7)]*p?[2*n+1]/2` -/
def P3441865220721385999.Spec : Prop :=
  ∀ n, P3441865220721385999.a n = (A069486 (n + 1) : ℚ)

end A069486

/-! ## A069486.P3186840096829834440

`2*A006094(1+n)`
-/

namespace A069486.P3186840096829834440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006094 (1 + n)

end

end A069486.P3186840096829834440

namespace A069486

/-- `2*A006094(1+n)` -/
def P3186840096829834440.Spec : Prop :=
  ∀ n, P3186840096829834440.a n = A069486 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3186840096829834440.correct : P3186840096829834440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069486] [A069486.P3186840096829834440.a, A069486.P4196932283638993766.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006094, A006094.P10257567645245129766.a]

end A069486

/-! ## A069486.P908158206132211945

`2*sqrt(A166329(1+n))`
-/

namespace A069486.P908158206132211945
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * Real.sqrt (A166329 (1 + n) : ℝ)

end

end A069486.P908158206132211945

namespace A069486

/-- `2*sqrt(A166329(1+n))` -/
def P908158206132211945.Spec : Prop :=
  ∀ n, P908158206132211945.a n = (A069486 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P908158206132211945.correct : P908158206132211945.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069486] [A069486.P908158206132211945.a, A069486.P4196932283638993766.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A166329, A166329.P12394964810192710211.a, A006094, A006094.P10257567645245129766.a]

end A069486

/-! ## A069486.P6170228060272186699

`A006094(n+1)+A006094(n+1)`
-/

namespace A069486.P6170228060272186699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006094 (n + 1) + A006094 (n + 1)

end

end A069486.P6170228060272186699

namespace A069486

/-- `A006094(n+1)+A006094(n+1)` -/
def P6170228060272186699.Spec : Prop :=
  ∀ n, P6170228060272186699.a n = A069486 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6170228060272186699.correct : P6170228060272186699.Spec := by
  intro n
  simp only [A069486, Nat.add_sub_cancel, A069486.P6170228060272186699.a, A069486.P4196932283638993766.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006094, A006094.P10257567645245129766.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069486

/-! ## A069486.P2530860722195567903

`A123134(n+1)+A037166(n+1)`
-/

namespace A069486.P2530860722195567903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123134 (n + 1) + A037166 (n + 1)

end

end A069486.P2530860722195567903

namespace A069486

/-- `A123134(n+1)+A037166(n+1)` -/
def P2530860722195567903.Spec : Prop :=
  ∀ n, P2530860722195567903.a n = A069486 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2530860722195567903.correct : P2530860722195567903.Spec := by
  intro n
  simp only [A069486, Nat.add_sub_cancel, A069486.P2530860722195567903.a, A069486.P4196932283638993766.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A037166, A037166.P14619227700024520226.a, A123134, A123134.P1141730384481929553.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069486

/-! ## A069486.P13170947662513827731

`A126199(n+1)+A037165(n+1)`
-/

namespace A069486.P13170947662513827731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126199 (n + 1) + A037165 (n + 1)

end

end A069486.P13170947662513827731

namespace A069486

/-- `A126199(n+1)+A037165(n+1)` -/
def P13170947662513827731.Spec : Prop :=
  ∀ n, P13170947662513827731.a n = A069486 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13170947662513827731.correct : P13170947662513827731.Spec := by
  intro n
  simp only [A069486, Nat.add_sub_cancel, A069486.P13170947662513827731.a, A069486.P4196932283638993766.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A037165, A037165.P6513622621090832271.a, A126199, A126199.P9184133218425217126.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069486

/-! ## A069486.P1963870517685703091

`A345727(n+1)+A037167(n+1)`
-/

namespace A069486.P1963870517685703091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345727 (n + 1) + A037167 (n + 1)

end

end A069486.P1963870517685703091

namespace A069486

/-- `A345727(n+1)+A037167(n+1)` -/
def P1963870517685703091.Spec : Prop :=
  ∀ n, P1963870517685703091.a n = A069486 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1963870517685703091.correct : P1963870517685703091.Spec := by
  intro n
  simp only [A069486, Nat.add_sub_cancel, A069486.P1963870517685703091.a, A069486.P4196932283638993766.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A037167, A037167.P4374457487449018136.a, A345727, A345727.P3884411863800253257.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069486

/-! ## A069486.P5663143973594603696

`A292926(n+1)+A111071(n+1)`
-/

namespace A069486.P5663143973594603696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292926 (n + 1) + A111071 (n + 1)

end

end A069486.P5663143973594603696

namespace A069486

/-- `A292926(n+1)+A111071(n+1)` -/
def P5663143973594603696.Spec : Prop :=
  ∀ n, P5663143973594603696.a n = A069486 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5663143973594603696.correct : P5663143973594603696.Spec := by
  intro n
  simp only [A069486, Nat.add_sub_cancel, A069486.P5663143973594603696.a, A069486.P4196932283638993766.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A111071, A111071.P17768111592594357772.a, A292926, A292926.P2687136301656224397.a, A006094, A006094.P10257567645245129766.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069486

/-! ## A069486.P12853613567771795488

`A069484(n+1)-A076821(n+1)`
-/

namespace A069486.P12853613567771795488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069484 (n + 1) - A076821 (n + 1)

end

end A069486.P12853613567771795488

namespace A069486

/-- `A069484(n+1)-A076821(n+1)` -/
def P12853613567771795488.Spec : Prop :=
  ∀ n, P12853613567771795488.a n = A069486 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12853613567771795488.correct : P12853613567771795488.Spec := by
  intro n
  simp only [A069486, Nat.add_sub_cancel, A069486.P12853613567771795488.a, A069486.P4196932283638993766.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A069484, A069484.P10584348183158188878.a, A076821, A076821.P15340504469380767190.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069486

/-! ## A069486.P7665519123643880567

`A065091(n+1)*A100484(n+1)`
-/

namespace A069486.P7665519123643880567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1) * A100484 (n + 1)

end

end A069486.P7665519123643880567

namespace A069486

/-- `A065091(n+1)*A100484(n+1)` -/
def P7665519123643880567.Spec : Prop :=
  ∀ n, P7665519123643880567.a n = A069486 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7665519123643880567.correct : P7665519123643880567.Spec := by
  intro n
  simp only [A069486, Nat.add_sub_cancel, A069486.P7665519123643880567.a, A069486.P4196932283638993766.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a, A100484, A100484.P9678625670825099636.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069486

/-! ## A069486.P9962901576187886293

`A357679(n+2)-A109805(n+1)`
-/

namespace A069486.P9962901576187886293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357679 (n + 2) - A109805 (n + 1)

end

end A069486.P9962901576187886293

namespace A069486

/-- `A357679(n+2)-A109805(n+1)` -/
def P9962901576187886293.Spec : Prop :=
  ∀ n, P9962901576187886293.a n = A069486 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9962901576187886293.correct : P9962901576187886293.Spec := by
  intro n
  simp only [A069486, Nat.add_sub_cancel, A069486.P9962901576187886293.a, A069486.P4196932283638993766.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A109805, A109805.P801713514141343163.a, A357679, A357679.P10693997046708946195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069486

/-! ## A069486.P13316959609638813695

`A023523(n+2)+A023515(n+2)`
-/

namespace A069486.P13316959609638813695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023523 (n + 2) + A023515 (n + 2)

end

end A069486.P13316959609638813695

namespace A069486

/-- `A023523(n+2)+A023515(n+2)` -/
def P13316959609638813695.Spec : Prop :=
  ∀ n, P13316959609638813695.a n = A069486 (n + 1)

end A069486

/-! ## A069486.P7549165241152484275

`A001747(n+2)*A065091(n+1)`
-/

namespace A069486.P7549165241152484275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001747 (n + 2) * A065091 (n + 1)

end

end A069486.P7549165241152484275

namespace A069486

/-- `A001747(n+2)*A065091(n+1)` -/
def P7549165241152484275.Spec : Prop :=
  ∀ n, P7549165241152484275.a n = A069486 (n + 1)

end A069486

/-! ## A069486.P12126012606454490021

`A000040(n+1)*A100484(n+2)`
-/

namespace A069486.P12126012606454490021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A100484 (n + 2)

end

end A069486.P12126012606454490021

namespace A069486

/-- `A000040(n+1)*A100484(n+2)` -/
def P12126012606454490021.Spec : Prop :=
  ∀ n, P12126012606454490021.a n = A069486 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12126012606454490021.correct : P12126012606454490021.Spec := by
  intro n
  simp only [A069486, Nat.add_sub_cancel, A069486.P12126012606454490021.a, A069486.P4196932283638993766.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A100484, A100484.P9678625670825099636.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069486

/-! ## A069486.P14104958899622690168

`A000040(n+2)*A001747(n+2)`
-/

namespace A069486.P14104958899622690168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) * A001747 (n + 2)

end

end A069486.P14104958899622690168

namespace A069486

/-- `A000040(n+2)*A001747(n+2)` -/
def P14104958899622690168.Spec : Prop :=
  ∀ n, P14104958899622690168.a n = A069486 (n + 1)

end A069486

/-! ## A069486.P2132035153864249512

`A001747(n+2)*A006005(n+2)`
-/

namespace A069486.P2132035153864249512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001747 (n + 2) * A006005 (n + 2)

end

end A069486.P2132035153864249512

namespace A069486

/-- `A001747(n+2)*A006005(n+2)` -/
def P2132035153864249512.Spec : Prop :=
  ∀ n, P2132035153864249512.a n = A069486 (n + 1)

end A069486

/-! ## A069486.P11781650419095915940

`A008578(n+2)*A100484(n+2)`
-/

namespace A069486.P11781650419095915940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2) * A100484 (n + 2)

end

end A069486.P11781650419095915940

namespace A069486

/-- `A008578(n+2)*A100484(n+2)` -/
def P11781650419095915940.Spec : Prop :=
  ∀ n, P11781650419095915940.a n = A069486 (n + 1)

end A069486

/-! ## A069486.P8861162371163733187

`A100484(n+2)*A182986(n+2)`
-/

namespace A069486.P8861162371163733187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 2) * A182986 (n + 2)

end

end A069486.P8861162371163733187

namespace A069486

/-- `A100484(n+2)*A182986(n+2)` -/
def P8861162371163733187.Spec : Prop :=
  ∀ n, P8861162371163733187.a n = A069486 (n + 1)

end A069486

/-!
# A069487: Areas of Pythagorean triangles (A069482, A069484, A069486).

The programs for A069487, the canonical program `A069487.P13320891053902283797` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069487 has offset 1).

The definition of A069487 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069487.P13320891053902283797

`A030078(n+2)*A000040(n+1)-A000040(n+2)*A030078(n+1)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A069487

/-- `A030078(n+2)*A000040(n+1)-A000040(n+2)*A030078(n+1)` -/
def P13320891053902283797.Spec : Prop :=
  ∀ n, P13320891053902283797.a n = A069487 (n + 1)

theorem P13320891053902283797.correct : P13320891053902283797.Spec := by
  intro n
  simp only [A069487, Nat.add_sub_cancel]

end A069487

/-! ## A069487.P3714046976594836179

`A000040(n+1)*A127917(n+2)-A127917(n+1)*A000040(n+2)`
-/

namespace A069487.P3714046976594836179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A127917 (n + 2) - A127917 (n + 1) * A000040 (n + 2)

end

end A069487.P3714046976594836179

namespace A069487

/-- `A000040(n+1)*A127917(n+2)-A127917(n+1)*A000040(n+2)` -/
def P3714046976594836179.Spec : Prop :=
  ∀ n, P3714046976594836179.a n = A069487 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3714046976594836179.correct : P3714046976594836179.Spec := by
  intro n
  simp only [A069487, Nat.add_sub_cancel, A069487.P3714046976594836179.a, A069487.P13320891053902283797.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030078, A030078.P13819432151207990454.a, A127917, A127917.P3075272387178552324.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069487

/-! ## A069487.P15953909537570024087

`A000040(n+2)^3*A000040(n+1)-A000040(n+2)*A000040(n+1)^3`
-/

namespace A069487.P15953909537570024087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) ^ 3 * A000040 (n + 1) - A000040 (n + 2) * A000040 (n + 1) ^ 3

end

end A069487.P15953909537570024087

namespace A069487

/-- `A000040(n+2)^3*A000040(n+1)-A000040(n+2)*A000040(n+1)^3` -/
def P15953909537570024087.Spec : Prop :=
  ∀ n, P15953909537570024087.a n = A069487 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15953909537570024087.correct : P15953909537570024087.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069487] [A069487.P15953909537570024087.a, A069487.P13320891053902283797.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030078, A030078.P13819432151207990454.a]

end A069487

/-! ## A069487.P9470206225249987264

`A006094(1+n)*A069482(n+1)`
-/

namespace A069487.P9470206225249987264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006094 (1 + n) * A069482 (n + 1)

end

end A069487.P9470206225249987264

namespace A069487

/-- `A006094(1+n)*A069482(n+1)` -/
def P9470206225249987264.Spec : Prop :=
  ∀ n, P9470206225249987264.a n = A069487 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9470206225249987264.correct : P9470206225249987264.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A069487] [A069487.P9470206225249987264.a, A069487.P13320891053902283797.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006094, A006094.P10257567645245129766.a, A030078, A030078.P13819432151207990454.a, A069482, A069482.P16588716990720648360.a]

end A069487

/-! ## A069487.P6634547852944065043

`lcm(A006094(n+1), A069482(n+1))`
-/

namespace A069487.P6634547852944065043
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006094 (n + 1)) (A069482 (n + 1))

end

end A069487.P6634547852944065043

namespace A069487

/-- `lcm(A006094(n+1), A069482(n+1))` -/
def P6634547852944065043.Spec : Prop :=
  ∀ n, (P6634547852944065043.a n : ℤ) = A069487 (n + 1)

end A069487

/-! ## A069487.P17363914800581401431

`Δ[Δ[A007504(n)]²]*A006094(n+1)`
-/

namespace A069487.P17363914800581401431
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A006094 (n + 1)

end

end A069487.P17363914800581401431

namespace A069487

/-- `Δ[Δ[A007504(n)]²]*A006094(n+1)` -/
def P17363914800581401431.Spec : Prop :=
  ∀ n, P17363914800581401431.a n = A069487 (n + 1)

end A069487

/-! ## A069487.P9994202436293762191

`(A291463(n+1)+A048852(n+1))*A006094(n+1)`
-/

namespace A069487.P9994202436293762191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A291463 (n + 1) + A048852 (n + 1)) * A006094 (n + 1)

end

end A069487.P9994202436293762191

namespace A069487

/-- `(A291463(n+1)+A048852(n+1))*A006094(n+1)` -/
def P9994202436293762191.Spec : Prop :=
  ∀ n, P9994202436293762191.a n = A069487 (n + 1)

end A069487

/-! ## A069487.P5076470196910257185

`(A291463(n+1)+A069484(n+1))*A291463(n+1)`
-/

namespace A069487.P5076470196910257185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A291463 (n + 1) + A069484 (n + 1)) * A291463 (n + 1)

end

end A069487.P5076470196910257185

namespace A069487

/-- `(A291463(n+1)+A069484(n+1))*A291463(n+1)` -/
def P5076470196910257185.Spec : Prop :=
  ∀ n, P5076470196910257185.a n = A069487 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5076470196910257185.correct : P5076470196910257185.Spec := by
  intro n
  simp only [A069487, Nat.add_sub_cancel, A069487.P5076470196910257185.a, A069487.P13320891053902283797.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030078, A030078.P13819432151207990454.a, A069484, A069484.P10584348183158188878.a, A291463, A291463.P14308935140851577628.a, A001223, A001223.P5034056745985311719.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069487

/-! ## A069487.P14604300863814837818

`(A069484(n+1)-A048852(n+1))*A048852(n+1)`
-/

namespace A069487.P14604300863814837818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A069484 (n + 1) - A048852 (n + 1)) * A048852 (n + 1)

end

end A069487.P14604300863814837818

namespace A069487

/-- `(A069484(n+1)-A048852(n+1))*A048852(n+1)` -/
def P14604300863814837818.Spec : Prop :=
  ∀ n, P14604300863814837818.a n = A069487 (n + 1)

end A069487

/-! ## A069487.P12177814262042495143

`(A066872(n+2)-A066872(n+1))*A006094(n+1)`
-/

namespace A069487.P12177814262042495143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A066872 (n + 2) - A066872 (n + 1)) * A006094 (n + 1)

end

end A069487.P12177814262042495143

namespace A069487

/-- `(A066872(n+2)-A066872(n+1))*A006094(n+1)` -/
def P12177814262042495143.Spec : Prop :=
  ∀ n, P12177814262042495143.a n = A069487 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12177814262042495143.correct : P12177814262042495143.Spec := by
  intro n
  simp only [A069487, Nat.add_sub_cancel, A069487.P12177814262042495143.a, A069487.P13320891053902283797.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006094, A006094.P10257567645245129766.a, A030078, A030078.P13819432151207990454.a, A066872, A066872.P16166098773502812344.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069487

/-! ## A069487.P1377673699492848453

`Δ[A001248(n+1)]*A006094(n+1)`
-/

namespace A069487.P1377673699492848453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A006094 (n + 1)

end

end A069487.P1377673699492848453

namespace A069487

/-- `Δ[A001248(n+1)]*A006094(n+1)` -/
def P1377673699492848453.Spec : Prop :=
  ∀ n, P1377673699492848453.a n = A069487 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1377673699492848453.correct : P1377673699492848453.Spec := by
  intro n
  simp only [A069487, Nat.add_sub_cancel, A069487.P1377673699492848453.f1, A069487.P1377673699492848453.a, A069487.P13320891053902283797.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a, A006094, A006094.P10257567645245129766.a, A030078, A030078.P13819432151207990454.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069487

/-! ## A069487.P4854625159443756398

`Δ[A000040(n+1)²]*A006094(n+1)`
-/

namespace A069487.P4854625159443756398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A006094 (n + 1)

end

end A069487.P4854625159443756398

namespace A069487

/-- `Δ[A000040(n+1)²]*A006094(n+1)` -/
def P4854625159443756398.Spec : Prop :=
  ∀ n, P4854625159443756398.a n = A069487 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4854625159443756398.correct : P4854625159443756398.Spec := by
  intro n
  simp only [A069487, Nat.add_sub_cancel, A069487.P4854625159443756398.f1, A069487.P4854625159443756398.a, A069487.P13320891053902283797.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006094, A006094.P10257567645245129766.a, A030078, A030078.P13819432151207990454.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069487

/-! ## A069487.P15591086958059122730

`Δ[(A040976(n+1)+2)²]*A006094(n+1)`
-/

namespace A069487.P15591086958059122730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A040976 (n + 1) + 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A006094 (n + 1)

end

end A069487.P15591086958059122730

namespace A069487

/-- `Δ[(A040976(n+1)+2)²]*A006094(n+1)` -/
def P15591086958059122730.Spec : Prop :=
  ∀ n, P15591086958059122730.a n = A069487 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15591086958059122730.correct : P15591086958059122730.Spec := by
  intro n
  simp only [A069487, Nat.add_sub_cancel, A069487.P15591086958059122730.f1, A069487.P15591086958059122730.a, A069487.P13320891053902283797.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006094, A006094.P10257567645245129766.a, A030078, A030078.P13819432151207990454.a, A040976, A040976.P11599754272797435513.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069487

/-! ## A069487.P8124643417617910160

`(A291463(n+1)+A048851(n+2))*A291463(n+1)`
-/

namespace A069487.P8124643417617910160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A291463 (n + 1) + A048851 (n + 2)) * A291463 (n + 1)

end

end A069487.P8124643417617910160

namespace A069487

/-- `(A291463(n+1)+A048851(n+2))*A291463(n+1)` -/
def P8124643417617910160.Spec : Prop :=
  ∀ n, P8124643417617910160.a n = A069487 (n + 1)

end A069487

/-! ## A069487.P10858986539652672792

`(A001248(n+2)-A001248(n+1))*A006094(n+1)`
-/

namespace A069487.P10858986539652672792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001248 (n + 2) - A001248 (n + 1)) * A006094 (n + 1)

end

end A069487.P10858986539652672792

namespace A069487

/-- `(A001248(n+2)-A001248(n+1))*A006094(n+1)` -/
def P10858986539652672792.Spec : Prop :=
  ∀ n, P10858986539652672792.a n = A069487 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10858986539652672792.correct : P10858986539652672792.Spec := by
  intro n
  simp only [A069487, Nat.add_sub_cancel, A069487.P10858986539652672792.a, A069487.P13320891053902283797.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a, A006094, A006094.P10257567645245129766.a, A030078, A030078.P13819432151207990454.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069487

/-! ## A069487.P10383880014417714796

`(A048851(n+2)-A048852(n+1))*A048852(n+1)`
-/

namespace A069487.P10383880014417714796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048851 (n + 2) - A048852 (n + 1)) * A048852 (n + 1)

end

end A069487.P10383880014417714796

namespace A069487

/-- `(A048851(n+2)-A048852(n+1))*A048852(n+1)` -/
def P10383880014417714796.Spec : Prop :=
  ∀ n, P10383880014417714796.a n = A069487 (n + 1)

end A069487

/-! ## A069487.P11213118669279098004

`(A030078(n+2)-A251720(n+1))*A000040(n+1)`
-/

namespace A069487.P11213118669279098004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A030078 (n + 2) - A251720 (n + 1)) * A000040 (n + 1)

end

end A069487.P11213118669279098004

namespace A069487

/-- `(A030078(n+2)-A251720(n+1))*A000040(n+1)` -/
def P11213118669279098004.Spec : Prop :=
  ∀ n, P11213118669279098004.a n = A069487 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11213118669279098004.correct : P11213118669279098004.Spec := by
  intro n
  simp only [A069487, Nat.add_sub_cancel, A069487.P11213118669279098004.a, A069487.P13320891053902283797.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030078, A030078.P13819432151207990454.a, A251720, A251720.P7553802040136073168.a, A006094, A006094.P10257567645245129766.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069487

/-! ## A069487.P16526751847092738405

`A000040(n+1)*A069482(n+1)*A000040(n+2)`
-/

namespace A069487.P16526751847092738405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A069482 (n + 1) * A000040 (n + 2)

end

end A069487.P16526751847092738405

namespace A069487

/-- `A000040(n+1)*A069482(n+1)*A000040(n+2)` -/
def P16526751847092738405.Spec : Prop :=
  ∀ n, P16526751847092738405.a n = A069487 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16526751847092738405.correct : P16526751847092738405.Spec := by
  intro n
  simp only [A069487, Nat.add_sub_cancel, A069487.P16526751847092738405.a, A069487.P13320891053902283797.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030078, A030078.P13819432151207990454.a, A069482, A069482.P16588716990720648360.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A069487

/-! ## A069487.P14973441911908191427

`Δ[p?[A000961(n+1)]²]*A006094(n+1)`
-/

namespace A069487.P14973441911908191427
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A006094 (n + 1)

end

end A069487.P14973441911908191427

namespace A069487

/-- `Δ[p?[A000961(n+1)]²]*A006094(n+1)` -/
def P14973441911908191427.Spec : Prop :=
  ∀ n, P14973441911908191427.a n = A069487 (n + 1)

end A069487

/-! ## A069487.P14192767747593005071

`Δ[A001248(n+1)]*A116570(2*n)`
-/

namespace A069487.P14192767747593005071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A116570 (2 * n)

end

end A069487.P14192767747593005071

namespace A069487

/-- `Δ[A001248(n+1)]*A116570(2*n)` -/
def P14192767747593005071.Spec : Prop :=
  ∀ n, P14192767747593005071.a n = A069487 (n + 1)

end A069487

/-!
# A069488: Primes > 100 in which every substring of length 2 is also prime.

The programs for A069488, there is no canonical definition to state claims against.
-/

/-! ## A069488.P8995338122188415459

`p?[A211683(n+1)]`
-/

namespace A069488.P8995338122188415459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A069488.P8995338122188415459

/-! ## A069488.P14925296882043333225

`p?[record[A211683(A324346(n))]]`
-/

namespace A069488.P14925296882043333225
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (A324346 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A069488.P14925296882043333225

/-! ## A069488.P18312208929332739218

`p?[record[A211683(A324347(n))]]`
-/

namespace A069488.P18312208929332739218
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (A324347 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A069488.P18312208929332739218

/-! ## A069488.P8474810933387632944

`p?[record[A211683(A331743(n))]]`
-/

namespace A069488.P8474810933387632944
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (A331743 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A069488.P8474810933387632944

/-! ## A069488.P13679600603872335016

`p?[record[A211683(A331745(n))]]`
-/

namespace A069488.P13679600603872335016
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (A331745 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A069488.P13679600603872335016

/-! ## A069488.P10514555541625505178

`p?[or(1, A211683(A028310(n)))]`
-/

namespace A069488.P10514555541625505178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A211683 (A028310 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A069488.P10514555541625505178

/-! ## A069488.P10767503486863527341

`p?[A211683(A028310(n))-A000007(n)]`
-/

namespace A069488.P10767503486863527341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (A028310 n).toNat - A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A069488.P10767503486863527341

/-! ## A069488.P10833568118629960035

`∩[A030475(n+1), A211683(n+1)]`
-/

namespace A069488.P10833568118629960035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030475 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069488.P10833568118629960035

/-! ## A069488.P12129359393605104615

`∩[A003626(n+1), A211683(n+1)]`
-/

namespace A069488.P12129359393605104615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069488.P12129359393605104615

/-! ## A069488.P15025734997962953118

`∩[A211683(n+1), A296923(n+1)]`
-/

namespace A069488.P15025734997962953118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296923 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069488.P15025734997962953118

/-! ## A069488.P2357979916509053982

`∩[A211683(n+1), A380468(n+1)]`
-/

namespace A069488.P2357979916509053982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069488.P2357979916509053982

/-! ## A069488.P10983549740330580882

`∩[A038618(n+1), A211683(n+1)]`
-/

namespace A069488.P10983549740330580882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069488.P10983549740330580882

/-! ## A069488.P8093768278584255161

`∩[A211683(n+1), A216277(n+1)]`
-/

namespace A069488.P8093768278584255161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069488.P8093768278584255161

/-! ## A069488.P5685364900030896560

`∩[A211683(n+1), A216286(n+1)]`
-/

namespace A069488.P5685364900030896560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216286 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069488.P5685364900030896560

/-! ## A069488.P9739470167621179948

`∩[A009087(n+1), A211683(n+1)]`
-/

namespace A069488.P9739470167621179948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069488.P9739470167621179948

/-! ## A069488.P8046479470342206102

`∩[A211683(n+1), A230359(n+1)]`
-/

namespace A069488.P8046479470342206102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230359 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069488.P8046479470342206102

/-! ## A069488.P12067284774558487835

`∩[A038680(n+1), A211683(n+1)]`
-/

namespace A069488.P12067284774558487835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038680 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069488.P12067284774558487835

/-! ## A069488.P16138094820435337143

`∩[A211683(n+1), A339879(n+1)]`
-/

namespace A069488.P16138094820435337143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339879 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069488.P16138094820435337143

/-! ## A069488.P16571553455811113033

`record[A006530(A211683(n+2))]`
-/

namespace A069488.P16571553455811113033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A211683 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069488.P16571553455811113033

/-! ## A069488.P2264754493801392494

`filter[A211683(n+1), A010051(#)]`
-/

namespace A069488.P2264754493801392494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A069488.P2264754493801392494

/-!
# A069489: Primes > 1000 in which every substring of length 3 is also prime.

The programs for A069489, there is no canonical definition to state claims against.
-/

/-! ## A069489.P4133375075677983610

`p?[A345906(n+1)]`
-/

namespace A069489.P4133375075677983610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345906 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A069489.P4133375075677983610

/-! ## A069489.P6069803524829314406

`p?[record[A345906(A065648(n))]]`
-/

namespace A069489.P6069803524829314406
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345906 (A065648 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A069489.P6069803524829314406

/-! ## A069489.P17365140845804445072

`p?[record[A345906(A106466(n))]]`
-/

namespace A069489.P17365140845804445072
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345906 (A106466 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A069489.P17365140845804445072

/-! ## A069489.P7582533594035565511

`record[A006530(A345906(n+2))]`
-/

namespace A069489.P7582533594035565511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A345906 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069489.P7582533594035565511

/-! ## A069489.P18307843629672451217

`filter[A345906(n+1), A010051(#)]`
-/

namespace A069489.P18307843629672451217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345906 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A069489.P18307843629672451217

/-!
# A069490: Primes > 1000 in which every substring of lengths 2 and 3 are also prime.

The programs for A069490, there is no canonical definition to state claims against.
-/

/-! ## A069490.P4993614826705144423

`∩[A069488(n+1), A069489(n+1)]`
-/

namespace A069490.P4993614826705144423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069488 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069489 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069490.P4993614826705144423

/-! ## A069490.P1836937775368651188

`∩[A069488(n+1), A211684(n+1)]`
-/

namespace A069490.P1836937775368651188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069488 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211684 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069490.P1836937775368651188

/-! ## A069490.P2855807146473884654

`∩[A069489(n+1), A211683(n+1)]`
-/

namespace A069490.P2855807146473884654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069489 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069490.P2855807146473884654

/-! ## A069490.P1427668717479883687

`p?[∩[A211683(n+1), A211684(n+1)]]`
-/

namespace A069490.P1427668717479883687
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211683 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211684 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A069490.P1427668717479883687

/-!
# A069491: a(n) = lcm(1..n) / ((n+1)(n+2)...(n+k)) where k is the largest number which gives an integral value.

The programs for A069491, there is no canonical definition to state claims against.
-/

/-! ## A069491.P6280150712948028724

`A028310(A058312(n+1)%A025558(n+1))`
-/

namespace A069491.P6280150712948028724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (Int.tmod (A058312 (n + 1)) (A025558 (n + 1))).toNat

end

end A069491.P6280150712948028724

/-! ## A069491.P10575991538788550258

`A225650(A003418(n+1)%A025558(n+1))`
-/

namespace A069491.P10575991538788550258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225650 (Int.tmod (A003418 (n + 1)) (A025558 (n + 1))).toNat

end

end A069491.P10575991538788550258

/-! ## A069491.P3240008297543036740

`lcm(A001222(A193758(n+2)), A002944(n+2))`
-/

namespace A069491.P3240008297543036740
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001222 (A193758 (n + 2)).toNat) (A002944 (n + 2))

end

end A069491.P3240008297543036740

/-! ## A069491.P10615478350048396121

`lcm(A028310(A002944(n+2)), A322321(n+2))`
-/

namespace A069491.P10615478350048396121
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A028310 (A002944 (n + 2)).toNat) (A322321 (n + 2))

end

end A069491.P10615478350048396121

/-!
# A069492: 5-full numbers: if a prime p divides k then so does p^5.

The programs for A069492, there is no canonical definition to state claims against.
-/

/-! ## A069492.P380668110476018929

`filter[A373326(3*n+1), A011751(#)]`
-/

namespace A069492.P380668110476018929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373326 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011751 (f1 j).toNat = 1) n)

end

end A069492.P380668110476018929

/-! ## A069492.P6929622963575142254

`filter[A373326(3*n+1), A022928(#)]`
-/

namespace A069492.P6929622963575142254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373326 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A022928 (f1 j).toNat = 1) n)

end

end A069492.P6929622963575142254

/-! ## A069492.P13211098137204812335

`filter[A373326(3*n+1), A392743(#)]`
-/

namespace A069492.P13211098137204812335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373326 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A392743 (f1 j).toNat = 1) n)

end

end A069492.P13211098137204812335

/-!
# A069493: 6-full numbers: if p divides n then so does p^6.

The programs for A069493, there is no canonical definition to state claims against.
-/

/-! ## A069493.P1076506496684016568

`filter[A325127(3*n+1), A213729(#)]`
-/

namespace A069493.P1076506496684016568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325127 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A213729 (f1 j).toNat = 1) n)

end

end A069493.P1076506496684016568

/-!
# A069495: Squares which are the arithmetic mean of two consecutive primes.

The programs for A069495, there is no canonical definition to state claims against.
-/

/-! ## A069495.P15429832174028166900

`A075190(n+1)²`
-/

namespace A069495.P15429832174028166900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075190 (n + 1) ^ 2

end

end A069495.P15429832174028166900

/-! ## A069495.P14593447274933320645

`A075190(A000027(n+1))^2`
-/

namespace A069495.P14593447274933320645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075190 (A000027 (n + 1)).toNat ^ 2

end

end A069495.P14593447274933320645

/-! ## A069495.P8417059092134167259

`A075190(A000027(n+1))*A075190(n+1)`
-/

namespace A069495.P8417059092134167259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075190 (A000027 (n + 1)).toNat * A075190 (n + 1)

end

end A069495.P8417059092134167259

/-! ## A069495.P6323202196634775914

`A075190(n+1)*A075190((n+1)%A024675(n+1))`
-/

namespace A069495.P6323202196634775914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075190 (n + 1) * A075190 (Int.tmod (n + 1 : ℤ) (A024675 (n + 1))).toNat

end

end A069495.P6323202196634775914

/-! ## A069495.P3695292776498155026

`A075190(n+1)%A072569(n+1)*A075190(n+1)`
-/

namespace A069495.P3695292776498155026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A075190 (n + 1)) (A072569 (n + 1)) * A075190 (n + 1)

end

end A069495.P3695292776498155026

/-! ## A069495.P18350331732811172757

`ceil(sqrt(A225195(1+n)))²`
-/

namespace A069495.P18350331732811172757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A225195 (1 + n) : ℝ)⌉ ^ 2

end

end A069495.P18350331732811172757

/-! ## A069495.P100411062149245612

`round(sqrt(A225195(n+1)))²`
-/

namespace A069495.P100411062149245612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A225195 (n + 1) : ℝ)) ^ 2

end

end A069495.P100411062149245612

/-! ## A069495.P5153501961177789849

`∩[A270696(n+1), n²]`
-/

namespace A069495.P5153501961177789849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270696 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A069495.P5153501961177789849

/-! ## A069495.P12835268259155861690

`∩[A056928(n+2), n²]`
-/

namespace A069495.P12835268259155861690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056928 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A069495.P12835268259155861690

/-! ## A069495.P5302007063612565218

`∩[A000290(n), A270696(n+1)]`
-/

namespace A069495.P5302007063612565218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069495.P5302007063612565218

/-! ## A069495.P15007973641843505377

`∩[A000290(n), A056928(n+2)]`
-/

namespace A069495.P15007973641843505377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056928 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069495.P15007973641843505377

/-! ## A069495.P17889294441222185370

`A056928(A075190(2*n+1-n))`
-/

namespace A069495.P17889294441222185370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056928 (A075190 (2 * n + 1 - n)).toNat

end

end A069495.P17889294441222185370

/-! ## A069495.P7506381624294724720

`∩[A002760(n+1), A056928(n+2)]`
-/

namespace A069495.P7506381624294724720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002760 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056928 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069495.P7506381624294724720

/-! ## A069495.P18417098099869947515

`record[gcd(A056928(n+2), A056929(n+2))]`
-/

namespace A069495.P18417098099869947515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A056928 (n + 2)) (A056929 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069495.P18417098099869947515

/-! ## A069495.P15952894319963153394

`A000290(A075190(A000290(n+1)/(n+1)))`
-/

namespace A069495.P15952894319963153394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A075190 (SequenceMachineLib.roundAway ((A000290 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat).toNat

end

end A069495.P15952894319963153394

/-! ## A069495.P9400240527353852656

`∩[A188915(n), A270696(n+1)]`
-/

namespace A069495.P9400240527353852656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188915 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069495.P9400240527353852656

/-! ## A069495.P350275932957794637

`∩[A001597(n+1), A056928(n+2)]`
-/

namespace A069495.P350275932957794637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056928 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069495.P350275932957794637

/-! ## A069495.P4183018801488307209

`∩[A213011(n+1), A270696(n+1)]`
-/

namespace A069495.P4183018801488307209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213011 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069495.P4183018801488307209

/-! ## A069495.P1237236075494998891

`∩[A034793(n+1), A270696(n+1)]`
-/

namespace A069495.P1237236075494998891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069495.P1237236075494998891

/-! ## A069495.P8984065775271722498

`∩[A034793(n+1), A056928(n+2)]`
-/

namespace A069495.P8984065775271722498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056928 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069495.P8984065775271722498

/-!
# A069496: Smaller member of a twin prime pair with a square sum.

The programs for A069496, there is no canonical definition to state claims against.
-/

/-! ## A069496.P12292540803588384538

`A118593(n+1)-2`
-/

namespace A069496.P12292540803588384538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118593 (n + 1) - 2

end

end A069496.P12292540803588384538

/-! ## A069496.P1000484918688250465

`(A037072(n+1)-2)/2`
-/

namespace A069496.P1000484918688250465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037072 (n + 1) - 2 : ℚ) / 2

end

end A069496.P1000484918688250465

/-! ## A069496.P6403163452244870932

`A154670(1+n)-1`
-/

namespace A069496.P6403163452244870932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154670 (1 + n) - 1

end

end A069496.P6403163452244870932

/-! ## A069496.P7375374156441193253

`A037072(1+n)/2-1`
-/

namespace A069496.P7375374156441193253
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037072 (1 + n) : ℚ) / 2 - 1

end

end A069496.P7375374156441193253

/-! ## A069496.P1585045660964158216

`2*A173165(n+1)²-1`
-/

namespace A069496.P1585045660964158216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A173165 (n + 1) ^ 2 - 1

end

end A069496.P1585045660964158216

/-! ## A069496.P12755225719333943247

`A152786(n+1)²/2-1`
-/

namespace A069496.P12755225719333943247
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152786 (n + 1) ^ 2 : ℚ) / 2 - 1

end

end A069496.P12755225719333943247

/-! ## A069496.P11969471754276880677

`A037072(n+1)%A118593(n+1)`
-/

namespace A069496.P11969471754276880677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037072 (n + 1)) (A118593 (n + 1))

end

end A069496.P11969471754276880677

/-! ## A069496.P4128657478408059248

`A152786(n+1)*A173165(n+1)-1`
-/

namespace A069496.P4128657478408059248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152786 (n + 1) * A173165 (n + 1) - 1

end

end A069496.P4128657478408059248

/-! ## A069496.P349722334141566303

`A232878(Δ[n²])`
-/

namespace A069496.P349722334141566303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232878 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A069496.P349722334141566303

/-! ## A069496.P9325873201578532870

`A232878(2*(n+1))-2`
-/

namespace A069496.P9325873201578532870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232878 (2 * (n + 1)) - 2

end

end A069496.P9325873201578532870

/-! ## A069496.P2870984103770943572

`∩[A232878(n+1), A270231(n+1)]`
-/

namespace A069496.P2870984103770943572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232878 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270231 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069496.P2870984103770943572

/-! ## A069496.P9536815110694889531

`∩[A232878(n+1), A335410(n+1)-2]`
-/

namespace A069496.P9536815110694889531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232878 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335410 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069496.P9536815110694889531

/-! ## A069496.P4692160660829973881

`∩[A061275(n+1), A119768(n+1)]`
-/

namespace A069496.P4692160660829973881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061275 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119768 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069496.P4692160660829973881

/-! ## A069496.P9119534853284406684

`∩[A061275(n+1), A232878(n+1)]`
-/

namespace A069496.P9119534853284406684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061275 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232878 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069496.P9119534853284406684

/-! ## A069496.P1678914221390408807

`∩[A061275(n+1), A270231(n+1)]`
-/

namespace A069496.P1678914221390408807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061275 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270231 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069496.P1678914221390408807

/-! ## A069496.P14655236073249316735

`∩[A118591(n+1)-2, A119768(n+1)]`
-/

namespace A069496.P14655236073249316735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118591 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119768 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069496.P14655236073249316735

/-! ## A069496.P11057476310748594030

`∩[A118591(n+1)-2, A232878(n+1)]`
-/

namespace A069496.P11057476310748594030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118591 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232878 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069496.P11057476310748594030

/-! ## A069496.P11189485216343037085

`∩[A091624(n+1), A232878(n+1)]`
-/

namespace A069496.P11189485216343037085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232878 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069496.P11189485216343037085

/-! ## A069496.P428147014645552074

`∩[A090698(n+1), A118591(n+1)]-2`
-/

namespace A069496.P428147014645552074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090698 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118591 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 2

end

end A069496.P428147014645552074

/-! ## A069496.P4760184322821792588

`floor(sqrt(A235334(n+2)))`
-/

namespace A069496.P4760184322821792588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A235334 (n + 2))

end

end A069496.P4760184322821792588

/-!
# A069497: Triangular numbers of the form 6*k.

The programs for A069497, the canonical program `A069497.P15301364343814933143` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069497 has offset 1).

The definition of A069497 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069497.P10893493648702417370

`ogf((6x+18x^2-12x^3+18x^4+6x^5)/(1-3x+5x^2-7x^3+7x^4-5x^5+3x^6-x^7))`
-/

namespace A069497.P10893493648702417370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 18, -12, 18, 6] [1, -3, 5, -7, 7, -5, 3, -1] n

end

end A069497.P10893493648702417370

namespace A069497

/-- `ogf((6x+18x^2-12x^3+18x^4+6x^5)/(1-3x+5x^2-7x^3+7x^4-5x^5+3x^6-x^7))` -/
def P10893493648702417370.Spec : Prop :=
  ∀ n, P10893493648702417370.a n = A069497 (n + 1)

end A069497

/-! ## A069497.P2550039535602125306

`6*A154293(n+1)`
-/

namespace A069497.P2550039535602125306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A154293 (n + 1)

end

end A069497.P2550039535602125306

namespace A069497

/-- `6*A154293(n+1)` -/
def P2550039535602125306.Spec : Prop :=
  ∀ n, P2550039535602125306.a n = A069497 (n + 1)

end A069497

/-! ## A069497.P15301364343814933143

`A000217(A108752(n+1))`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A069497

/-- `A000217(A108752(n+1))` -/
def P15301364343814933143.Spec : Prop :=
  ∀ n, P15301364343814933143.a n = A069497 (n + 1)

theorem P15301364343814933143.correct : P15301364343814933143.Spec := by
  intro n
  simp only [A069497, Nat.add_sub_cancel]

end A069497

/-! ## A069497.P1873178809328460034

`A000217(A112652(n+1)-1)`
-/

namespace A069497.P1873178809328460034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A112652 (n + 1) - 1).toNat

end

end A069497.P1873178809328460034

namespace A069497

/-- `A000217(A112652(n+1)-1)` -/
def P1873178809328460034.Spec : Prop :=
  ∀ n, P1873178809328460034.a n = A069497 (n + 1)

end A069497

/-! ## A069497.P112065240190636563

`C(and(3*(n+1), -3), 2)`
-/

namespace A069497.P112065240190636563
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Int.land (3 * (n + 1) : ℤ) (-3)).toNat 2

end

end A069497.P112065240190636563

namespace A069497

/-- `C(and(3*(n+1), -3), 2)` -/
def P112065240190636563.Spec : Prop :=
  ∀ n, (P112065240190636563.a n : ℤ) = A069497 (n + 1)

end A069497

/-! ## A069497.P9829617363582176956

`C(∑[6-a(n-2)], 2)` with `a(0)=1, a(1)=3`
-/

namespace A069497.P9829617363582176956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  6 - f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j).toNat 2

end

end A069497.P9829617363582176956

namespace A069497

/-- `C(∑[6-a(n-2)], 2)` -/
def P9829617363582176956.Spec : Prop :=
  ∀ n, (P9829617363582176956.a n : ℤ) = A069497 (n + 1)

end A069497

/-! ## A069497.P6907024769917335787

`C(2*n-or(2, -(n+3)), 2)`
-/

namespace A069497.P6907024769917335787
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((2 * n : ℤ) - Int.lor 2 (-(n + 3 : ℤ))).toNat 2

end

end A069497.P6907024769917335787

namespace A069497

/-- `C(2*n-or(2, -(n+3)), 2)` -/
def P6907024769917335787.Spec : Prop :=
  ∀ n, (P6907024769917335787.a n : ℤ) = A069497 (n + 1)

end A069497

/-! ## A069497.P17123639341391479997

`3*(∑[n]+∑[2-a(n-2)]²)` with `a(0)=0, a(1)=1`
-/

namespace A069497.P17123639341391479997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  2 - f2 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2)

end

end A069497.P17123639341391479997

namespace A069497

/-- `3*(∑[n]+∑[2-a(n-2)]²)` -/
def P17123639341391479997.Spec : Prop :=
  ∀ n, P17123639341391479997.a n = A069497 (n + 1)

end A069497

/-! ## A069497.P147258849034994627

`3*A193828(n)`
-/

namespace A069497.P147258849034994627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A193828 n

end

end A069497.P147258849034994627

namespace A069497

/-- `3*A193828(n)` -/
def P147258849034994627.Spec : Prop :=
  ∀ n, P147258849034994627.a n = A069497 (n + 1)

end A069497

/-! ## A069497.P13746015548229028515

`C(A112652(n+1), 2)`
-/

namespace A069497.P13746015548229028515
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A112652 (n + 1)).toNat 2

end

end A069497.P13746015548229028515

namespace A069497

/-- `C(A112652(n+1), 2)` -/
def P13746015548229028515.Spec : Prop :=
  ∀ n, (P13746015548229028515.a n : ℤ) = A069497 (n + 1)

end A069497

/-! ## A069497.P13374556693002116565

`A000217(and(2, n)+3*n)`
-/

namespace A069497.P13374556693002116565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (Nat.land 2 n + 3 * n)

end

end A069497.P13374556693002116565

namespace A069497

/-- `A000217(and(2, n)+3*n)` -/
def P13374556693002116565.Spec : Prop :=
  ∀ n, P13374556693002116565.a n = A069497 (n + 1)

end A069497

/-! ## A069497.P1707478220684794903

`C(A016777(n)-A057077(n)+1, 2)`
-/

namespace A069497.P1707478220684794903
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A016777 n - A057077 n + 1).toNat 2

end

end A069497.P1707478220684794903

namespace A069497

/-- `C(A016777(n)-A057077(n)+1, 2)` -/
def P1707478220684794903.Spec : Prop :=
  ∀ n, (P1707478220684794903.a n : ℤ) = A069497 (n + 1)

end A069497

/-! ## A069497.P11895999070410465682

`∑[A287733(n+1)]-A287733(n+1)`
-/

namespace A069497.P11895999070410465682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287733 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A287733 (n + 1)

end

end A069497.P11895999070410465682

namespace A069497

/-- `∑[A287733(n+1)]-A287733(n+1)` -/
def P11895999070410465682.Spec : Prop :=
  ∀ n, P11895999070410465682.a n = A069497 (n + 1)

end A069497

/-! ## A069497.P11052274518905089560

`A014494(A047260(n+1))`
-/

namespace A069497.P11052274518905089560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014494 (A047260 (n + 1)).toNat

end

end A069497.P11052274518905089560

namespace A069497

/-- `A014494(A047260(n+1))` -/
def P11052274518905089560.Spec : Prop :=
  ∀ n, P11052274518905089560.a n = A069497 (n + 1)

end A069497

/-! ## A069497.P16188611036887450387

`A117748(A047401(n+2))`
-/

namespace A069497.P16188611036887450387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117748 (A047401 (n + 2)).toNat

end

end A069497.P16188611036887450387

namespace A069497

/-- `A117748(A047401(n+2))` -/
def P16188611036887450387.Spec : Prop :=
  ∀ n, P16188611036887450387.a n = A069497 (n + 1)

end A069497

/-! ## A069497.P17308955887106919343

`∩[A014494(n), A117748(n+1)]`
-/

namespace A069497.P17308955887106919343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014494 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117748 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069497.P17308955887106919343

namespace A069497

/-- `∩[A014494(n), A117748(n+1)]` -/
def P17308955887106919343.Spec : Prop :=
  ∀ n, (P17308955887106919343.a n : ℤ) = A069497 (n + 1)

end A069497

/-! ## A069497.P8234725105643234969

`A161680(A112652(n+1))`
-/

namespace A069497.P8234725105643234969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (A112652 (n + 1)).toNat

end

end A069497.P8234725105643234969

namespace A069497

/-- `A161680(A112652(n+1))` -/
def P8234725105643234969.Spec : Prop :=
  ∀ n, P8234725105643234969.a n = A069497 (n + 1)

end A069497

/-! ## A069497.P14023403158701861444

`∩[A117748(n+1), A192447(n+1)]`
-/

namespace A069497.P14023403158701861444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117748 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069497.P14023403158701861444

namespace A069497

/-- `∩[A117748(n+1), A192447(n+1)]` -/
def P14023403158701861444.Spec : Prop :=
  ∀ n, (P14023403158701861444.a n : ℤ) = A069497 (n + 1)

end A069497

/-! ## A069497.P17576439389526639073

`∩[6*n, ∑[n]]`
-/

namespace A069497.P17576439389526639073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = x) n

end

end A069497.P17576439389526639073

namespace A069497

/-- `∩[6*n, ∑[n]]` -/
def P17576439389526639073.Spec : Prop :=
  ∀ n, (P17576439389526639073.a n : ℤ) = A069497 (n + 1)

end A069497

/-! ## A069497.P5984660873186261959

`filter[A014494(n), A117567(#)]`
-/

namespace A069497.P5984660873186261959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A117567 (f1 j).toNat = 1) n)

end

end A069497.P5984660873186261959

namespace A069497

/-- `filter[A014494(n), A117567(#)]` -/
def P5984660873186261959.Spec : Prop :=
  ∀ n, P5984660873186261959.a n = A069497 (n + 1)

end A069497

/-!
# A069498: Triangular numbers of the form 10*k.

The programs for A069498, the canonical program `A069498.P3281981204225624482` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069498 has offset 1).

The definition of A069498 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069498.P3281981204225624482

`ogf((10x+110x^2+70x^3+20x^4+70x^5+110x^6+10x^7)/(1-x-2x^4+2x^5+x^8-x^9))`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A069498

/-- `ogf((10x+110x^2+70x^3+20x^4+70x^5+110x^6+10x^7)/(1-x-2x^4+2x^5+x^8-x^9))` -/
def P3281981204225624482.Spec : Prop :=
  ∀ n, P3281981204225624482.a n = A069498 (n + 1)

theorem P3281981204225624482.correct : P3281981204225624482.Spec := by
  intro n
  simp only [A069498, Nat.add_sub_cancel]

end A069498

/-! ## A069498.P7432498677277228452

`filter[C(n+1, 2)+1, #%10]-1`
-/

namespace A069498.P7432498677277228452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => f1 j % 10 = 1) n) : ℤ) - 1

end

end A069498.P7432498677277228452

namespace A069498

/-- `filter[C(n+1, 2)+1, #%10]-1` -/
def P7432498677277228452.Spec : Prop :=
  ∀ n, P7432498677277228452.a n = A069498 (n + 1)

end A069498

/-! ## A069498.P10537288817338327856

`C(A151980(n+2), 2)`
-/

namespace A069498.P10537288817338327856
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A151980 (n + 2)).toNat 2

end

end A069498.P10537288817338327856

namespace A069498

/-- `C(A151980(n+2), 2)` -/
def P10537288817338327856.Spec : Prop :=
  ∀ n, (P10537288817338327856.a n : ℤ) = A069498 (n + 1)

end A069498

/-! ## A069498.P14328334046298119386

`A000217(eq[n, A000217(n)%10+n])`
-/

namespace A069498.P14328334046298119386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000217 n) 10 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A069498.P14328334046298119386

namespace A069498

/-- `A000217(eq[n, A000217(n)%10+n])` -/
def P14328334046298119386.Spec : Prop :=
  ∀ n, P14328334046298119386.a n = A069498 (n + 1)

end A069498

/-! ## A069498.P18195726457270387005

`A014494(∑[n²%8]+n)`
-/

namespace A069498.P18195726457270387005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 % 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014494 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A069498.P18195726457270387005

namespace A069498

/-- `A014494(∑[n²%8]+n)` -/
def P18195726457270387005.Spec : Prop :=
  ∀ n, P18195726457270387005.a n = A069498 (n + 1)

end A069498

/-! ## A069498.P7698926890412410559

`A161680(A151980(n+2))`
-/

namespace A069498.P7698926890412410559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (A151980 (n + 2)).toNat

end

end A069498.P7698926890412410559

namespace A069498

/-- `A161680(A151980(n+2))` -/
def P7698926890412410559.Spec : Prop :=
  ∀ n, P7698926890412410559.a n = A069498 (n + 1)

end A069498

/-! ## A069498.P9938693376205796711

`A000217(eq[0, n*A008954(n)])`
-/

namespace A069498.P9938693376205796711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A008954 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A069498.P9938693376205796711

namespace A069498

/-- `A000217(eq[0, n*A008954(n)])` -/
def P9938693376205796711.Spec : Prop :=
  ∀ n, P9938693376205796711.a n = A069498 (n + 1)

end A069498

/-! ## A069498.P1124595926446226393

`record[or(-A008954(n), A000217(n))]`
-/

namespace A069498.P1124595926446226393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (-A008954 n) (A000217 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069498.P1124595926446226393

namespace A069498

/-- `record[or(-A008954(n), A000217(n))]` -/
def P1124595926446226393.Spec : Prop :=
  ∀ n, P1124595926446226393.a n = A069498 (n + 1)

end A069498

/-! ## A069498.P15746869847143205100

`record[A002378(n)-lcm(10, A000217(n))]`
-/

namespace A069498.P15746869847143205100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n - (Int.lcm 10 (A000217 n) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069498.P15746869847143205100

namespace A069498

/-- `record[A002378(n)-lcm(10, A000217(n))]` -/
def P15746869847143205100.Spec : Prop :=
  ∀ n, P15746869847143205100.a n = A069498 (n + 1)

end A069498

/-! ## A069498.P2786371819601993021

`∩[10*n, ∑[n]]`
-/

namespace A069498.P2786371819601993021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = x) n

end

end A069498.P2786371819601993021

namespace A069498

/-- `∩[10*n, ∑[n]]` -/
def P2786371819601993021.Spec : Prop :=
  ∀ n, (P2786371819601993021.a n : ℤ) = A069498 (n + 1)

end A069498

/-!
# A069499: Triangular numbers of the form 21*k.

The programs for A069499, the canonical program `A069499.P1959305642762941841` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A069499 has offset 1).

The definition of A069499 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A069499.P1959305642762941841

`ogf((21x+84x^2+105x^3+21x^4+105x^5+84x^6+21x^7)/(1-x-2x^4+2x^5+x^8-x^9))`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A069499

/-- `ogf((21x+84x^2+105x^3+21x^4+105x^5+84x^6+21x^7)/(1-x-2x^4+2x^5+x^8-x^9))` -/
def P1959305642762941841.Spec : Prop :=
  ∀ n, P1959305642762941841.a n = A069499 (n + 1)

theorem P1959305642762941841.correct : P1959305642762941841.Spec := by
  intro n
  simp only [A069499, Nat.add_sub_cancel]

end A069499

/-! ## A069499.P6730312573045049762

`C(A151971(2+n), 2)`
-/

namespace A069499.P6730312573045049762
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A151971 (2 + n)).toNat 2

end

end A069499.P6730312573045049762

namespace A069499

/-- `C(A151971(2+n), 2)` -/
def P6730312573045049762.Spec : Prop :=
  ∀ n, (P6730312573045049762.a n : ℤ) = A069499 (n + 1)

end A069499

/-! ## A069499.P9846032676912672735

`A000217(A151971(2+n)-1)`
-/

namespace A069499.P9846032676912672735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A151971 (2 + n) - 1).toNat

end

end A069499.P9846032676912672735

namespace A069499

/-- `A000217(A151971(2+n)-1)` -/
def P9846032676912672735.Spec : Prop :=
  ∀ n, P9846032676912672735.a n = A069499 (n + 1)

end A069499

/-! ## A069499.P79836564644579811

`A161680(A151971(n+2))`
-/

namespace A069499.P79836564644579811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (A151971 (n + 2)).toNat

end

end A069499.P79836564644579811

namespace A069499

/-- `A161680(A151971(n+2))` -/
def P79836564644579811.Spec : Prop :=
  ∀ n, P79836564644579811.a n = A069499 (n + 1)

end A069499

/-! ## A069499.P17504412493102553722

`record[A161680(A151971(A154958(n)))]`
-/

namespace A069499.P17504412493102553722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (A151971 (A154958 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069499.P17504412493102553722

namespace A069499

/-- `record[A161680(A151971(A154958(n)))]` -/
def P17504412493102553722.Spec : Prop :=
  ∀ n, P17504412493102553722.a n = A069499 (n + 1)

end A069499

/-! ## A069499.P4289898841120261736

`record[A161680(A151971(A236858(n)))]`
-/

namespace A069499.P4289898841120261736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (A151971 (A236858 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A069499.P4289898841120261736

namespace A069499

/-- `record[A161680(A151971(A236858(n)))]` -/
def P4289898841120261736.Spec : Prop :=
  ∀ n, P4289898841120261736.a n = A069499 (n + 1)

end A069499

/-! ## A069499.P15764840124442980791

`A069981(record[A065330(A219721(n))])`
-/

namespace A069499.P15764840124442980791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065330 (A219721 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069981 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A069499.P15764840124442980791

namespace A069499

/-- `A069981(record[A065330(A219721(n))])` -/
def P15764840124442980791.Spec : Prop :=
  ∀ n, P15764840124442980791.a n = A069499 (n + 1)

end A069499

/-! ## A069499.P7924415584205611780

`A001971(record[A051724(A113801(n+1))])`
-/

namespace A069499.P7924415584205611780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051724 (A113801 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001971 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A069499.P7924415584205611780

namespace A069499

/-- `A001971(record[A051724(A113801(n+1))])` -/
def P7924415584205611780.Spec : Prop :=
  ∀ n, P7924415584205611780.a n = A069499 (n + 1)

end A069499

/-! ## A069499.P12341587662165112130

`∩[A000217(n), A008603(n)]`
-/

namespace A069499.P12341587662165112130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008603 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069499.P12341587662165112130

namespace A069499

/-- `∩[A000217(n), A008603(n)]` -/
def P12341587662165112130.Spec : Prop :=
  ∀ n, (P12341587662165112130.a n : ℤ) = A069499 (n + 1)

end A069499

/-! ## A069499.P11209578423090809075

`∩[A008603(n), A253145(n)]`
-/

namespace A069499.P11209578423090809075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008603 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069499.P11209578423090809075

namespace A069499

/-- `∩[A008603(n), A253145(n)]` -/
def P11209578423090809075.Spec : Prop :=
  ∀ n, (P11209578423090809075.a n : ℤ) = A069499 (n + 1)

end A069499

/-! ## A069499.P2646734240467515214

`∩[A117748(n+1), A008603(n)]`
-/

namespace A069499.P2646734240467515214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117748 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008603 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069499.P2646734240467515214

namespace A069499

/-- `∩[A117748(n+1), A008603(n)]` -/
def P2646734240467515214.Spec : Prop :=
  ∀ n, (P2646734240467515214.a n : ℤ) = A069499 (n + 1)

end A069499

/-! ## A069499.P1269218686783148864

`∩[A186783(n+1), A008603(n)]`
-/

namespace A069499.P1269218686783148864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186783 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008603 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A069499.P1269218686783148864

namespace A069499

/-- `∩[A186783(n+1), A008603(n)]` -/
def P1269218686783148864.Spec : Prop :=
  ∀ n, (P1269218686783148864.a n : ℤ) = A069499 (n + 1)

end A069499

