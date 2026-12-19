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
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B006.C001
import Seq.B008.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A018000: Powers of cube root of 9 rounded down.

The programs for A018000, the canonical program `A018000.P12566814103099478929` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018000 has offset 0).

The definition of A018000 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 315 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018000.P11163216761927113055

`floor(9^(n/3))`
-/

namespace A018000.P11163216761927113055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(9 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋

end

end A018000.P11163216761927113055

namespace A018000

/-- `floor(9^(n/3))` -/
def P11163216761927113055.Spec : Prop :=
  ∀ n, P11163216761927113055.a n = A018000 n

end A018000

/-! ## A018000.P12566814103099478929

`A017982(2*n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018000

/-- `A017982(2*n)` -/
def P12566814103099478929.Spec : Prop :=
  ∀ n, P12566814103099478929.a n = A018000 n

theorem P12566814103099478929.correct : P12566814103099478929.Spec := by
  intro n
  simp only [A018000]

end A018000

/-! ## A018000.P15983534131676088777

`A018002(n)-A011655(n)`
-/

namespace A018000.P15983534131676088777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018002 n - A011655 n

end

end A018000.P15983534131676088777

namespace A018000

/-- `A018002(n)-A011655(n)` -/
def P15983534131676088777.Spec : Prop :=
  ∀ n, P15983534131676088777.a n = A018000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15983534131676088777.correct : P15983534131676088777.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018000] [A018000.P15983534131676088777.a, A018000.P12566814103099478929.a] [A011655, A011655.P15232422005463079339.a, A017982, A017982.P15637322331268037130.a, A018002, A018002.P8127039911767979249.a, A017984, A017984.P9301343140417999525.a]

end A018000

/-! ## A018000.P3772309910694144771

`A018002(n)-abs(A102283(n))`
-/

namespace A018000.P3772309910694144771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018002 n - |A102283 n|

end

end A018000.P3772309910694144771

namespace A018000

/-- `A018002(n)-abs(A102283(n))` -/
def P3772309910694144771.Spec : Prop :=
  ∀ n, P3772309910694144771.a n = A018000 n

end A018000

/-! ## A018000.P17862328285554988244

`A018002(n)-Δ[A004523(n)]`
-/

namespace A018000.P17862328285554988244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018002 n - (f1 (n + 1) - f1 n)

end

end A018000.P17862328285554988244

namespace A018000

/-- `A018002(n)-Δ[A004523(n)]` -/
def P17862328285554988244.Spec : Prop :=
  ∀ n, P17862328285554988244.a n = A018000 n

end A018000

/-! ## A018000.P17345550752694352622

`A018002(n)-char[A166517(n)]`
-/

namespace A018000.P17345550752694352622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018002 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018000.P17345550752694352622

namespace A018000

/-- `A018002(n)-char[A166517(n)]` -/
def P17345550752694352622.Spec : Prop :=
  ∀ n, P17345550752694352622.a n = A018000 n

end A018000

/-! ## A018000.P7028678899258226160

`A017984(2*n)-A011655(n)`
-/

namespace A018000.P7028678899258226160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017984 (2 * n) - A011655 n

end

end A018000.P7028678899258226160

namespace A018000

/-- `A017984(2*n)-A011655(n)` -/
def P7028678899258226160.Spec : Prop :=
  ∀ n, P7028678899258226160.a n = A018000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7028678899258226160.correct : P7028678899258226160.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018000] [A018000.P7028678899258226160.a, A018000.P12566814103099478929.a] [A011655, A011655.P15232422005463079339.a, A017982, A017982.P15637322331268037130.a, A017984, A017984.P9301343140417999525.a]

end A018000

/-! ## A018000.P5264040871785713931

`A018002(n)-A097325(2*n)`
-/

namespace A018000.P5264040871785713931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018002 n - A097325 (2 * n)

end

end A018000.P5264040871785713931

namespace A018000

/-- `A018002(n)-A097325(2*n)` -/
def P5264040871785713931.Spec : Prop :=
  ∀ n, P5264040871785713931.a n = A018000 n

end A018000

/-! ## A018000.P7758411813510005215

`A018002(n)-char[A001651(n+1)]`
-/

namespace A018000.P7758411813510005215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018002 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018000.P7758411813510005215

namespace A018000

/-- `A018002(n)-char[A001651(n+1)]` -/
def P7758411813510005215.Spec : Prop :=
  ∀ n, P7758411813510005215.a n = A018000 n

end A018000

/-! ## A018000.P15568893293571951812

`A017984(2*n)-Δ[A002264(2*n)]`
-/

namespace A018000.P15568893293571951812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017984 (2 * n) - (f1 (n + 1) - f1 n)

end

end A018000.P15568893293571951812

namespace A018000

/-- `A017984(2*n)-Δ[A002264(2*n)]` -/
def P15568893293571951812.Spec : Prop :=
  ∀ n, P15568893293571951812.a n = A018000 n

end A018000

/-! ## A018000.P14533216541729671584

`A018002(n)-A000035(A002487(n))`
-/

namespace A018000.P14533216541729671584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018002 n - A000035 (A002487 n).toNat

end

end A018000.P14533216541729671584

namespace A018000

/-- `A018002(n)-A000035(A002487(n))` -/
def P14533216541729671584.Spec : Prop :=
  ∀ n, P14533216541729671584.a n = A018000 n

end A018000

/-! ## A018000.P12983215942488173257

`A018002(n)-A000035(A004396(n))`
-/

namespace A018000.P12983215942488173257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018002 n - A000035 (A004396 n).toNat

end

end A018000.P12983215942488173257

namespace A018000

/-- `A018002(n)-A000035(A004396(n))` -/
def P12983215942488173257.Spec : Prop :=
  ∀ n, P12983215942488173257.a n = A018000 n

end A018000

/-! ## A018000.P9343706218311778554

`A018002(n)-A000035(A092942(n))`
-/

namespace A018000.P9343706218311778554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018002 n - A000035 (A092942 n).toNat

end

end A018000.P9343706218311778554

namespace A018000

/-- `A018002(n)-A000035(A092942(n))` -/
def P9343706218311778554.Spec : Prop :=
  ∀ n, P9343706218311778554.a n = A018000 n

end A018000

/-! ## A018000.P4722180163048039618

`A018002(n)-A000035(A066481(n+3))`
-/

namespace A018000.P4722180163048039618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018002 n - A000035 (A066481 (n + 3)).toNat

end

end A018000.P4722180163048039618

namespace A018000

/-- `A018002(n)-A000035(A066481(n+3))` -/
def P4722180163048039618.Spec : Prop :=
  ∀ n, P4722180163048039618.a n = A018000 n

end A018000

/-! ## A018000.P12464527852392940746

`A017979(n)+A018002(n)-A017981(n)`
-/

namespace A018000.P12464527852392940746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017979 n + (A018002 n - A017981 n)

end

end A018000.P12464527852392940746

namespace A018000

/-- `A017979(n)+A018002(n)-A017981(n)` -/
def P12464527852392940746.Spec : Prop :=
  ∀ n, P12464527852392940746.a n = A018000 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12464527852392940746.correct : P12464527852392940746.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018000] [A018000.P12464527852392940746.a, A018000.P12566814103099478929.a] [A017979, A017979.P8622892110208432116.a, A017981, A017981.P5662669907479920218.a, A017982, A017982.P15637322331268037130.a, A018002, A018002.P8127039911767979249.a, A017984, A017984.P9301343140417999525.a]

end A018000

/-! ## A018000.P1115600389574526927

`round((root(Δ[A034513(n)], 3)-1)/2)`
-/

namespace A018000.P1115600389574526927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034513 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((f1 (n + 1) - f1 n : ℝ) ^ (1 / (3 : ℝ)) - 1) / 2)

end

end A018000.P1115600389574526927

namespace A018000

/-- `round((root(Δ[A034513(n)], 3)-1)/2)` -/
def P1115600389574526927.Spec : Prop :=
  ∀ n, P1115600389574526927.a n = A018000 n

end A018000

/-! ## A018000.P12344913246608006891

`A018002(n)-A102283(n²)`
-/

namespace A018000.P12344913246608006891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018002 n - A102283 (n ^ 2)

end

end A018000.P12344913246608006891

namespace A018000

/-- `A018002(n)-A102283(n²)` -/
def P12344913246608006891.Spec : Prop :=
  ∀ n, P12344913246608006891.a n = A018000 n

end A018000

/-!
# A018001: Powers of cube root of 9 rounded to nearest integer.

The programs for A018001, the canonical program `A018001.P12620626073793832567` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018001 has offset 0).

The definition of A018001 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 315 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018001.P9696907138853940061

`round(9^(n/3))`
-/

namespace A018001.P9696907138853940061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((9 : ℝ) ^ ((n : ℚ) / 3 : ℝ))

end

end A018001.P9696907138853940061

namespace A018001

/-- `round(9^(n/3))` -/
def P9696907138853940061.Spec : Prop :=
  ∀ n, P9696907138853940061.a n = A018001 n

end A018001

/-! ## A018001.P12620626073793832567

`A017983(2*n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018001

/-- `A017983(2*n)` -/
def P12620626073793832567.Spec : Prop :=
  ∀ n, P12620626073793832567.a n = A018001 n

theorem P12620626073793832567.correct : P12620626073793832567.Spec := by
  intro n
  simp only [A018001]

end A018001

/-! ## A018001.P4483010979803236172

`record[gcd(n%2, A017983(n))]`
-/

namespace A018001.P4483010979803236172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n % 2 : ℕ) : ℤ) (A017983 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018001.P4483010979803236172

namespace A018001

/-- `record[gcd(n%2, A017983(n))]` -/
def P4483010979803236172.Spec : Prop :=
  ∀ n, (P4483010979803236172.a n : ℤ) = A018001 n

end A018001

/-! ## A018001.P9438365374387200705

`record[A017983(A014681(n))]`
-/

namespace A018001.P9438365374387200705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017983 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018001.P9438365374387200705

namespace A018001

/-- `record[A017983(A014681(n))]` -/
def P9438365374387200705.Spec : Prop :=
  ∀ n, P9438365374387200705.a n = A018001 n

end A018001

/-! ## A018001.P911044749916039771

`record[A017983(gcd(n, A188510(n)))]`
-/

namespace A018001.P911044749916039771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017983 (Int.gcd (n : ℤ) (A188510 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018001.P911044749916039771

namespace A018001

/-- `record[A017983(gcd(n, A188510(n)))]` -/
def P911044749916039771.Spec : Prop :=
  ∀ n, P911044749916039771.a n = A018001 n

end A018001

/-! ## A018001.P13955224733232283883

`floor(A018000(2*n)/A018000(n))`
-/

namespace A018001.P13955224733232283883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018000 (2 * n) : ℚ) / (A018000 n : ℚ)⌋

end

end A018001.P13955224733232283883

namespace A018001

/-- `floor(A018000(2*n)/A018000(n))` -/
def P13955224733232283883.Spec : Prop :=
  ∀ n, P13955224733232283883.a n = A018001 n

end A018001

/-! ## A018001.P16687701937640625178

`ceil(A018002(2*n)/A018002(n))`
-/

namespace A018001.P16687701937640625178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018002 (2 * n) : ℚ) / (A018002 n : ℚ)⌉

end

end A018001.P16687701937640625178

namespace A018001

/-- `ceil(A018002(2*n)/A018002(n))` -/
def P16687701937640625178.Spec : Prop :=
  ∀ n, P16687701937640625178.a n = A018001 n

end A018001

/-! ## A018001.P9542554171457402898

`ceil(A018000(2*n)/A017984(2*n))`
-/

namespace A018001.P9542554171457402898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018000 (2 * n) : ℚ) / (A017984 (2 * n) : ℚ)⌉

end

end A018001.P9542554171457402898

namespace A018001

/-- `ceil(A018000(2*n)/A017984(2*n))` -/
def P9542554171457402898.Spec : Prop :=
  ∀ n, P9542554171457402898.a n = A018001 n

end A018001

/-!
# A018002: Powers of cube root of 9 rounded up.

The programs for A018002, the canonical program `A018002.P8127039911767979249` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018002 has offset 0).

The definition of A018002 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 315 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018002.P9635545297861235514

`ceil(9^(n/3))`
-/

namespace A018002.P9635545297861235514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(9 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉

end

end A018002.P9635545297861235514

namespace A018002

/-- `ceil(9^(n/3))` -/
def P9635545297861235514.Spec : Prop :=
  ∀ n, P9635545297861235514.a n = A018002 n

end A018002

/-! ## A018002.P8127039911767979249

`A017984(2*n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A018002

/-- `A017984(2*n)` -/
def P8127039911767979249.Spec : Prop :=
  ∀ n, P8127039911767979249.a n = A018002 n

theorem P8127039911767979249.correct : P8127039911767979249.Spec := by
  intro n
  simp only [A018002]

end A018002

/-! ## A018002.P2233474835015518957

`A018000(n)+n²%3`
-/

namespace A018002.P2233474835015518957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018000 n + ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018002.P2233474835015518957

namespace A018002

/-- `A018000(n)+n²%3` -/
def P2233474835015518957.Spec : Prop :=
  ∀ n, P2233474835015518957.a n = A018002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2233474835015518957.correct : P2233474835015518957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018002] [A018002.P2233474835015518957.a, A018002.P8127039911767979249.a] [A017984, A017984.P9301343140417999525.a, A018000, A018000.P12566814103099478929.a, A017982, A017982.P15637322331268037130.a]

end A018002

/-! ## A018002.P14035355900708823805

`record[A017984(and(n, n+1))]`
-/

namespace A018002.P14035355900708823805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017984 (Nat.land n (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018002.P14035355900708823805

namespace A018002

/-- `record[A017984(and(n, n+1))]` -/
def P14035355900708823805.Spec : Prop :=
  ∀ n, P14035355900708823805.a n = A018002 n

end A018002

/-! ## A018002.P2839464310359559650

`record[A017984(n)/(-1)^n]`
-/

namespace A018002.P2839464310359559650
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017984 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018002.P2839464310359559650

namespace A018002

/-- `record[A017984(n)/(-1)^n]` -/
def P2839464310359559650.Spec : Prop :=
  ∀ n, P2839464310359559650.a n = (A018002 n : ℚ)

end A018002

/-! ## A018002.P4182678897340287952

`A018000(n)+A011655(n)`
-/

namespace A018002.P4182678897340287952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018000 n + A011655 n

end

end A018002.P4182678897340287952

namespace A018002

/-- `A018000(n)+A011655(n)` -/
def P4182678897340287952.Spec : Prop :=
  ∀ n, P4182678897340287952.a n = A018002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4182678897340287952.correct : P4182678897340287952.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018002] [A018002.P4182678897340287952.a, A018002.P8127039911767979249.a] [A011655, A011655.P15232422005463079339.a, A017984, A017984.P9301343140417999525.a, A018000, A018000.P12566814103099478929.a, A017982, A017982.P15637322331268037130.a]

end A018002

/-! ## A018002.P16584425452398490727

`A018000(n)+A102283(n)²`
-/

namespace A018002.P16584425452398490727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018000 n + A102283 n ^ 2

end

end A018002.P16584425452398490727

namespace A018002

/-- `A018000(n)+A102283(n)²` -/
def P16584425452398490727.Spec : Prop :=
  ∀ n, P16584425452398490727.a n = A018002 n

end A018002

/-! ## A018002.P8682645339358544246

`A018000(n)+Δ[A004523(n)]`
-/

namespace A018002.P8682645339358544246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018000 n + (f1 (n + 1) - f1 n)

end

end A018002.P8682645339358544246

namespace A018002

/-- `A018000(n)+Δ[A004523(n)]` -/
def P8682645339358544246.Spec : Prop :=
  ∀ n, P8682645339358544246.a n = A018002 n

end A018002

/-! ## A018002.P2243761258498674092

`A018000(n)+char[A166517(n)]`
-/

namespace A018002.P2243761258498674092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018000 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018002.P2243761258498674092

namespace A018002

/-- `A018000(n)+char[A166517(n)]` -/
def P2243761258498674092.Spec : Prop :=
  ∀ n, P2243761258498674092.a n = A018002 n

end A018002

/-! ## A018002.P7308854107289062446

`A017982(2*n)+A011655(n)`
-/

namespace A018002.P7308854107289062446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017982 (2 * n) + A011655 n

end

end A018002.P7308854107289062446

namespace A018002

/-- `A017982(2*n)+A011655(n)` -/
def P7308854107289062446.Spec : Prop :=
  ∀ n, P7308854107289062446.a n = A018002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7308854107289062446.correct : P7308854107289062446.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018002] [A018002.P7308854107289062446.a, A018002.P8127039911767979249.a] [A011655, A011655.P15232422005463079339.a, A017982, A017982.P15637322331268037130.a, A017984, A017984.P9301343140417999525.a]

end A018002

/-! ## A018002.P16160460704122593228

`A097325(2*n)+A018000(n)`
-/

namespace A018002.P16160460704122593228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 (2 * n) + A018000 n

end

end A018002.P16160460704122593228

namespace A018002

/-- `A097325(2*n)+A018000(n)` -/
def P16160460704122593228.Spec : Prop :=
  ∀ n, P16160460704122593228.a n = A018002 n

end A018002

/-! ## A018002.P8287693842944924786

`A017982(2*n)+Δ[A004523(n)]`
-/

namespace A018002.P8287693842944924786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017982 (2 * n) + (f1 (n + 1) - f1 n)

end

end A018002.P8287693842944924786

namespace A018002

/-- `A017982(2*n)+Δ[A004523(n)]` -/
def P8287693842944924786.Spec : Prop :=
  ∀ n, P8287693842944924786.a n = A018002 n

end A018002

/-! ## A018002.P8691814879317655344

`A017982(2*n)+char[A166517(n)]`
-/

namespace A018002.P8691814879317655344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017982 (2 * n) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018002.P8691814879317655344

namespace A018002

/-- `A017982(2*n)+char[A166517(n)]` -/
def P8691814879317655344.Spec : Prop :=
  ∀ n, P8691814879317655344.a n = A018002 n

end A018002

/-! ## A018002.P10087776052200126632

`A097325(2*n)+A017982(2*n)`
-/

namespace A018002.P10087776052200126632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 (2 * n) + A017982 (2 * n)

end

end A018002.P10087776052200126632

namespace A018002

/-- `A097325(2*n)+A017982(2*n)` -/
def P10087776052200126632.Spec : Prop :=
  ∀ n, P10087776052200126632.a n = A018002 n

end A018002

/-! ## A018002.P13306735521655936733

`A018000(n)+A000035(A002487(n))`
-/

namespace A018002.P13306735521655936733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018000 n + A000035 (A002487 n).toNat

end

end A018002.P13306735521655936733

namespace A018002

/-- `A018000(n)+A000035(A002487(n))` -/
def P13306735521655936733.Spec : Prop :=
  ∀ n, P13306735521655936733.a n = A018002 n

end A018002

/-! ## A018002.P3920873455185166842

`A018000(n)+A000035(A004396(n))`
-/

namespace A018002.P3920873455185166842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018000 n + A000035 (A004396 n).toNat

end

end A018002.P3920873455185166842

namespace A018002

/-- `A018000(n)+A000035(A004396(n))` -/
def P3920873455185166842.Spec : Prop :=
  ∀ n, P3920873455185166842.a n = A018002 n

end A018002

/-! ## A018002.P7527318998840181184

`A018000(n)+A000035(A092942(n))`
-/

namespace A018002.P7527318998840181184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018000 n + A000035 (A092942 n).toNat

end

end A018002.P7527318998840181184

namespace A018002

/-- `A018000(n)+A000035(A092942(n))` -/
def P7527318998840181184.Spec : Prop :=
  ∀ n, P7527318998840181184.a n = A018002 n

end A018002

/-! ## A018002.P1094846686462992220

`A017982(2*n)+A000035(A002487(n))`
-/

namespace A018002.P1094846686462992220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017982 (2 * n) + A000035 (A002487 n).toNat

end

end A018002.P1094846686462992220

namespace A018002

/-- `A017982(2*n)+A000035(A002487(n))` -/
def P1094846686462992220.Spec : Prop :=
  ∀ n, P1094846686462992220.a n = A018002 n

end A018002

/-! ## A018002.P10585673323152303997

`A017982(2*n)+A000035(A004396(n))`
-/

namespace A018002.P10585673323152303997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017982 (2 * n) + A000035 (A004396 n).toNat

end

end A018002.P10585673323152303997

namespace A018002

/-- `A017982(2*n)+A000035(A004396(n))` -/
def P10585673323152303997.Spec : Prop :=
  ∀ n, P10585673323152303997.a n = A018002 n

end A018002

/-! ## A018002.P12186880053242090460

`A017982(2*n)+A000035(A092942(n))`
-/

namespace A018002.P12186880053242090460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017982 (2 * n) + A000035 (A092942 n).toNat

end

end A018002.P12186880053242090460

namespace A018002

/-- `A017982(2*n)+A000035(A092942(n))` -/
def P12186880053242090460.Spec : Prop :=
  ∀ n, P12186880053242090460.a n = A018002 n

end A018002

/-!
# A018003: Powers of cube root of 10 rounded down.

The programs for A018003, the canonical program `A018003.P8392069369485400393` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018003 has offset 0).

The definition of A018003 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 301 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018003.P8392069369485400393

`floor(10^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018003

/-- `floor(10^(n/3))` -/
def P8392069369485400393.Spec : Prop :=
  ∀ n, P8392069369485400393.a n = A018003 n

theorem P8392069369485400393.correct : P8392069369485400393.Spec := by
  intro n
  simp only [A018003]

end A018003

/-! ## A018003.P9638754577250362986

`ceil(10^(n/3))-n²%3`
-/

namespace A018003.P9638754577250362986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(10 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉ - ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018003.P9638754577250362986

namespace A018003

/-- `ceil(10^(n/3))-n²%3` -/
def P9638754577250362986.Spec : Prop :=
  ∀ n, P9638754577250362986.a n = A018003 n

end A018003

/-! ## A018003.P574808489212707902

`A018005(1+n)-A011655(n)`
-/

namespace A018003.P574808489212707902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018005 (1 + n) - A011655 n

end

end A018003.P574808489212707902

namespace A018003

/-- `A018005(1+n)-A011655(n)` -/
def P574808489212707902.Spec : Prop :=
  ∀ n, P574808489212707902.a n = A018003 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P574808489212707902.correct : P574808489212707902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018003] [A018003.P574808489212707902.a, A018003.P8392069369485400393.a] [A011655, A011655.P15232422005463079339.a, A018005, A018005.P1217500562103082431.a]

end A018003

/-! ## A018003.P3195340612717926313

`A018005(n+1)-abs(A102283(n))`
-/

namespace A018003.P3195340612717926313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018005 (n + 1) - |A102283 n|

end

end A018003.P3195340612717926313

namespace A018003

/-- `A018005(n+1)-abs(A102283(n))` -/
def P3195340612717926313.Spec : Prop :=
  ∀ n, P3195340612717926313.a n = A018003 n

end A018003

/-! ## A018003.P4294996203017287808

`A018005(n+1)-Δ[A004523(n)]`
-/

namespace A018003.P4294996203017287808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018005 (n + 1) - (f1 (n + 1) - f1 n)

end

end A018003.P4294996203017287808

namespace A018003

/-- `A018005(n+1)-Δ[A004523(n)]` -/
def P4294996203017287808.Spec : Prop :=
  ∀ n, P4294996203017287808.a n = A018003 n

end A018003

/-! ## A018003.P12411427433942300218

`A018005(n+1)-char[A166517(n)]`
-/

namespace A018003.P12411427433942300218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018005 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018003.P12411427433942300218

namespace A018003

/-- `A018005(n+1)-char[A166517(n)]` -/
def P12411427433942300218.Spec : Prop :=
  ∀ n, P12411427433942300218.a n = A018003 n

end A018003

/-! ## A018003.P13158751821644966011

`A018005(n+1)-A097325(2*n)`
-/

namespace A018003.P13158751821644966011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018005 (n + 1) - A097325 (2 * n)

end

end A018003.P13158751821644966011

namespace A018003

/-- `A018005(n+1)-A097325(2*n)` -/
def P13158751821644966011.Spec : Prop :=
  ∀ n, P13158751821644966011.a n = A018003 n

end A018003

/-! ## A018003.P14777953787796152302

`A018005(n+1)-and(1, A000032(n))`
-/

namespace A018003.P14777953787796152302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018005 (n + 1) - Int.land 1 (A000032 n)

end

end A018003.P14777953787796152302

namespace A018003

/-- `A018005(n+1)-and(1, A000032(n))` -/
def P14777953787796152302.Spec : Prop :=
  ∀ n, P14777953787796152302.a n = A018003 n

end A018003

/-! ## A018003.P16278877724022706613

`A018005(n+1)-and(1, A022086(n))`
-/

namespace A018003.P16278877724022706613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018005 (n + 1) - Int.land 1 (A022086 n)

end

end A018003.P16278877724022706613

namespace A018003

/-- `A018005(n+1)-and(1, A022086(n))` -/
def P16278877724022706613.Spec : Prop :=
  ∀ n, P16278877724022706613.a n = A018003 n

end A018003

/-! ## A018003.P2387865318138753992

`A018005(n+1)-A000035(A002487(n))`
-/

namespace A018003.P2387865318138753992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018005 (n + 1) - A000035 (A002487 n).toNat

end

end A018003.P2387865318138753992

namespace A018003

/-- `A018005(n+1)-A000035(A002487(n))` -/
def P2387865318138753992.Spec : Prop :=
  ∀ n, P2387865318138753992.a n = A018003 n

end A018003

/-! ## A018003.P5729949406613853725

`A018005(n+1)-A000035(A004396(n))`
-/

namespace A018003.P5729949406613853725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018005 (n + 1) - A000035 (A004396 n).toNat

end

end A018003.P5729949406613853725

namespace A018003

/-- `A018005(n+1)-A000035(A004396(n))` -/
def P5729949406613853725.Spec : Prop :=
  ∀ n, P5729949406613853725.a n = A018003 n

end A018003

/-! ## A018003.P5419992127285804444

`A018005(n+1)-A000035(A092942(n))`
-/

namespace A018003.P5419992127285804444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018005 (n + 1) - A000035 (A092942 n).toNat

end

end A018003.P5419992127285804444

namespace A018003

/-- `A018005(n+1)-A000035(A092942(n))` -/
def P5419992127285804444.Spec : Prop :=
  ∀ n, P5419992127285804444.a n = A018003 n

end A018003

/-! ## A018003.P17172227349779229549

`A018005(n+1)+A017979(n)-A017981(n)`
-/

namespace A018003.P17172227349779229549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018005 (n + 1) + (A017979 n - A017981 n)

end

end A018003.P17172227349779229549

namespace A018003

/-- `A018005(n+1)+A017979(n)-A017981(n)` -/
def P17172227349779229549.Spec : Prop :=
  ∀ n, P17172227349779229549.a n = A018003 n

/-- Found by the tactic `unfold_references`. -/
theorem P17172227349779229549.correct : P17172227349779229549.Spec := by
  intro n
  simp only [A018003, Nat.add_sub_cancel, A018003.P17172227349779229549.a, A018003.P8392069369485400393.a, A017979, A017979.P8622892110208432116.a, A017981, A017981.P5662669907479920218.a, A018005, A018005.P1217500562103082431.a, A011655, A011655.P15232422005463079339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018003

/-!
# A018004: Powers of cube root of 10 rounded to nearest integer.

The programs for A018004, the canonical program `A018004.P16559126696998755901` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018004 has offset 0).

The definition of A018004 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 301 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018004.P16559126696998755901

`round(10^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018004

/-- `round(10^(n/3))` -/
def P16559126696998755901.Spec : Prop :=
  ∀ n, P16559126696998755901.a n = A018004 n

theorem P16559126696998755901.correct : P16559126696998755901.Spec := by
  intro n
  simp only [A018004]

end A018004

/-! ## A018004.P7415963279646801990

`floor(A018003(2*n)/A018003(n))`
-/

namespace A018004.P7415963279646801990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018003 (2 * n) : ℚ) / (A018003 n : ℚ)⌋

end

end A018004.P7415963279646801990

namespace A018004

/-- `floor(A018003(2*n)/A018003(n))` -/
def P7415963279646801990.Spec : Prop :=
  ∀ n, P7415963279646801990.a n = A018004 n

end A018004

/-! ## A018004.P10230832260765273498

`ceil(A018005(2*n+1)/A018005(n+1))`
-/

namespace A018004.P10230832260765273498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018005 (2 * n + 1) : ℚ) / (A018005 (n + 1) : ℚ)⌉

end

end A018004.P10230832260765273498

namespace A018004

/-- `ceil(A018005(2*n+1)/A018005(n+1))` -/
def P10230832260765273498.Spec : Prop :=
  ∀ n, P10230832260765273498.a n = A018004 n

end A018004

/-! ## A018004.P7163458849527583472

`floor(A018005(A247328(n+1))/A018003(n))`
-/

namespace A018004.P7163458849527583472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018005 (A247328 (n + 1)).toNat : ℚ) / (A018003 n : ℚ)⌋

end

end A018004.P7163458849527583472

namespace A018004

/-- `floor(A018005(A247328(n+1))/A018003(n))` -/
def P7163458849527583472.Spec : Prop :=
  ∀ n, P7163458849527583472.a n = A018004 n

end A018004

/-! ## A018004.P40319523023512947

`floor(A018005(A317107(n+1))/A018003(n))`
-/

namespace A018004.P40319523023512947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018005 (A317107 (n + 1)).toNat : ℚ) / (A018003 n : ℚ)⌋

end

end A018004.P40319523023512947

namespace A018004

/-- `floor(A018005(A317107(n+1))/A018003(n))` -/
def P40319523023512947.Spec : Prop :=
  ∀ n, P40319523023512947.a n = A018004 n

end A018004

/-!
# A018005: Smallest number whose cube has n digits.

The programs for A018005, the canonical program `A018005.P1217500562103082431` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018005 has offset 1).

The definition of A018005 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 301 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018005.P2277845744773208659

`ceil(10^(n/3))`
-/

namespace A018005.P2277845744773208659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(10 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉

end

end A018005.P2277845744773208659

namespace A018005

/-- `ceil(10^(n/3))` -/
def P2277845744773208659.Spec : Prop :=
  ∀ n, P2277845744773208659.a n = A018005 (n + 1)

end A018005

/-! ## A018005.P8160559166457021983

`A130080(Δ[n²])`
-/

namespace A018005.P8160559166457021983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130080 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A018005.P8160559166457021983

namespace A018005

/-- `A130080(Δ[n²])` -/
def P8160559166457021983.Spec : Prop :=
  ∀ n, P8160559166457021983.a n = A018005 (n + 1)

end A018005

/-! ## A018005.P6261809635363412286

`A130083(1+3*n)`
-/

namespace A018005.P6261809635363412286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130083 (1 + 3 * n)

end

end A018005.P6261809635363412286

namespace A018005

/-- `A130083(1+3*n)` -/
def P6261809635363412286.Spec : Prop :=
  ∀ n, P6261809635363412286.a n = A018005 (n + 1)

end A018005

/-! ## A018005.P12825719302914258397

`A181354(n)+a(n-1)` with `a(0)=1`
-/

namespace A018005.P12825719302914258397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A181354 n + a (n - 1)

end

end A018005.P12825719302914258397

namespace A018005

/-- `A181354(n)+a(n-1)` -/
def P12825719302914258397.Spec : Prop :=
  ∀ n, P12825719302914258397.a n = A018005 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P12825719302914258397.correct : P12825719302914258397.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A018005, Nat.add_sub_cancel, A018005.P12825719302914258397.a, A018005.P1217500562103082431.a, A011655, A011655.P15232422005463079339.a, A018003, A018003.P8392069369485400393.a, A181354, A181354.P13656250548123807130.a, A000007, A000007.P6599383543502402472.a, A062941, A062941.P13715714431049639666.f1, A062941.P13715714431049639666.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A018005, Nat.add_sub_cancel, A018005.P12825719302914258397.a, A018005.P1217500562103082431.a, A011655, A011655.P15232422005463079339.a, A018003, A018003.P8392069369485400393.a, A181354, A181354.P13656250548123807130.a, A000007, A000007.P6599383543502402472.a, A062941, A062941.P13715714431049639666.f1, A062941.P13715714431049639666.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A018005

/-! ## A018005.P10482703972046865762

`A062941(n)+a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A018005.P10482703972046865762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A062941 n + a (n - 1)

end

end A018005.P10482703972046865762

namespace A018005

/-- `A062941(n)+a(n-1)` -/
def P10482703972046865762.Spec : Prop :=
  ∀ n, P10482703972046865762.a n = A018005 (n + 1)

end A018005

/-! ## A018005.P1217500562103082431

`A018003(n)+A011655(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018005

/-- `A018003(n)+A011655(n)` -/
def P1217500562103082431.Spec : Prop :=
  ∀ n, P1217500562103082431.a n = A018005 (n + 1)

theorem P1217500562103082431.correct : P1217500562103082431.Spec := by
  intro n
  simp only [A018005, Nat.add_sub_cancel]

end A018005

/-!
# A018006: Powers of cube root of 11 rounded down.

The programs for A018006, the canonical program `A018006.P12550283863343103991` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018006 has offset 0).

The definition of A018006 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 289 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018006.P12550283863343103991

`floor(11^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018006

/-- `floor(11^(n/3))` -/
def P12550283863343103991.Spec : Prop :=
  ∀ n, P12550283863343103991.a n = A018006 n

theorem P12550283863343103991.correct : P12550283863343103991.Spec := by
  intro n
  simp only [A018006]

end A018006

/-! ## A018006.P11659670381808222561

`A018008(n)-A011655(n)`
-/

namespace A018006.P11659670381808222561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018008 n - A011655 n

end

end A018006.P11659670381808222561

namespace A018006

/-- `A018008(n)-A011655(n)` -/
def P11659670381808222561.Spec : Prop :=
  ∀ n, P11659670381808222561.a n = A018006 n

/-- Found by the tactic `unfold_references`. -/
theorem P11659670381808222561.correct : P11659670381808222561.Spec := by
  intro n
  simp only [A018006, Nat.add_sub_cancel, A018006.P11659670381808222561.a, A018006.P12550283863343103991.a, A011655, A011655.P15232422005463079339.a, A018008, A018008.P15591260217316423838.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018006

/-! ## A018006.P5844940474955274621

`A018008(n)-abs(A092220(n))`
-/

namespace A018006.P5844940474955274621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018008 n - |A092220 n|

end

end A018006.P5844940474955274621

namespace A018006

/-- `A018008(n)-abs(A092220(n))` -/
def P5844940474955274621.Spec : Prop :=
  ∀ n, P5844940474955274621.a n = A018006 n

end A018006

/-! ## A018006.P12062277640544666957

`A018008(n)-abs(A128834(n))`
-/

namespace A018006.P12062277640544666957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018008 n - |A128834 n|

end

end A018006.P12062277640544666957

namespace A018006

/-- `A018008(n)-abs(A128834(n))` -/
def P12062277640544666957.Spec : Prop :=
  ∀ n, P12062277640544666957.a n = A018006 n

end A018006

/-! ## A018006.P8300385874278423546

`A018008(n)-Δ[A004523(n)]`
-/

namespace A018006.P8300385874278423546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018008 n - (f1 (n + 1) - f1 n)

end

end A018006.P8300385874278423546

namespace A018006

/-- `A018008(n)-Δ[A004523(n)]` -/
def P8300385874278423546.Spec : Prop :=
  ∀ n, P8300385874278423546.a n = A018006 n

end A018006

/-! ## A018006.P21606808304040849

`A018008(n)-A204418(n+1)`
-/

namespace A018006.P21606808304040849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018008 n - A204418 (n + 1)

end

end A018006.P21606808304040849

namespace A018006

/-- `A018008(n)-A204418(n+1)` -/
def P21606808304040849.Spec : Prop :=
  ∀ n, P21606808304040849.a n = A018006 n

end A018006

/-! ## A018006.P14595894061239468392

`A092220(2*n)+A018008(n)`
-/

namespace A018006.P14595894061239468392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092220 (2 * n) + A018008 n

end

end A018006.P14595894061239468392

namespace A018006

/-- `A092220(2*n)+A018008(n)` -/
def P14595894061239468392.Spec : Prop :=
  ∀ n, P14595894061239468392.a n = A018006 n

end A018006

/-! ## A018006.P13104113900391258696

`A018008(n)-Δ[A002264(2*n)]`
-/

namespace A018006.P13104113900391258696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018008 n - (f1 (n + 1) - f1 n)

end

end A018006.P13104113900391258696

namespace A018006

/-- `A018008(n)-Δ[A002264(2*n)]` -/
def P13104113900391258696.Spec : Prop :=
  ∀ n, P13104113900391258696.a n = A018006 n

end A018006

/-! ## A018006.P11734317364271619255

`A018008(n)-A000035(A002487(n))`
-/

namespace A018006.P11734317364271619255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018008 n - A000035 (A002487 n).toNat

end

end A018006.P11734317364271619255

namespace A018006

/-- `A018008(n)-A000035(A002487(n))` -/
def P11734317364271619255.Spec : Prop :=
  ∀ n, P11734317364271619255.a n = A018006 n

end A018006

/-! ## A018006.P9949256428832505322

`A018008(n)+A018009(n)-A018011(n)`
-/

namespace A018006.P9949256428832505322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018008 n + (A018009 n - A018011 n)

end

end A018006.P9949256428832505322

namespace A018006

/-- `A018008(n)+A018009(n)-A018011(n)` -/
def P9949256428832505322.Spec : Prop :=
  ∀ n, P9949256428832505322.a n = A018006 n

end A018006

/-!
# A018007: Powers of cube root of 11 rounded to nearest integer.

The programs for A018007, the canonical program `A018007.P16703951481824979667` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018007 has offset 0).

The definition of A018007 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 289 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018007.P16703951481824979667

`round(11^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018007

/-- `round(11^(n/3))` -/
def P16703951481824979667.Spec : Prop :=
  ∀ n, P16703951481824979667.a n = A018007 n

theorem P16703951481824979667.correct : P16703951481824979667.Spec := by
  intro n
  simp only [A018007]

end A018007

/-! ## A018007.P6349207247936749749

`gcd(round(root(11, 3)^n), A000038(n))`
-/

namespace A018007.P6349207247936749749
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway (((11 : ℝ) ^ (1 / (3 : ℝ))) ^ n)) (A000038 n)

end

end A018007.P6349207247936749749

namespace A018007

/-- `gcd(round(root(11, 3)^n), A000038(n))` -/
def P6349207247936749749.Spec : Prop :=
  ∀ n, (P6349207247936749749.a n : ℤ) = A018007 n

end A018007

/-! ## A018007.P528259686141062423

`round(root(11, 3)^n)%A164549(n+1)`
-/

namespace A018007.P528259686141062423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (((11 : ℝ) ^ (1 / (3 : ℝ))) ^ n)) (A164549 (n + 1))

end

end A018007.P528259686141062423

namespace A018007

/-- `round(root(11, 3)^n)%A164549(n+1)` -/
def P528259686141062423.Spec : Prop :=
  ∀ n, P528259686141062423.a n = A018007 n

end A018007

/-! ## A018007.P13909907532566612422

`ceil(A018008(2*n)/A018008(n))`
-/

namespace A018007.P13909907532566612422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018008 (2 * n) : ℚ) / (A018008 n : ℚ)⌉

end

end A018007.P13909907532566612422

namespace A018007

/-- `ceil(A018008(2*n)/A018008(n))` -/
def P13909907532566612422.Spec : Prop :=
  ∀ n, P13909907532566612422.a n = A018007 n

end A018007

/-!
# A018008: Powers of cube root of 11 rounded up.

The programs for A018008, the canonical program `A018008.P15591260217316423838` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018008 has offset 0).

The definition of A018008 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 289 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018008.P8939580883141185595

`ceil(11^(n/3))`
-/

namespace A018008.P8939580883141185595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(11 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉

end

end A018008.P8939580883141185595

namespace A018008

/-- `ceil(11^(n/3))` -/
def P8939580883141185595.Spec : Prop :=
  ∀ n, P8939580883141185595.a n = A018008 n

end A018008

/-! ## A018008.P15591260217316423838

`A018006(n)+n²%3`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018008

/-- `A018006(n)+n²%3` -/
def P15591260217316423838.Spec : Prop :=
  ∀ n, P15591260217316423838.a n = A018008 n

theorem P15591260217316423838.correct : P15591260217316423838.Spec := by
  intro n
  simp only [A018008]

end A018008

/-! ## A018008.P9610050724850153153

`A018006(n)+A011655(n)`
-/

namespace A018008.P9610050724850153153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018006 n + A011655 n

end

end A018008.P9610050724850153153

namespace A018008

/-- `A018006(n)+A011655(n)` -/
def P9610050724850153153.Spec : Prop :=
  ∀ n, P9610050724850153153.a n = A018008 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P9610050724850153153.correct : P9610050724850153153.Spec := by
  sequence_tactic Tactics.offset_window_closers [A018008] [A018008.P9610050724850153153.a, A018008.P15591260217316423838.a] []

end A018008

/-! ## A018008.P7360874547440238620

`A018006(n)+abs(A092220(n))`
-/

namespace A018008.P7360874547440238620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018006 n + |A092220 n|

end

end A018008.P7360874547440238620

namespace A018008

/-- `A018006(n)+abs(A092220(n))` -/
def P7360874547440238620.Spec : Prop :=
  ∀ n, P7360874547440238620.a n = A018008 n

end A018008

/-! ## A018008.P4042415060132684212

`A018006(n)+Δ[A004523(n)]`
-/

namespace A018008.P4042415060132684212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018006 n + (f1 (n + 1) - f1 n)

end

end A018008.P4042415060132684212

namespace A018008

/-- `A018006(n)+Δ[A004523(n)]` -/
def P4042415060132684212.Spec : Prop :=
  ∀ n, P4042415060132684212.a n = A018008 n

end A018008

/-! ## A018008.P10325953223367704410

`A018006(n)-A092220(2*n)`
-/

namespace A018008.P10325953223367704410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018006 n - A092220 (2 * n)

end

end A018008.P10325953223367704410

namespace A018008

/-- `A018006(n)-A092220(2*n)` -/
def P10325953223367704410.Spec : Prop :=
  ∀ n, P10325953223367704410.a n = A018008 n

end A018008

/-! ## A018008.P9469919482886455171

`A018006(n)+char[A038502(n+1)]`
-/

namespace A018008.P9469919482886455171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038502 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018006 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018008.P9469919482886455171

namespace A018008

/-- `A018006(n)+char[A038502(n+1)]` -/
def P9469919482886455171.Spec : Prop :=
  ∀ n, P9469919482886455171.a n = A018008 n

end A018008

/-!
# A018009: Powers of cube root of 12 rounded down.

The programs for A018009, the canonical program `A018009.P2824070679242072313` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018009 has offset 0).

The definition of A018009 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 139 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018009.P12402842499866935876

`A018011(n)-n²%3`
-/

namespace A018009.P12402842499866935876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018011 n - ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018009.P12402842499866935876

namespace A018009

/-- `A018011(n)-n²%3` -/
def P12402842499866935876.Spec : Prop :=
  ∀ n, P12402842499866935876.a n = A018009 n

end A018009

/-! ## A018009.P6862554585593671505

`A018011(n)-A011655(n)`
-/

namespace A018009.P6862554585593671505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018011 n - A011655 n

end

end A018009.P6862554585593671505

namespace A018009

/-- `A018011(n)-A011655(n)` -/
def P6862554585593671505.Spec : Prop :=
  ∀ n, P6862554585593671505.a n = A018009 n

end A018009

/-! ## A018009.P16890107681074739581

`A018011(n)-Δ[A004523(n)]`
-/

namespace A018009.P16890107681074739581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018011 n - (f1 (n + 1) - f1 n)

end

end A018009.P16890107681074739581

namespace A018009

/-- `A018011(n)-Δ[A004523(n)]` -/
def P16890107681074739581.Spec : Prop :=
  ∀ n, P16890107681074739581.a n = A018009 n

/-- Found by the tactic `unfold_references`. -/
theorem P16890107681074739581.correct : P16890107681074739581.Spec := by
  intro n
  simp only [A018009, Nat.add_sub_cancel, A018009.P16890107681074739581.f1, A018009.P16890107681074739581.a, A018009.P2824070679242072313.a, A004523, A004523.P10612776629676351712.a, A018010, A018010.P3177161722198752500.a, A018011, A018011.P4444572748357274726.f1, A018011.P4444572748357274726.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018009

/-! ## A018009.P12042855430765496545

`A018011(n)-char[A166517(n)]`
-/

namespace A018009.P12042855430765496545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018011 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018009.P12042855430765496545

namespace A018009

/-- `A018011(n)-char[A166517(n)]` -/
def P12042855430765496545.Spec : Prop :=
  ∀ n, P12042855430765496545.a n = A018009 n

end A018009

/-! ## A018009.P12745071802438900170

`A018011(n)-A000035(A002487(n))`
-/

namespace A018009.P12745071802438900170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018011 n - A000035 (A002487 n).toNat

end

end A018009.P12745071802438900170

namespace A018009

/-- `A018011(n)-A000035(A002487(n))` -/
def P12745071802438900170.Spec : Prop :=
  ∀ n, P12745071802438900170.a n = A018009 n

end A018009

/-! ## A018009.P9569179299753192777

`A017979(n)+A018011(n)-A017981(n)`
-/

namespace A018009.P9569179299753192777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017979 n + (A018011 n - A017981 n)

end

end A018009.P9569179299753192777

namespace A018009

/-- `A017979(n)+A018011(n)-A017981(n)` -/
def P9569179299753192777.Spec : Prop :=
  ∀ n, P9569179299753192777.a n = A018009 n

end A018009

/-! ## A018009.P2824070679242072313

`floor(sqrt(A018010(2*n)))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018009

/-- `floor(sqrt(A018010(2*n)))` -/
def P2824070679242072313.Spec : Prop :=
  ∀ n, P2824070679242072313.a n = A018009 n

theorem P2824070679242072313.correct : P2824070679242072313.Spec := by
  intro n
  simp only [A018009]

end A018009

/-! ## A018009.P13581468924456546372

`floor(sqrt(A018011(2*n)))`
-/

namespace A018009.P13581468924456546372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A018011 (2 * n))

end

end A018009.P13581468924456546372

namespace A018009

/-- `floor(sqrt(A018011(2*n)))` -/
def P13581468924456546372.Spec : Prop :=
  ∀ n, P13581468924456546372.a n = A018009 n

end A018009

/-! ## A018009.P729094728348255459

`floor(A018010(2*n)/A018010(n))`
-/

namespace A018009.P729094728348255459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018010 (2 * n) : ℚ) / (A018010 n : ℚ)⌋

end

end A018009.P729094728348255459

namespace A018009

/-- `floor(A018010(2*n)/A018010(n))` -/
def P729094728348255459.Spec : Prop :=
  ∀ n, P729094728348255459.a n = A018009 n

end A018009

/-!
# A018010: Powers of cube root of 12 rounded to nearest integer.

The programs for A018010, the canonical program `A018010.P3177161722198752500` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018010 has offset 0).

The definition of A018010 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 278 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018010.P3177161722198752500

`round(12^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018010

/-- `round(12^(n/3))` -/
def P3177161722198752500.Spec : Prop :=
  ∀ n, P3177161722198752500.a n = A018010 n

theorem P3177161722198752500.correct : P3177161722198752500.Spec := by
  intro n
  simp only [A018010]

end A018010

/-! ## A018010.P11965455637277839001

`floor(A018009(2*n)/A018009(n))`
-/

namespace A018010.P11965455637277839001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018009 (2 * n) : ℚ) / (A018009 n : ℚ)⌋

end

end A018010.P11965455637277839001

namespace A018010

/-- `floor(A018009(2*n)/A018009(n))` -/
def P11965455637277839001.Spec : Prop :=
  ∀ n, P11965455637277839001.a n = A018010 n

end A018010

/-! ## A018010.P12000439186651963110

`ceil(A018011(2*n)/A018011(n))`
-/

namespace A018010.P12000439186651963110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018011 (2 * n) : ℚ) / (A018011 n : ℚ)⌉

end

end A018010.P12000439186651963110

namespace A018010

/-- `ceil(A018011(2*n)/A018011(n))` -/
def P12000439186651963110.Spec : Prop :=
  ∀ n, P12000439186651963110.a n = A018010 n

end A018010

/-! ## A018010.P1873444911196730412

`A054846(A017940(n))`
-/

namespace A018010.P1873444911196730412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054846 (A017940 n).toNat

end

end A018010.P1873444911196730412

namespace A018010

/-- `A054846(A017940(n))` -/
def P1873444911196730412.Spec : Prop :=
  ∀ n, P1873444911196730412.a n = A018010 n

end A018010

/-!
# A018011: Powers of cube root of 12 rounded up.

The programs for A018011, the canonical program `A018011.P4444572748357274726` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018011 has offset 0).

The definition of A018011 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 278 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018011.P4444572748357274726

`A018009(n)+Δ[floor(2*n/3)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A018011

/-- `A018009(n)+Δ[floor(2*n/3)]` -/
def P4444572748357274726.Spec : Prop :=
  ∀ n, P4444572748357274726.a n = A018011 n

theorem P4444572748357274726.correct : P4444572748357274726.Spec := by
  intro n
  simp only [A018011]

end A018011

/-! ## A018011.P6952861068926670376

`A097325(2*n)+A018009(n)`
-/

namespace A018011.P6952861068926670376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 (2 * n) + A018009 n

end

end A018011.P6952861068926670376

namespace A018011

/-- `A097325(2*n)+A018009(n)` -/
def P6952861068926670376.Spec : Prop :=
  ∀ n, P6952861068926670376.a n = A018011 n

end A018011

/-! ## A018011.P1492399393196912082

`A017981(n)+A018009(n)-A017979(n)`
-/

namespace A018011.P1492399393196912082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017981 n + (A018009 n - A017979 n)

end

end A018011.P1492399393196912082

namespace A018011

/-- `A017981(n)+A018009(n)-A017979(n)` -/
def P1492399393196912082.Spec : Prop :=
  ∀ n, P1492399393196912082.a n = A018011 n

end A018011

/-! ## A018011.P11474649189047610569

`ceil(sqrt(A018009(2*n)))`
-/

namespace A018011.P11474649189047610569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A018009 (2 * n) : ℝ)⌉

end

end A018011.P11474649189047610569

namespace A018011

/-- `ceil(sqrt(A018009(2*n)))` -/
def P11474649189047610569.Spec : Prop :=
  ∀ n, P11474649189047610569.a n = A018011 n

end A018011

/-! ## A018011.P12146111602202801482

`ceil(sqrt(A018010(2*n)))`
-/

namespace A018011.P12146111602202801482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A018010 (2 * n) : ℝ)⌉

end

end A018011.P12146111602202801482

namespace A018011

/-- `ceil(sqrt(A018010(2*n)))` -/
def P12146111602202801482.Spec : Prop :=
  ∀ n, P12146111602202801482.a n = A018011 n

end A018011

/-! ## A018011.P8309492702530508870

`ceil(A018010(2*n)/A018010(n))`
-/

namespace A018011.P8309492702530508870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018010 (2 * n) : ℚ) / (A018010 n : ℚ)⌉

end

end A018011.P8309492702530508870

namespace A018011

/-- `ceil(A018010(2*n)/A018010(n))` -/
def P8309492702530508870.Spec : Prop :=
  ∀ n, P8309492702530508870.a n = A018011 n

end A018011

/-!
# A018012: Powers of cube root of 13 rounded down.

The programs for A018012, the canonical program `A018012.P9595471481189244769` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018012 has offset 0).

The definition of A018012 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 135 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018012.P6983092950639508684

`A018014(n)-A011655(n)`
-/

namespace A018012.P6983092950639508684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018014 n - A011655 n

end

end A018012.P6983092950639508684

namespace A018012

/-- `A018014(n)-A011655(n)` -/
def P6983092950639508684.Spec : Prop :=
  ∀ n, P6983092950639508684.a n = A018012 n

/-- Found by the tactic `unfold_references`. -/
theorem P6983092950639508684.correct : P6983092950639508684.Spec := by
  intro n
  simp only [A018012, Nat.add_sub_cancel, A018012.P6983092950639508684.a, A018012.P9595471481189244769.a, A011655, A011655.P15232422005463079339.a, A018013, A018013.P10968953885026456035.a, A018014, A018014.P17107100277226627898.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018012

/-! ## A018012.P4804512882786764326

`A018014(n)-abs(A102283(n))`
-/

namespace A018012.P4804512882786764326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018014 n - |A102283 n|

end

end A018012.P4804512882786764326

namespace A018012

/-- `A018014(n)-abs(A102283(n))` -/
def P4804512882786764326.Spec : Prop :=
  ∀ n, P4804512882786764326.a n = A018012 n

end A018012

/-! ## A018012.P8064314449242969117

`A018014(n)-Δ[A004523(n)]`
-/

namespace A018012.P8064314449242969117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018014 n - (f1 (n + 1) - f1 n)

end

end A018012.P8064314449242969117

namespace A018012

/-- `A018014(n)-Δ[A004523(n)]` -/
def P8064314449242969117.Spec : Prop :=
  ∀ n, P8064314449242969117.a n = A018012 n

end A018012

/-! ## A018012.P18434556832000878812

`A018014(n)-char[A166517(n)]`
-/

namespace A018012.P18434556832000878812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018014 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018012.P18434556832000878812

namespace A018012

/-- `A018014(n)-char[A166517(n)]` -/
def P18434556832000878812.Spec : Prop :=
  ∀ n, P18434556832000878812.a n = A018012 n

end A018012

/-! ## A018012.P12402200527393232265

`A018014(n)-A097325(2*n)`
-/

namespace A018012.P12402200527393232265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018014 n - A097325 (2 * n)

end

end A018012.P12402200527393232265

namespace A018012

/-- `A018014(n)-A097325(2*n)` -/
def P12402200527393232265.Spec : Prop :=
  ∀ n, P12402200527393232265.a n = A018012 n

end A018012

/-! ## A018012.P17050277283714678648

`A018014(n)-char[A001651(n+1)]`
-/

namespace A018012.P17050277283714678648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018014 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018012.P17050277283714678648

namespace A018012

/-- `A018014(n)-char[A001651(n+1)]` -/
def P17050277283714678648.Spec : Prop :=
  ∀ n, P17050277283714678648.a n = A018012 n

end A018012

/-! ## A018012.P13122426057004758251

`A018014(n)-A000035(A002487(n))`
-/

namespace A018012.P13122426057004758251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018014 n - A000035 (A002487 n).toNat

end

end A018012.P13122426057004758251

namespace A018012

/-- `A018014(n)-A000035(A002487(n))` -/
def P13122426057004758251.Spec : Prop :=
  ∀ n, P13122426057004758251.a n = A018012 n

end A018012

/-! ## A018012.P16726239758069209962

`A018014(n)-A000035(A004396(n))`
-/

namespace A018012.P16726239758069209962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018014 n - A000035 (A004396 n).toNat

end

end A018012.P16726239758069209962

namespace A018012

/-- `A018014(n)-A000035(A004396(n))` -/
def P16726239758069209962.Spec : Prop :=
  ∀ n, P16726239758069209962.a n = A018012 n

end A018012

/-! ## A018012.P14215300486711049028

`A018014(n)-A000035(A092942(n))`
-/

namespace A018012.P14215300486711049028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018014 n - A000035 (A092942 n).toNat

end

end A018012.P14215300486711049028

namespace A018012

/-- `A018014(n)-A000035(A092942(n))` -/
def P14215300486711049028.Spec : Prop :=
  ∀ n, P14215300486711049028.a n = A018012 n

end A018012

/-! ## A018012.P3048955250922730950

`A018014(n)-A000035(A066481(n+3))`
-/

namespace A018012.P3048955250922730950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018014 n - A000035 (A066481 (n + 3)).toNat

end

end A018012.P3048955250922730950

namespace A018012

/-- `A018014(n)-A000035(A066481(n+3))` -/
def P3048955250922730950.Spec : Prop :=
  ∀ n, P3048955250922730950.a n = A018012 n

end A018012

/-! ## A018012.P9595471481189244769

`floor(sqrt(A018013(2*n)))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018012

/-- `floor(sqrt(A018013(2*n)))` -/
def P9595471481189244769.Spec : Prop :=
  ∀ n, P9595471481189244769.a n = A018012 n

theorem P9595471481189244769.correct : P9595471481189244769.Spec := by
  intro n
  simp only [A018012]

end A018012

/-! ## A018012.P11746627083954470007

`floor(sqrt(A018014(2*n)))`
-/

namespace A018012.P11746627083954470007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A018014 (2 * n))

end

end A018012.P11746627083954470007

namespace A018012

/-- `floor(sqrt(A018014(2*n)))` -/
def P11746627083954470007.Spec : Prop :=
  ∀ n, P11746627083954470007.a n = A018012 n

end A018012

/-! ## A018012.P3794707140624015656

`A018014(n)-A102283(n²)`
-/

namespace A018012.P3794707140624015656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018014 n - A102283 (n ^ 2)

end

end A018012.P3794707140624015656

namespace A018012

/-- `A018014(n)-A102283(n²)` -/
def P3794707140624015656.Spec : Prop :=
  ∀ n, P3794707140624015656.a n = A018012 n

end A018012

/-!
# A018013: Powers of cube root of 13 rounded to nearest integer.

The programs for A018013, the canonical program `A018013.P10968953885026456035` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018013 has offset 0).

The definition of A018013 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 270 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018013.P10968953885026456035

`round(13^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018013

/-- `round(13^(n/3))` -/
def P10968953885026456035.Spec : Prop :=
  ∀ n, P10968953885026456035.a n = A018013 n

theorem P10968953885026456035.correct : P10968953885026456035.Spec := by
  intro n
  simp only [A018013]

end A018013

/-! ## A018013.P16315559632692333329

`floor(A018012(2*n)/A018012(n))`
-/

namespace A018013.P16315559632692333329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018012 (2 * n) : ℚ) / (A018012 n : ℚ)⌋

end

end A018013.P16315559632692333329

namespace A018013

/-- `floor(A018012(2*n)/A018012(n))` -/
def P16315559632692333329.Spec : Prop :=
  ∀ n, P16315559632692333329.a n = A018013 n

end A018013

/-! ## A018013.P16152725483815603523

`ceil(A018014(2*n)/A018014(n))`
-/

namespace A018013.P16152725483815603523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018014 (2 * n) : ℚ) / (A018014 n : ℚ)⌉

end

end A018013.P16152725483815603523

namespace A018013

/-- `ceil(A018014(2*n)/A018014(n))` -/
def P16152725483815603523.Spec : Prop :=
  ∀ n, P16152725483815603523.a n = A018013 n

end A018013

/-! ## A018013.P10578867522774543348

`A054846(A017943(n))`
-/

namespace A018013.P10578867522774543348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054846 (A017943 n).toNat

end

end A018013.P10578867522774543348

namespace A018013

/-- `A054846(A017943(n))` -/
def P10578867522774543348.Spec : Prop :=
  ∀ n, P10578867522774543348.a n = A018013 n

end A018013

/-!
# A018014: Powers of cube root of 13 rounded up.

The programs for A018014, the canonical program `A018014.P17107100277226627898` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018014 has offset 0).

The definition of A018014 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 270 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018014.P17107100277226627898

`A018012(n)+n²%3`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A018014

/-- `A018012(n)+n²%3` -/
def P17107100277226627898.Spec : Prop :=
  ∀ n, P17107100277226627898.a n = A018014 n

theorem P17107100277226627898.correct : P17107100277226627898.Spec := by
  intro n
  simp only [A018014]

end A018014

/-! ## A018014.P15421035665838512320

`A018012(n)+A011655(n)`
-/

namespace A018014.P15421035665838512320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018012 n + A011655 n

end

end A018014.P15421035665838512320

namespace A018014

/-- `A018012(n)+A011655(n)` -/
def P15421035665838512320.Spec : Prop :=
  ∀ n, P15421035665838512320.a n = A018014 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15421035665838512320.correct : P15421035665838512320.Spec := by
  sequence_tactic Tactics.offset_window_closers [A018014] [A018014.P15421035665838512320.a, A018014.P17107100277226627898.a] []

end A018014

/-! ## A018014.P7424677866696015434

`A018012(n)+Δ[A004523(n)]`
-/

namespace A018014.P7424677866696015434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018012 n + (f1 (n + 1) - f1 n)

end

end A018014.P7424677866696015434

namespace A018014

/-- `A018012(n)+Δ[A004523(n)]` -/
def P7424677866696015434.Spec : Prop :=
  ∀ n, P7424677866696015434.a n = A018014 n

end A018014

/-! ## A018014.P11865211266737341414

`A018012(n)+char[A166517(n)]`
-/

namespace A018014.P11865211266737341414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018012 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018014.P11865211266737341414

namespace A018014

/-- `A018012(n)+char[A166517(n)]` -/
def P11865211266737341414.Spec : Prop :=
  ∀ n, P11865211266737341414.a n = A018014 n

end A018014

/-! ## A018014.P12170313178345728597

`A018012(n)+A000035(A002487(n))`
-/

namespace A018014.P12170313178345728597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018012 n + A000035 (A002487 n).toNat

end

end A018014.P12170313178345728597

namespace A018014

/-- `A018012(n)+A000035(A002487(n))` -/
def P12170313178345728597.Spec : Prop :=
  ∀ n, P12170313178345728597.a n = A018014 n

end A018014

/-! ## A018014.P5616598335035592205

`A018012(n)+A000035(A004396(n))`
-/

namespace A018014.P5616598335035592205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018012 n + A000035 (A004396 n).toNat

end

end A018014.P5616598335035592205

namespace A018014

/-- `A018012(n)+A000035(A004396(n))` -/
def P5616598335035592205.Spec : Prop :=
  ∀ n, P5616598335035592205.a n = A018014 n

end A018014

/-! ## A018014.P6990481758640347041

`A018012(n)+A000035(A092942(n))`
-/

namespace A018014.P6990481758640347041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018012 n + A000035 (A092942 n).toNat

end

end A018014.P6990481758640347041

namespace A018014

/-- `A018012(n)+A000035(A092942(n))` -/
def P6990481758640347041.Spec : Prop :=
  ∀ n, P6990481758640347041.a n = A018014 n

end A018014

/-! ## A018014.P1620100204578177221

`A017981(n)+A018012(n)-A017979(n)`
-/

namespace A018014.P1620100204578177221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017981 n + (A018012 n - A017979 n)

end

end A018014.P1620100204578177221

namespace A018014

/-- `A017981(n)+A018012(n)-A017979(n)` -/
def P1620100204578177221.Spec : Prop :=
  ∀ n, P1620100204578177221.a n = A018014 n

/-- Found by the tactic `unfold_references`. -/
theorem P1620100204578177221.correct : P1620100204578177221.Spec := by
  intro n
  simp only [A018014, Nat.add_sub_cancel, A018014.P1620100204578177221.a, A018014.P17107100277226627898.a, A017979, A017979.P8622892110208432116.a, A017981, A017981.P5662669907479920218.a, A018012, A018012.P9595471481189244769.a, A018013, A018013.P10968953885026456035.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018014

/-! ## A018014.P14647854107717960903

`ceil(sqrt(A018012(2*n)))`
-/

namespace A018014.P14647854107717960903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A018012 (2 * n) : ℝ)⌉

end

end A018014.P14647854107717960903

namespace A018014

/-- `ceil(sqrt(A018012(2*n)))` -/
def P14647854107717960903.Spec : Prop :=
  ∀ n, P14647854107717960903.a n = A018014 n

end A018014

/-! ## A018014.P1348567194135674963

`ceil(sqrt(A018013(2*n)))`
-/

namespace A018014.P1348567194135674963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A018013 (2 * n) : ℝ)⌉

end

end A018014.P1348567194135674963

namespace A018014

/-- `ceil(sqrt(A018013(2*n)))` -/
def P1348567194135674963.Spec : Prop :=
  ∀ n, P1348567194135674963.a n = A018014 n

end A018014

/-! ## A018014.P17965173019950679396

`ceil(A018013(2*n)/A018013(n))`
-/

namespace A018014.P17965173019950679396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018013 (2 * n) : ℚ) / (A018013 n : ℚ)⌉

end

end A018014.P17965173019950679396

namespace A018014

/-- `ceil(A018013(2*n)/A018013(n))` -/
def P17965173019950679396.Spec : Prop :=
  ∀ n, P17965173019950679396.a n = A018014 n

end A018014

/-!
# A018015: Powers of cube root of 14 rounded down.

The programs for A018015, the canonical program `A018015.P13557129458488737064` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018015 has offset 0).

The definition of A018015 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 262 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018015.P13557129458488737064

`floor(14^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018015

/-- `floor(14^(n/3))` -/
def P13557129458488737064.Spec : Prop :=
  ∀ n, P13557129458488737064.a n = A018015 n

theorem P13557129458488737064.correct : P13557129458488737064.Spec := by
  intro n
  simp only [A018015]

end A018015

/-! ## A018015.P6798787924274942455

`A018017(n)-n²%3`
-/

namespace A018015.P6798787924274942455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018017 n - ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018015.P6798787924274942455

namespace A018015

/-- `A018017(n)-n²%3` -/
def P6798787924274942455.Spec : Prop :=
  ∀ n, P6798787924274942455.a n = A018015 n

/-- Found by the tactic `unfold_references`. -/
theorem P6798787924274942455.correct : P6798787924274942455.Spec := by
  intro n
  simp only [A018015, Nat.add_sub_cancel, A018015.P6798787924274942455.a, A018015.P13557129458488737064.a, A018017, A018017.P9867344629284296178.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018015

/-! ## A018015.P16473525750275406256

`A018017(n)-A011655(n)`
-/

namespace A018015.P16473525750275406256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018017 n - A011655 n

end

end A018015.P16473525750275406256

namespace A018015

/-- `A018017(n)-A011655(n)` -/
def P16473525750275406256.Spec : Prop :=
  ∀ n, P16473525750275406256.a n = A018015 n

/-- Found by the tactic `unfold_references`. -/
theorem P16473525750275406256.correct : P16473525750275406256.Spec := by
  intro n
  simp only [A018015, Nat.add_sub_cancel, A018015.P16473525750275406256.a, A018015.P13557129458488737064.a, A011655, A011655.P15232422005463079339.a, A018017, A018017.P9867344629284296178.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018015

/-! ## A018015.P9709811262730284369

`A018017(n)-Δ[A004523(n)]`
-/

namespace A018015.P9709811262730284369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018017 n - (f1 (n + 1) - f1 n)

end

end A018015.P9709811262730284369

namespace A018015

/-- `A018017(n)-Δ[A004523(n)]` -/
def P9709811262730284369.Spec : Prop :=
  ∀ n, P9709811262730284369.a n = A018015 n

end A018015

/-! ## A018015.P16220325920454049223

`A018017(n)-char[A166517(n)]`
-/

namespace A018015.P16220325920454049223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018017 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018015.P16220325920454049223

namespace A018015

/-- `A018017(n)-char[A166517(n)]` -/
def P16220325920454049223.Spec : Prop :=
  ∀ n, P16220325920454049223.a n = A018015 n

end A018015

/-! ## A018015.P2402780603207965733

`A018017(n)-A097325(2*n)`
-/

namespace A018015.P2402780603207965733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018017 n - A097325 (2 * n)

end

end A018015.P2402780603207965733

namespace A018015

/-- `A018017(n)-A097325(2*n)` -/
def P2402780603207965733.Spec : Prop :=
  ∀ n, P2402780603207965733.a n = A018015 n

end A018015

/-! ## A018015.P5126885178949844200

`A018017(n)-A000035(A002487(n))`
-/

namespace A018015.P5126885178949844200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018017 n - A000035 (A002487 n).toNat

end

end A018015.P5126885178949844200

namespace A018015

/-- `A018017(n)-A000035(A002487(n))` -/
def P5126885178949844200.Spec : Prop :=
  ∀ n, P5126885178949844200.a n = A018015 n

end A018015

/-! ## A018015.P4864893323278217701

`A018017(n)-A000035(A004396(n))`
-/

namespace A018015.P4864893323278217701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018017 n - A000035 (A004396 n).toNat

end

end A018015.P4864893323278217701

namespace A018015

/-- `A018017(n)-A000035(A004396(n))` -/
def P4864893323278217701.Spec : Prop :=
  ∀ n, P4864893323278217701.a n = A018015 n

end A018015

/-! ## A018015.P8087054558646053186

`A018017(n)-A000035(A092942(n))`
-/

namespace A018015.P8087054558646053186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018017 n - A000035 (A092942 n).toNat

end

end A018015.P8087054558646053186

namespace A018015

/-- `A018017(n)-A000035(A092942(n))` -/
def P8087054558646053186.Spec : Prop :=
  ∀ n, P8087054558646053186.a n = A018015 n

end A018015

/-! ## A018015.P17407020714031149720

`A018017(n)+A018024(n)-A018026(n)`
-/

namespace A018015.P17407020714031149720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018017 n + (A018024 n - A018026 n)

end

end A018015.P17407020714031149720

namespace A018015

/-- `A018017(n)+A018024(n)-A018026(n)` -/
def P17407020714031149720.Spec : Prop :=
  ∀ n, P17407020714031149720.a n = A018015 n

/-- Found by the tactic `unfold_references`. -/
theorem P17407020714031149720.correct : P17407020714031149720.Spec := by
  intro n
  simp only [A018015, Nat.add_sub_cancel, A018015.P17407020714031149720.a, A018015.P13557129458488737064.a, A018017, A018017.P9867344629284296178.a, A018024, A018024.P14954635159169993979.a, A018026, A018026.P9406872516472099550.a, A011655, A011655.P15232422005463079339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018015

/-!
# A018016: Powers of cube root of 14 rounded to nearest integer.

The programs for A018016, the canonical program `A018016.P16812204082695019236` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018016 has offset 0).

The definition of A018016 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 262 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018016.P16812204082695019236

`round(14^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018016

/-- `round(14^(n/3))` -/
def P16812204082695019236.Spec : Prop :=
  ∀ n, P16812204082695019236.a n = A018016 n

theorem P16812204082695019236.correct : P16812204082695019236.Spec := by
  intro n
  simp only [A018016]

end A018016

/-! ## A018016.P5591218668560324097

`floor(A018015(2*n)/A018015(n))`
-/

namespace A018016.P5591218668560324097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018015 (2 * n) : ℚ) / (A018015 n : ℚ)⌋

end

end A018016.P5591218668560324097

namespace A018016

/-- `floor(A018015(2*n)/A018015(n))` -/
def P5591218668560324097.Spec : Prop :=
  ∀ n, P5591218668560324097.a n = A018016 n

end A018016

/-! ## A018016.P6238634916337859149

`ceil(A018017(2*n)/A018017(n))`
-/

namespace A018016.P6238634916337859149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018017 (2 * n) : ℚ) / (A018017 n : ℚ)⌉

end

end A018016.P6238634916337859149

namespace A018016

/-- `ceil(A018017(2*n)/A018017(n))` -/
def P6238634916337859149.Spec : Prop :=
  ∀ n, P6238634916337859149.a n = A018016 n

end A018016

/-! ## A018016.P12617273969203436319

`A018015(n)+A010051(A002478(n))`
-/

namespace A018016.P12617273969203436319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018015 n + A010051 (A002478 n).toNat

end

end A018016.P12617273969203436319

namespace A018016

/-- `A018015(n)+A010051(A002478(n))` -/
def P12617273969203436319.Spec : Prop :=
  ∀ n, P12617273969203436319.a n = A018016 n

end A018016

/-! ## A018016.P937439774422739479

`A144602(A017992(n))+A018015(n)`
-/

namespace A018016.P937439774422739479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144602 (A017992 n).toNat + A018015 n

end

end A018016.P937439774422739479

namespace A018016

/-- `A144602(A017992(n))+A018015(n)` -/
def P937439774422739479.Spec : Prop :=
  ∀ n, P937439774422739479.a n = A018016 n

end A018016

/-!
# A018017: Powers of cube root of 14 rounded up.

The programs for A018017, the canonical program `A018017.P9867344629284296178` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018017 has offset 0).

The definition of A018017 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 262 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018017.P6737578767758619006

`ceil(14^(n/3))`
-/

namespace A018017.P6737578767758619006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(14 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉

end

end A018017.P6737578767758619006

namespace A018017

/-- `ceil(14^(n/3))` -/
def P6737578767758619006.Spec : Prop :=
  ∀ n, P6737578767758619006.a n = A018017 n

end A018017

/-! ## A018017.P9867344629284296178

`A018015(n)+n²%3`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018017

/-- `A018015(n)+n²%3` -/
def P9867344629284296178.Spec : Prop :=
  ∀ n, P9867344629284296178.a n = A018017 n

theorem P9867344629284296178.correct : P9867344629284296178.Spec := by
  intro n
  simp only [A018017]

end A018017

/-! ## A018017.P121197558310786525

`A018015(n)+A011655(n)`
-/

namespace A018017.P121197558310786525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018015 n + A011655 n

end

end A018017.P121197558310786525

namespace A018017

/-- `A018015(n)+A011655(n)` -/
def P121197558310786525.Spec : Prop :=
  ∀ n, P121197558310786525.a n = A018017 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P121197558310786525.correct : P121197558310786525.Spec := by
  sequence_tactic Tactics.offset_window_closers [A018017] [A018017.P121197558310786525.a, A018017.P9867344629284296178.a] []

end A018017

/-! ## A018017.P4235051215416487133

`A018015(n)+Δ[A004523(n)]`
-/

namespace A018017.P4235051215416487133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018015 n + (f1 (n + 1) - f1 n)

end

end A018017.P4235051215416487133

namespace A018017

/-- `A018015(n)+Δ[A004523(n)]` -/
def P4235051215416487133.Spec : Prop :=
  ∀ n, P4235051215416487133.a n = A018017 n

end A018017

/-! ## A018017.P5473117939613963242

`A018015(n)+char[A166517(n)]`
-/

namespace A018017.P5473117939613963242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018015 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018017.P5473117939613963242

namespace A018017

/-- `A018015(n)+char[A166517(n)]` -/
def P5473117939613963242.Spec : Prop :=
  ∀ n, P5473117939613963242.a n = A018017 n

end A018017

/-! ## A018017.P15528248036916295834

`A097325(2*n)+A018015(n)`
-/

namespace A018017.P15528248036916295834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 (2 * n) + A018015 n

end

end A018017.P15528248036916295834

namespace A018017

/-- `A097325(2*n)+A018015(n)` -/
def P15528248036916295834.Spec : Prop :=
  ∀ n, P15528248036916295834.a n = A018017 n

end A018017

/-! ## A018017.P1910741018498841321

`A018015(n)+A000035(A002487(n))`
-/

namespace A018017.P1910741018498841321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018015 n + A000035 (A002487 n).toNat

end

end A018017.P1910741018498841321

namespace A018017

/-- `A018015(n)+A000035(A002487(n))` -/
def P1910741018498841321.Spec : Prop :=
  ∀ n, P1910741018498841321.a n = A018017 n

end A018017

/-! ## A018017.P16165031160962265378

`A018015(n)+A000035(A004396(n))`
-/

namespace A018017.P16165031160962265378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018015 n + A000035 (A004396 n).toNat

end

end A018017.P16165031160962265378

namespace A018017

/-- `A018015(n)+A000035(A004396(n))` -/
def P16165031160962265378.Spec : Prop :=
  ∀ n, P16165031160962265378.a n = A018017 n

end A018017

/-! ## A018017.P8969823067336200089

`A018015(n)+A000035(A092942(n))`
-/

namespace A018017.P8969823067336200089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018015 n + A000035 (A092942 n).toNat

end

end A018017.P8969823067336200089

namespace A018017

/-- `A018015(n)+A000035(A092942(n))` -/
def P8969823067336200089.Spec : Prop :=
  ∀ n, P8969823067336200089.a n = A018017 n

end A018017

/-! ## A018017.P15816539668256896989

`A017981(n)+A018015(n)-A017979(n)`
-/

namespace A018017.P15816539668256896989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017981 n + (A018015 n - A017979 n)

end

end A018017.P15816539668256896989

namespace A018017

/-- `A017981(n)+A018015(n)-A017979(n)` -/
def P15816539668256896989.Spec : Prop :=
  ∀ n, P15816539668256896989.a n = A018017 n

/-- Found by the tactic `unfold_references`. -/
theorem P15816539668256896989.correct : P15816539668256896989.Spec := by
  intro n
  simp only [A018017, Nat.add_sub_cancel, A018017.P15816539668256896989.a, A018017.P9867344629284296178.a, A017979, A017979.P8622892110208432116.a, A017981, A017981.P5662669907479920218.a, A018015, A018015.P13557129458488737064.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018017

/-!
# A018018: Powers of cube root of 15 rounded down.

The programs for A018018, the canonical program `A018018.P6699755399368029623` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018018 has offset 0).

The definition of A018018 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 256 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018018.P6699755399368029623

`floor(15^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018018

/-- `floor(15^(n/3))` -/
def P6699755399368029623.Spec : Prop :=
  ∀ n, P6699755399368029623.a n = A018018 n

theorem P6699755399368029623.correct : P6699755399368029623.Spec := by
  intro n
  simp only [A018018]

end A018018

/-! ## A018018.P12401209431734998492

`A018020(n)-A011655(n)`
-/

namespace A018018.P12401209431734998492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018020 n - A011655 n

end

end A018018.P12401209431734998492

namespace A018018

/-- `A018020(n)-A011655(n)` -/
def P12401209431734998492.Spec : Prop :=
  ∀ n, P12401209431734998492.a n = A018018 n

/-- Found by the tactic `unfold_references`. -/
theorem P12401209431734998492.correct : P12401209431734998492.Spec := by
  intro n
  simp only [A018018, Nat.add_sub_cancel, A018018.P12401209431734998492.a, A018018.P6699755399368029623.a, A011655, A011655.P15232422005463079339.a, A018020, A018020.P4086690302044614733.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018018

/-! ## A018018.P1694897580181259191

`A018020(n)-A128834(n)²`
-/

namespace A018018.P1694897580181259191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018020 n - A128834 n ^ 2

end

end A018018.P1694897580181259191

namespace A018018

/-- `A018020(n)-A128834(n)²` -/
def P1694897580181259191.Spec : Prop :=
  ∀ n, P1694897580181259191.a n = A018018 n

end A018018

/-! ## A018018.P5205403765567848583

`A018020(n)-Δ[A004523(n)]`
-/

namespace A018018.P5205403765567848583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018020 n - (f1 (n + 1) - f1 n)

end

end A018018.P5205403765567848583

namespace A018018

/-- `A018020(n)-Δ[A004523(n)]` -/
def P5205403765567848583.Spec : Prop :=
  ∀ n, P5205403765567848583.a n = A018018 n

end A018018

/-! ## A018018.P13008762365938042404

`A018020(n)-char[A166517(n)]`
-/

namespace A018018.P13008762365938042404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018020 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018018.P13008762365938042404

namespace A018018

/-- `A018020(n)-char[A166517(n)]` -/
def P13008762365938042404.Spec : Prop :=
  ∀ n, P13008762365938042404.a n = A018018 n

end A018018

/-! ## A018018.P989349102897941033

`A018020(n)-and(1, A000045(n))`
-/

namespace A018018.P989349102897941033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018020 n - Int.land 1 (A000045 n)

end

end A018018.P989349102897941033

namespace A018018

/-- `A018020(n)-and(1, A000045(n))` -/
def P989349102897941033.Spec : Prop :=
  ∀ n, P989349102897941033.a n = A018018 n

end A018018

/-! ## A018018.P11596663224185768680

`A018020(n)-A000035(A004396(n))`
-/

namespace A018018.P11596663224185768680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018020 n - A000035 (A004396 n).toNat

end

end A018018.P11596663224185768680

namespace A018018

/-- `A018020(n)-A000035(A004396(n))` -/
def P11596663224185768680.Spec : Prop :=
  ∀ n, P11596663224185768680.a n = A018018 n

end A018018

/-! ## A018018.P2655961858337533152

`A018020(n)-A000035(A092942(n))`
-/

namespace A018018.P2655961858337533152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018020 n - A000035 (A092942 n).toNat

end

end A018018.P2655961858337533152

namespace A018018

/-- `A018020(n)-A000035(A092942(n))` -/
def P2655961858337533152.Spec : Prop :=
  ∀ n, P2655961858337533152.a n = A018018 n

end A018018

/-!
# A018019: Powers of cube root of 15 rounded to nearest integer.

The programs for A018019, the canonical program `A018019.P8371660953020754817` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018019 has offset 0).

The definition of A018019 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 256 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018019.P8371660953020754817

`round(15^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018019

/-- `round(15^(n/3))` -/
def P8371660953020754817.Spec : Prop :=
  ∀ n, P8371660953020754817.a n = A018019 n

theorem P8371660953020754817.correct : P8371660953020754817.Spec := by
  intro n
  simp only [A018019]

end A018019

/-! ## A018019.P875351987921246009

`ceil(A018018(2*n)/A018020(n))`
-/

namespace A018019.P875351987921246009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018018 (2 * n) : ℚ) / (A018020 n : ℚ)⌉

end

end A018019.P875351987921246009

namespace A018019

/-- `ceil(A018018(2*n)/A018020(n))` -/
def P875351987921246009.Spec : Prop :=
  ∀ n, P875351987921246009.a n = A018019 n

end A018019

/-! ## A018019.P13224390655071884409

`A294937(A185265(n))+A018018(n)`
-/

namespace A018019.P13224390655071884409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294937 (A185265 n).toNat + A018018 n

end

end A018019.P13224390655071884409

namespace A018019

/-- `A294937(A185265(n))+A018018(n)` -/
def P13224390655071884409.Spec : Prop :=
  ∀ n, P13224390655071884409.a n = A018019 n

end A018019

/-! ## A018019.P13803512365813351715

`A079978(A134914(2^n))+A018018(n)`
-/

namespace A018019.P13803512365813351715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A134914 (2 ^ n)).toNat + A018018 n

end

end A018019.P13803512365813351715

namespace A018019

/-- `A079978(A134914(2^n))+A018018(n)` -/
def P13803512365813351715.Spec : Prop :=
  ∀ n, P13803512365813351715.a n = A018019 n

end A018019

/-! ## A018019.P13384569997790212592

`or(floor(15^(n/3)), A079978(floor(9^(n/3))))`
-/

namespace A018019.P13384569997790212592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ⌊(15 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ (A079978 ⌊(9 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋.toNat)

end

end A018019.P13384569997790212592

namespace A018019

/-- `or(floor(15^(n/3)), A079978(floor(9^(n/3))))` -/
def P13384569997790212592.Spec : Prop :=
  ∀ n, P13384569997790212592.a n = A018019 n

end A018019

/-!
# A018020: Powers of cube root of 15 rounded up.

The programs for A018020, the canonical program `A018020.P4086690302044614733` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018020 has offset 0).

The definition of A018020 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 256 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018020.P14027994481881703166

`ceil(15^(n/3))`
-/

namespace A018020.P14027994481881703166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(15 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉

end

end A018020.P14027994481881703166

namespace A018020

/-- `ceil(15^(n/3))` -/
def P14027994481881703166.Spec : Prop :=
  ∀ n, P14027994481881703166.a n = A018020 n

end A018020

/-! ## A018020.P4086690302044614733

`A018018(n)+n²%3`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018020

/-- `A018018(n)+n²%3` -/
def P4086690302044614733.Spec : Prop :=
  ∀ n, P4086690302044614733.a n = A018020 n

theorem P4086690302044614733.correct : P4086690302044614733.Spec := by
  intro n
  simp only [A018020]

end A018020

/-! ## A018020.P9510261026770109982

`A018018(n)+A011655(n)`
-/

namespace A018020.P9510261026770109982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018018 n + A011655 n

end

end A018020.P9510261026770109982

namespace A018020

/-- `A018018(n)+A011655(n)` -/
def P9510261026770109982.Spec : Prop :=
  ∀ n, P9510261026770109982.a n = A018020 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P9510261026770109982.correct : P9510261026770109982.Spec := by
  sequence_tactic Tactics.offset_window_closers [A018020] [A018020.P9510261026770109982.a, A018020.P4086690302044614733.a] []

end A018020

/-! ## A018020.P8193313370158591553

`A018018(n)+Δ[A004523(n)]`
-/

namespace A018020.P8193313370158591553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018018 n + (f1 (n + 1) - f1 n)

end

end A018020.P8193313370158591553

namespace A018020

/-- `A018018(n)+Δ[A004523(n)]` -/
def P8193313370158591553.Spec : Prop :=
  ∀ n, P8193313370158591553.a n = A018020 n

end A018020

/-! ## A018020.P1093880535114691434

`A018018(n)+char[A166517(n)]`
-/

namespace A018020.P1093880535114691434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018018 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018020.P1093880535114691434

namespace A018020

/-- `A018018(n)+char[A166517(n)]` -/
def P1093880535114691434.Spec : Prop :=
  ∀ n, P1093880535114691434.a n = A018020 n

end A018020

/-! ## A018020.P7629417457711576616

`A018018(n)+1-A079978(n)`
-/

namespace A018020.P7629417457711576616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018018 n + (1 - A079978 n)

end

end A018020.P7629417457711576616

namespace A018020

/-- `A018018(n)+1-A079978(n)` -/
def P7629417457711576616.Spec : Prop :=
  ∀ n, P7629417457711576616.a n = A018020 n

end A018020

/-! ## A018020.P15100865670519072225

`A097325(2*n)+A018018(n)`
-/

namespace A018020.P15100865670519072225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 (2 * n) + A018018 n

end

end A018020.P15100865670519072225

namespace A018020

/-- `A097325(2*n)+A018018(n)` -/
def P15100865670519072225.Spec : Prop :=
  ∀ n, P15100865670519072225.a n = A018020 n

end A018020

/-! ## A018020.P13967203254788869344

`A018018(n)+A000035(A002487(n))`
-/

namespace A018020.P13967203254788869344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018018 n + A000035 (A002487 n).toNat

end

end A018020.P13967203254788869344

namespace A018020

/-- `A018018(n)+A000035(A002487(n))` -/
def P13967203254788869344.Spec : Prop :=
  ∀ n, P13967203254788869344.a n = A018020 n

end A018020

/-! ## A018020.P7609165836994527286

`A018018(n)+A000035(A004396(n))`
-/

namespace A018020.P7609165836994527286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018018 n + A000035 (A004396 n).toNat

end

end A018020.P7609165836994527286

namespace A018020

/-- `A018018(n)+A000035(A004396(n))` -/
def P7609165836994527286.Spec : Prop :=
  ∀ n, P7609165836994527286.a n = A018020 n

end A018020

/-! ## A018020.P17298011724416401182

`A018018(n)+A000035(A092942(n))`
-/

namespace A018020.P17298011724416401182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018018 n + A000035 (A092942 n).toNat

end

end A018020.P17298011724416401182

namespace A018020

/-- `A018018(n)+A000035(A092942(n))` -/
def P17298011724416401182.Spec : Prop :=
  ∀ n, P17298011724416401182.a n = A018020 n

end A018020

/-! ## A018020.P3066475174050346610

`A017981(n)+A018018(n)-A017979(n)`
-/

namespace A018020.P3066475174050346610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017981 n + (A018018 n - A017979 n)

end

end A018020.P3066475174050346610

namespace A018020

/-- `A017981(n)+A018018(n)-A017979(n)` -/
def P3066475174050346610.Spec : Prop :=
  ∀ n, P3066475174050346610.a n = A018020 n

/-- Found by the tactic `unfold_references`. -/
theorem P3066475174050346610.correct : P3066475174050346610.Spec := by
  intro n
  simp only [A018020, Nat.add_sub_cancel, A018020.P3066475174050346610.a, A018020.P4086690302044614733.a, A017979, A017979.P8622892110208432116.a, A017981, A017981.P5662669907479920218.a, A018018, A018018.P6699755399368029623.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018020

/-!
# A018021: Powers of cube root of 16 rounded down.

The programs for A018021, the canonical program `A018021.P7508653445478068740` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018021 has offset 0).

The definition of A018021 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 250 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018021.P193528024668275048

`floor(16^(n/3))`
-/

namespace A018021.P193528024668275048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(16 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋

end

end A018021.P193528024668275048

namespace A018021

/-- `floor(16^(n/3))` -/
def P193528024668275048.Spec : Prop :=
  ∀ n, P193528024668275048.a n = A018021 n

end A018021

/-! ## A018021.P8419927873674318278

`ceil(16^(n/3))-n²%3`
-/

namespace A018021.P8419927873674318278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(16 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉ - ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018021.P8419927873674318278

namespace A018021

/-- `ceil(16^(n/3))-n²%3` -/
def P8419927873674318278.Spec : Prop :=
  ∀ n, P8419927873674318278.a n = A018021 n

end A018021

/-! ## A018021.P7508653445478068740

`A017985(2*n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A018021

/-- `A017985(2*n)` -/
def P7508653445478068740.Spec : Prop :=
  ∀ n, P7508653445478068740.a n = A018021 n

theorem P7508653445478068740.correct : P7508653445478068740.Spec := by
  intro n
  simp only [A018021]

end A018021

/-! ## A018021.P12395949191984689339

`A017979(4*n)`
-/

namespace A018021.P12395949191984689339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017979 (4 * n)

end

end A018021.P12395949191984689339

namespace A018021

/-- `A017979(4*n)` -/
def P12395949191984689339.Spec : Prop :=
  ∀ n, P12395949191984689339.a n = A018021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12395949191984689339.correct : P12395949191984689339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018021] [A018021.P12395949191984689339.a, A018021.P7508653445478068740.a] [A017979, A017979.P8622892110208432116.a, A017985, A017985.P1637897509349652819.a, A011655, A011655.P15232422005463079339.a, A017981, A017981.P5662669907479920218.a]

end A018021

/-! ## A018021.P2261674435663849436

`record[A017985(n%4+n)]`
-/

namespace A018021.P2261674435663849436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017985 (n % 4 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018021.P2261674435663849436

namespace A018021

/-- `record[A017985(n%4+n)]` -/
def P2261674435663849436.Spec : Prop :=
  ∀ n, P2261674435663849436.a n = A018021 n

end A018021

/-! ## A018021.P14646556989948709532

`A018023(n)-A011655(n)`
-/

namespace A018021.P14646556989948709532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018023 n - A011655 n

end

end A018021.P14646556989948709532

namespace A018021

/-- `A018023(n)-A011655(n)` -/
def P14646556989948709532.Spec : Prop :=
  ∀ n, P14646556989948709532.a n = A018021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14646556989948709532.correct : P14646556989948709532.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018021] [A018021.P14646556989948709532.a, A018021.P7508653445478068740.a] [A011655, A011655.P15232422005463079339.a, A017985, A017985.P1637897509349652819.a, A018023, A018023.P2764851076062228804.a, A017981, A017981.P5662669907479920218.a, A017987, A017987.P11170690977755083932.a]

end A018021

/-! ## A018021.P1549200638247677086

`A018023(n)-abs(A102283(n))`
-/

namespace A018021.P1549200638247677086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018023 n - |A102283 n|

end

end A018021.P1549200638247677086

namespace A018021

/-- `A018023(n)-abs(A102283(n))` -/
def P1549200638247677086.Spec : Prop :=
  ∀ n, P1549200638247677086.a n = A018021 n

end A018021

/-! ## A018021.P17827374244227870358

`A018023(n)-Δ[A004523(n)]`
-/

namespace A018021.P17827374244227870358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018023 n - (f1 (n + 1) - f1 n)

end

end A018021.P17827374244227870358

namespace A018021

/-- `A018023(n)-Δ[A004523(n)]` -/
def P17827374244227870358.Spec : Prop :=
  ∀ n, P17827374244227870358.a n = A018021 n

end A018021

/-! ## A018021.P9272713914904339301

`A018023(n)-char[A166517(n)]`
-/

namespace A018021.P9272713914904339301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018023 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018021.P9272713914904339301

namespace A018021

/-- `A018023(n)-char[A166517(n)]` -/
def P9272713914904339301.Spec : Prop :=
  ∀ n, P9272713914904339301.a n = A018021 n

end A018021

/-! ## A018021.P3966749514745342405

`A017987(2*n)-A011655(n)`
-/

namespace A018021.P3966749514745342405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017987 (2 * n) - A011655 n

end

end A018021.P3966749514745342405

namespace A018021

/-- `A017987(2*n)-A011655(n)` -/
def P3966749514745342405.Spec : Prop :=
  ∀ n, P3966749514745342405.a n = A018021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3966749514745342405.correct : P3966749514745342405.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018021] [A018021.P3966749514745342405.a, A018021.P7508653445478068740.a] [A011655, A011655.P15232422005463079339.a, A017985, A017985.P1637897509349652819.a, A017987, A017987.P11170690977755083932.a, A017981, A017981.P5662669907479920218.a]

end A018021

/-! ## A018021.P8636073022815303234

`A018023(n)-A097325(2*n)`
-/

namespace A018021.P8636073022815303234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018023 n - A097325 (2 * n)

end

end A018021.P8636073022815303234

namespace A018021

/-- `A018023(n)-A097325(2*n)` -/
def P8636073022815303234.Spec : Prop :=
  ∀ n, P8636073022815303234.a n = A018021 n

end A018021

/-! ## A018021.P15510012480023708801

`A017987(2*n)-Δ[A004523(n)]`
-/

namespace A018021.P15510012480023708801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017987 (2 * n) - (f1 (n + 1) - f1 n)

end

end A018021.P15510012480023708801

namespace A018021

/-- `A017987(2*n)-Δ[A004523(n)]` -/
def P15510012480023708801.Spec : Prop :=
  ∀ n, P15510012480023708801.a n = A018021 n

end A018021

/-! ## A018021.P3490812632235410125

`A018023(n)-char[A001651(n+1)]`
-/

namespace A018021.P3490812632235410125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018023 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018021.P3490812632235410125

namespace A018021

/-- `A018023(n)-char[A001651(n+1)]` -/
def P3490812632235410125.Spec : Prop :=
  ∀ n, P3490812632235410125.a n = A018021 n

end A018021

/-! ## A018021.P12088985914312787407

`A017987(2*n)+A079978(n)-1`
-/

namespace A018021.P12088985914312787407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017987 (2 * n) + (A079978 n - 1)

end

end A018021.P12088985914312787407

namespace A018021

/-- `A017987(2*n)+A079978(n)-1` -/
def P12088985914312787407.Spec : Prop :=
  ∀ n, P12088985914312787407.a n = A018021 n

end A018021

/-! ## A018021.P8785702941342968458

`record[A017985(A335358(A008585(n)))]`
-/

namespace A018021.P8785702941342968458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017985 (A335358 (A008585 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018021.P8785702941342968458

namespace A018021

/-- `record[A017985(A335358(A008585(n)))]` -/
def P8785702941342968458.Spec : Prop :=
  ∀ n, P8785702941342968458.a n = A018021 n

end A018021

/-! ## A018021.P3458656046272945712

`A018023(n)-A000035(A002487(n))`
-/

namespace A018021.P3458656046272945712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018023 n - A000035 (A002487 n).toNat

end

end A018021.P3458656046272945712

namespace A018021

/-- `A018023(n)-A000035(A002487(n))` -/
def P3458656046272945712.Spec : Prop :=
  ∀ n, P3458656046272945712.a n = A018021 n

end A018021

/-! ## A018021.P8754914131143724563

`A018023(n)-A000035(A004396(n))`
-/

namespace A018021.P8754914131143724563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018023 n - A000035 (A004396 n).toNat

end

end A018021.P8754914131143724563

namespace A018021

/-- `A018023(n)-A000035(A004396(n))` -/
def P8754914131143724563.Spec : Prop :=
  ∀ n, P8754914131143724563.a n = A018021 n

end A018021

/-! ## A018021.P15214727169763333234

`A017981(A008586(n))-A011655(n)`
-/

namespace A018021.P15214727169763333234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017981 (A008586 n).toNat - A011655 n

end

end A018021.P15214727169763333234

namespace A018021

/-- `A017981(A008586(n))-A011655(n)` -/
def P15214727169763333234.Spec : Prop :=
  ∀ n, P15214727169763333234.a n = A018021 n

end A018021

/-! ## A018021.P9544509139536612802

`A018023(n)-A000035(A092942(n))`
-/

namespace A018021.P9544509139536612802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018023 n - A000035 (A092942 n).toNat

end

end A018021.P9544509139536612802

namespace A018021

/-- `A018023(n)-A000035(A092942(n))` -/
def P9544509139536612802.Spec : Prop :=
  ∀ n, P9544509139536612802.a n = A018021 n

end A018021

/-! ## A018021.P9284830679511687013

`A018023(n)-A102283(n²)`
-/

namespace A018021.P9284830679511687013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018023 n - A102283 (n ^ 2)

end

end A018021.P9284830679511687013

namespace A018021

/-- `A018023(n)-A102283(n²)` -/
def P9284830679511687013.Spec : Prop :=
  ∀ n, P9284830679511687013.a n = A018021 n

end A018021

/-!
# A018022: Powers of cube root of 16 rounded to nearest integer.

The programs for A018022, the canonical program `A018022.P11346396830169355532` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018022 has offset 0).

The definition of A018022 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 250 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018022.P16509997459371040818

`round(16^(n/3))`
-/

namespace A018022.P16509997459371040818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((16 : ℝ) ^ ((n : ℚ) / 3 : ℝ))

end

end A018022.P16509997459371040818

namespace A018022

/-- `round(16^(n/3))` -/
def P16509997459371040818.Spec : Prop :=
  ∀ n, P16509997459371040818.a n = A018022 n

end A018022

/-! ## A018022.P11346396830169355532

`A017986(2*n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018022

/-- `A017986(2*n)` -/
def P11346396830169355532.Spec : Prop :=
  ∀ n, P11346396830169355532.a n = A018022 n

theorem P11346396830169355532.correct : P11346396830169355532.Spec := by
  intro n
  simp only [A018022]

end A018022

/-! ## A018022.P10877076638461446336

`A017980(4*n)`
-/

namespace A018022.P10877076638461446336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017980 (4 * n)

end

end A018022.P10877076638461446336

namespace A018022

/-- `A017980(4*n)` -/
def P10877076638461446336.Spec : Prop :=
  ∀ n, P10877076638461446336.a n = A018022 n

end A018022

/-! ## A018022.P1712227145226185670

`record[gcd(n%2, A017986(n))]`
-/

namespace A018022.P1712227145226185670
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n % 2 : ℕ) : ℤ) (A017986 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018022.P1712227145226185670

namespace A018022

/-- `record[gcd(n%2, A017986(n))]` -/
def P1712227145226185670.Spec : Prop :=
  ∀ n, (P1712227145226185670.a n : ℤ) = A018022 n

end A018022

/-! ## A018022.P8935412490324125184

`record[A017986(A014681(n))]`
-/

namespace A018022.P8935412490324125184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017986 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018022.P8935412490324125184

namespace A018022

/-- `record[A017986(A014681(n))]` -/
def P8935412490324125184.Spec : Prop :=
  ∀ n, P8935412490324125184.a n = A018022 n

end A018022

/-! ## A018022.P3573795053174867304

`floor(A018021(2*n)/A018021(n))`
-/

namespace A018022.P3573795053174867304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018021 (2 * n) : ℚ) / (A018021 n : ℚ)⌋

end

end A018022.P3573795053174867304

namespace A018022

/-- `floor(A018021(2*n)/A018021(n))` -/
def P3573795053174867304.Spec : Prop :=
  ∀ n, P3573795053174867304.a n = A018022 n

end A018022

/-! ## A018022.P915390368920567172

`ceil(A018023(2*n)/A018023(n))`
-/

namespace A018022.P915390368920567172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018023 (2 * n) : ℚ) / (A018023 n : ℚ)⌉

end

end A018022.P915390368920567172

namespace A018022

/-- `ceil(A018023(2*n)/A018023(n))` -/
def P915390368920567172.Spec : Prop :=
  ∀ n, P915390368920567172.a n = A018022 n

end A018022

/-!
# A018023: Powers of cube root of 16 rounded up.

The programs for A018023, the canonical program `A018023.P2764851076062228804` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018023 has offset 0).

The definition of A018023 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 250 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018023.P18130824084568468049

`ceil(16^(n/3))`
-/

namespace A018023.P18130824084568468049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(16 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉

end

end A018023.P18130824084568468049

namespace A018023

/-- `ceil(16^(n/3))` -/
def P18130824084568468049.Spec : Prop :=
  ∀ n, P18130824084568468049.a n = A018023 n

end A018023

/-! ## A018023.P17024777934651818658

`floor(16^(n/3))+n²%3`
-/

namespace A018023.P17024777934651818658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(16 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018023.P17024777934651818658

namespace A018023

/-- `floor(16^(n/3))+n²%3` -/
def P17024777934651818658.Spec : Prop :=
  ∀ n, P17024777934651818658.a n = A018023 n

end A018023

/-! ## A018023.P2764851076062228804

`A017987(2*n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A018023

/-- `A017987(2*n)` -/
def P2764851076062228804.Spec : Prop :=
  ∀ n, P2764851076062228804.a n = A018023 n

theorem P2764851076062228804.correct : P2764851076062228804.Spec := by
  intro n
  simp only [A018023]

end A018023

/-! ## A018023.P14577558790932913553

`A017981(4*n)`
-/

namespace A018023.P14577558790932913553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017981 (4 * n)

end

end A018023.P14577558790932913553

namespace A018023

/-- `A017981(4*n)` -/
def P14577558790932913553.Spec : Prop :=
  ∀ n, P14577558790932913553.a n = A018023 n

/-- Found by the tactic `unfold_references`. -/
theorem P14577558790932913553.correct : P14577558790932913553.Spec := by
  intro n
  simp only [A018023, Nat.add_sub_cancel, A018023.P14577558790932913553.a, A018023.P2764851076062228804.a, A017981, A017981.P5662669907479920218.a, A017987, A017987.P11170690977755083932.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018023

/-! ## A018023.P11689662864246423370

`record[A017987(n)/(-1)^n]`
-/

namespace A018023.P11689662864246423370
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017987 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018023.P11689662864246423370

namespace A018023

/-- `record[A017987(n)/(-1)^n]` -/
def P11689662864246423370.Spec : Prop :=
  ∀ n, P11689662864246423370.a n = (A018023 n : ℚ)

end A018023

/-! ## A018023.P1310884047974695567

`A011655(n)+floor(16^(n/3))`
-/

namespace A018023.P1310884047974695567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 n + ⌊(16 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋

end

end A018023.P1310884047974695567

namespace A018023

/-- `A011655(n)+floor(16^(n/3))` -/
def P1310884047974695567.Spec : Prop :=
  ∀ n, P1310884047974695567.a n = A018023 n

end A018023

/-! ## A018023.P14640501943613344665

`floor(16^(n/3))+abs(A102283(n))`
-/

namespace A018023.P14640501943613344665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(16 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + |A102283 n|

end

end A018023.P14640501943613344665

namespace A018023

/-- `floor(16^(n/3))+abs(A102283(n))` -/
def P14640501943613344665.Spec : Prop :=
  ∀ n, P14640501943613344665.a n = A018023 n

end A018023

/-! ## A018023.P17058369668438768349

`floor(16^(n/3))+abs(A128834(n))`
-/

namespace A018023.P17058369668438768349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(16 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + |A128834 n|

end

end A018023.P17058369668438768349

namespace A018023

/-- `floor(16^(n/3))+abs(A128834(n))` -/
def P17058369668438768349.Spec : Prop :=
  ∀ n, P17058369668438768349.a n = A018023 n

end A018023

/-! ## A018023.P16046043756286502303

`A018021(n)+A011655(n)`
-/

namespace A018023.P16046043756286502303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018021 n + A011655 n

end

end A018023.P16046043756286502303

namespace A018023

/-- `A018021(n)+A011655(n)` -/
def P16046043756286502303.Spec : Prop :=
  ∀ n, P16046043756286502303.a n = A018023 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16046043756286502303.correct : P16046043756286502303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018023] [A018023.P16046043756286502303.a, A018023.P2764851076062228804.a] [A011655, A011655.P15232422005463079339.a, A017987, A017987.P11170690977755083932.a, A018021, A018021.P7508653445478068740.a, A017981, A017981.P5662669907479920218.a, A017985, A017985.P1637897509349652819.a]

end A018023

/-! ## A018023.P12205722500425139047

`A018021(n)+Δ[A004523(n)]`
-/

namespace A018023.P12205722500425139047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018021 n + (f1 (n + 1) - f1 n)

end

end A018023.P12205722500425139047

namespace A018023

/-- `A018021(n)+Δ[A004523(n)]` -/
def P12205722500425139047.Spec : Prop :=
  ∀ n, P12205722500425139047.a n = A018023 n

end A018023

/-! ## A018023.P5180888569216733275

`A018021(n)+char[A166517(n)]`
-/

namespace A018023.P5180888569216733275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018021 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018023.P5180888569216733275

namespace A018023

/-- `A018021(n)+char[A166517(n)]` -/
def P5180888569216733275.Spec : Prop :=
  ∀ n, P5180888569216733275.a n = A018023 n

end A018023

/-! ## A018023.P18312336556429941400

`A017985(2*n)+A011655(n)`
-/

namespace A018023.P18312336556429941400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017985 (2 * n) + A011655 n

end

end A018023.P18312336556429941400

namespace A018023

/-- `A017985(2*n)+A011655(n)` -/
def P18312336556429941400.Spec : Prop :=
  ∀ n, P18312336556429941400.a n = A018023 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18312336556429941400.correct : P18312336556429941400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018023] [A018023.P18312336556429941400.a, A018023.P2764851076062228804.a] [A011655, A011655.P15232422005463079339.a, A017985, A017985.P1637897509349652819.a, A017987, A017987.P11170690977755083932.a, A017981, A017981.P5662669907479920218.a]

end A018023

/-! ## A018023.P11392125060182807399

`A097325(2*n)+A018021(n)`
-/

namespace A018023.P11392125060182807399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 (2 * n) + A018021 n

end

end A018023.P11392125060182807399

namespace A018023

/-- `A097325(2*n)+A018021(n)` -/
def P11392125060182807399.Spec : Prop :=
  ∀ n, P11392125060182807399.a n = A018023 n

end A018023

/-! ## A018023.P8025920222749105271

`A017985(2*n)+1-A079978(n)`
-/

namespace A018023.P8025920222749105271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017985 (2 * n) + (1 - A079978 n)

end

end A018023.P8025920222749105271

namespace A018023

/-- `A017985(2*n)+1-A079978(n)` -/
def P8025920222749105271.Spec : Prop :=
  ∀ n, P8025920222749105271.a n = A018023 n

end A018023

/-! ## A018023.P10879073241962715275

`record[A017981(A005843(n))/A006519(n+1)]`
-/

namespace A018023.P10879073241962715275
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017981 (A005843 n).toNat : ℚ) / (A006519 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018023.P10879073241962715275

namespace A018023

/-- `record[A017981(A005843(n))/A006519(n+1)]` -/
def P10879073241962715275.Spec : Prop :=
  ∀ n, P10879073241962715275.a n = (A018023 n : ℚ)

end A018023

/-! ## A018023.P4893635330632746166

`A079978(n+2)+A079978(n+1)+A017985(2*n)`
-/

namespace A018023.P4893635330632746166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (n + 2) + (A079978 (n + 1) + A017985 (2 * n))

end

end A018023.P4893635330632746166

namespace A018023

/-- `A079978(n+2)+A079978(n+1)+A017985(2*n)` -/
def P4893635330632746166.Spec : Prop :=
  ∀ n, P4893635330632746166.a n = A018023 n

end A018023

/-! ## A018023.P73931405176579850

`A017985(2*n)+A018026(2*n)-A018024(2*n)`
-/

namespace A018023.P73931405176579850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017985 (2 * n) + (A018026 (2 * n) - A018024 (2 * n))

end

end A018023.P73931405176579850

namespace A018023

/-- `A017985(2*n)+A018026(2*n)-A018024(2*n)` -/
def P73931405176579850.Spec : Prop :=
  ∀ n, P73931405176579850.a n = A018023 n

/-- Found by the tactic `unfold_references`. -/
theorem P73931405176579850.correct : P73931405176579850.Spec := by
  intro n
  simp only [A018023, Nat.add_sub_cancel, A018023.P73931405176579850.a, A018023.P2764851076062228804.a, A017985, A017985.P1637897509349652819.a, A017987, A017987.P11170690977755083932.a, A018024, A018024.P14954635159169993979.a, A018026, A018026.P9406872516472099550.a, A011655, A011655.P15232422005463079339.a, A017981, A017981.P5662669907479920218.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018023

/-!
# A018024: Powers of cube root of 17 rounded down.

The programs for A018024, the canonical program `A018024.P14954635159169993979` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018024 has offset 0).

The definition of A018024 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 244 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018024.P14954635159169993979

`floor(17^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018024

/-- `floor(17^(n/3))` -/
def P14954635159169993979.Spec : Prop :=
  ∀ n, P14954635159169993979.a n = A018024 n

theorem P14954635159169993979.correct : P14954635159169993979.Spec := by
  intro n
  simp only [A018024]

end A018024

/-! ## A018024.P2216368907861256446

`ceil(17^(n/3))-char[A166517(n)]`
-/

namespace A018024.P2216368907861256446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(17 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉ - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018024.P2216368907861256446

namespace A018024

/-- `ceil(17^(n/3))-char[A166517(n)]` -/
def P2216368907861256446.Spec : Prop :=
  ∀ n, P2216368907861256446.a n = A018024 n

end A018024

/-! ## A018024.P3759249361179221348

`ceil(17^(n/3))-char[A001651(n+1)]`
-/

namespace A018024.P3759249361179221348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(17 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉ - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018024.P3759249361179221348

namespace A018024

/-- `ceil(17^(n/3))-char[A001651(n+1)]` -/
def P3759249361179221348.Spec : Prop :=
  ∀ n, P3759249361179221348.a n = A018024 n

end A018024

/-! ## A018024.P9836620003863693024

`A018026(n)-A011655(n)`
-/

namespace A018024.P9836620003863693024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018026 n - A011655 n

end

end A018024.P9836620003863693024

namespace A018024

/-- `A018026(n)-A011655(n)` -/
def P9836620003863693024.Spec : Prop :=
  ∀ n, P9836620003863693024.a n = A018024 n

/-- Found by the tactic `unfold_references`. -/
theorem P9836620003863693024.correct : P9836620003863693024.Spec := by
  intro n
  simp only [A018024, Nat.add_sub_cancel, A018024.P9836620003863693024.a, A018024.P14954635159169993979.a, A011655, A011655.P15232422005463079339.a, A018026, A018026.P9406872516472099550.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018024

/-! ## A018024.P1367536936555769846

`A018026(n)-abs(A102283(n))`
-/

namespace A018024.P1367536936555769846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018026 n - |A102283 n|

end

end A018024.P1367536936555769846

namespace A018024

/-- `A018026(n)-abs(A102283(n))` -/
def P1367536936555769846.Spec : Prop :=
  ∀ n, P1367536936555769846.a n = A018024 n

end A018024

/-! ## A018024.P7447337968060777484

`A018026(n)-abs(A128834(n))`
-/

namespace A018024.P7447337968060777484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018026 n - |A128834 n|

end

end A018024.P7447337968060777484

namespace A018024

/-- `A018026(n)-abs(A128834(n))` -/
def P7447337968060777484.Spec : Prop :=
  ∀ n, P7447337968060777484.a n = A018024 n

end A018024

/-! ## A018024.P16022597504540198843

`A018026(n)-A092220(n)²`
-/

namespace A018024.P16022597504540198843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018026 n - A092220 n ^ 2

end

end A018024.P16022597504540198843

namespace A018024

/-- `A018026(n)-A092220(n)²` -/
def P16022597504540198843.Spec : Prop :=
  ∀ n, P16022597504540198843.a n = A018024 n

end A018024

/-! ## A018024.P3152513953557069234

`A092220(2*n)+A018026(n)`
-/

namespace A018024.P3152513953557069234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092220 (2 * n) + A018026 n

end

end A018024.P3152513953557069234

namespace A018024

/-- `A092220(2*n)+A018026(n)` -/
def P3152513953557069234.Spec : Prop :=
  ∀ n, P3152513953557069234.a n = A018024 n

end A018024

/-! ## A018024.P353334304101600669

`A018026(n)-and(1, A000211(n))`
-/

namespace A018024.P353334304101600669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018026 n - Int.land 1 (A000211 n)

end

end A018024.P353334304101600669

namespace A018024

/-- `A018026(n)-and(1, A000211(n))` -/
def P353334304101600669.Spec : Prop :=
  ∀ n, P353334304101600669.a n = A018024 n

end A018024

/-! ## A018024.P6907675121900877329

`A018026(n)-and(1, A092942(n))`
-/

namespace A018024.P6907675121900877329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018026 n - Int.land 1 (A092942 n)

end

end A018024.P6907675121900877329

namespace A018024

/-- `A018026(n)-and(1, A092942(n))` -/
def P6907675121900877329.Spec : Prop :=
  ∀ n, P6907675121900877329.a n = A018024 n

end A018024

/-! ## A018024.P11768533874931224621

`A018026(n)-A000035(A004396(n))`
-/

namespace A018024.P11768533874931224621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018026 n - A000035 (A004396 n).toNat

end

end A018024.P11768533874931224621

namespace A018024

/-- `A018026(n)-A000035(A004396(n))` -/
def P11768533874931224621.Spec : Prop :=
  ∀ n, P11768533874931224621.a n = A018024 n

end A018024

/-! ## A018024.P11136368610233036389

`A018021(n)+A018026(n)-A018023(n)`
-/

namespace A018024.P11136368610233036389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018021 n + (A018026 n - A018023 n)

end

end A018024.P11136368610233036389

namespace A018024

/-- `A018021(n)+A018026(n)-A018023(n)` -/
def P11136368610233036389.Spec : Prop :=
  ∀ n, P11136368610233036389.a n = A018024 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11136368610233036389.correct : P11136368610233036389.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018024] [A018024.P11136368610233036389.a, A018024.P14954635159169993979.a] [A018021, A018021.P7508653445478068740.a, A018023, A018023.P2764851076062228804.a, A018026, A018026.P9406872516472099550.a, A011655, A011655.P15232422005463079339.a, A017985, A017985.P1637897509349652819.a, A017987, A017987.P11170690977755083932.a, A017981, A017981.P5662669907479920218.a]

end A018024

/-! ## A018024.P7482608767259312423

`A018026(n)-A102283(n²)`
-/

namespace A018024.P7482608767259312423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018026 n - A102283 (n ^ 2)

end

end A018024.P7482608767259312423

namespace A018024

/-- `A018026(n)-A102283(n²)` -/
def P7482608767259312423.Spec : Prop :=
  ∀ n, P7482608767259312423.a n = A018024 n

end A018024

/-!
# A018025: Powers of cube root of 17 rounded to nearest integer.

The programs for A018025, the canonical program `A018025.P7099176975664744632` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018025 has offset 0).

The definition of A018025 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 244 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018025.P7099176975664744632

`round(17^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018025

/-- `round(17^(n/3))` -/
def P7099176975664744632.Spec : Prop :=
  ∀ n, P7099176975664744632.a n = A018025 n

theorem P7099176975664744632.correct : P7099176975664744632.Spec := by
  intro n
  simp only [A018025]

end A018025

/-! ## A018025.P4776905976933013895

`floor(A018026(2*n)/floor(17^(n/3)))`
-/

namespace A018025.P4776905976933013895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018026 (2 * n) : ℚ) / (⌊(17 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ : ℚ)⌋

end

end A018025.P4776905976933013895

namespace A018025

/-- `floor(A018026(2*n)/floor(17^(n/3)))` -/
def P4776905976933013895.Spec : Prop :=
  ∀ n, P4776905976933013895.a n = A018025 n

end A018025

/-! ## A018025.P9578885696906571413

`floor(A018024(2*n)/A018024(n))`
-/

namespace A018025.P9578885696906571413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018024 (2 * n) : ℚ) / (A018024 n : ℚ)⌋

end

end A018025.P9578885696906571413

namespace A018025

/-- `floor(A018024(2*n)/A018024(n))` -/
def P9578885696906571413.Spec : Prop :=
  ∀ n, P9578885696906571413.a n = A018025 n

end A018025

/-! ## A018025.P18167216054795087914

`ceil(A018026(2*n)/A018026(n))`
-/

namespace A018025.P18167216054795087914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018026 (2 * n) : ℚ) / (A018026 n : ℚ)⌉

end

end A018025.P18167216054795087914

namespace A018025

/-- `ceil(A018026(2*n)/A018026(n))` -/
def P18167216054795087914.Spec : Prop :=
  ∀ n, P18167216054795087914.a n = A018025 n

end A018025

/-! ## A018025.P16058834314012918786

`A018026(n)-A064911(A018009(n))`
-/

namespace A018025.P16058834314012918786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018026 n - A064911 (A018009 n).toNat

end

end A018025.P16058834314012918786

namespace A018025

/-- `A018026(n)-A064911(A018009(n))` -/
def P16058834314012918786.Spec : Prop :=
  ∀ n, P16058834314012918786.a n = A018025 n

end A018025

/-!
# A018026: Powers of cube root of 17 rounded up.

The programs for A018026, the canonical program `A018026.P9406872516472099550` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018026 has offset 0).

The definition of A018026 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 244 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018026.P16358435921794061590

`ceil(17^(n/3))`
-/

namespace A018026.P16358435921794061590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(17 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉

end

end A018026.P16358435921794061590

namespace A018026

/-- `ceil(17^(n/3))` -/
def P16358435921794061590.Spec : Prop :=
  ∀ n, P16358435921794061590.a n = A018026 n

end A018026

/-! ## A018026.P7803266057432605312

`A018024(n)+n²%3`
-/

namespace A018026.P7803266057432605312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018024 n + ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018026.P7803266057432605312

namespace A018026

/-- `A018024(n)+n²%3` -/
def P7803266057432605312.Spec : Prop :=
  ∀ n, P7803266057432605312.a n = A018026 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P7803266057432605312.correct : P7803266057432605312.Spec := by
  sequence_tactic Tactics.offset_window_closers [A018026] [A018026.P7803266057432605312.a, A018026.P9406872516472099550.a] []

end A018026

/-! ## A018026.P17675766970904139698

`A011655(n)+floor(17^(n/3))`
-/

namespace A018026.P17675766970904139698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 n + ⌊(17 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋

end

end A018026.P17675766970904139698

namespace A018026

/-- `A011655(n)+floor(17^(n/3))` -/
def P17675766970904139698.Spec : Prop :=
  ∀ n, P17675766970904139698.a n = A018026 n

/-- Found by the tactic `unfold_references`. -/
theorem P17675766970904139698.correct : P17675766970904139698.Spec := by
  intro n
  simp only [A018026, Nat.add_sub_cancel, A018026.P17675766970904139698.a, A018026.P9406872516472099550.a, A011655, A011655.P15232422005463079339.a, A018024, A018024.P14954635159169993979.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018026

/-! ## A018026.P8414504954055506464

`floor(17^(n/3))+abs(A102283(n))`
-/

namespace A018026.P8414504954055506464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(17 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + |A102283 n|

end

end A018026.P8414504954055506464

namespace A018026

/-- `floor(17^(n/3))+abs(A102283(n))` -/
def P8414504954055506464.Spec : Prop :=
  ∀ n, P8414504954055506464.a n = A018026 n

end A018026

/-! ## A018026.P9419167261493647561

`floor(17^(n/3))+abs(A128834(n))`
-/

namespace A018026.P9419167261493647561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(17 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + |A128834 n|

end

end A018026.P9419167261493647561

namespace A018026

/-- `floor(17^(n/3))+abs(A128834(n))` -/
def P9419167261493647561.Spec : Prop :=
  ∀ n, P9419167261493647561.a n = A018026 n

end A018026

/-! ## A018026.P9406872516472099550

`A018024(n)+A011655(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018026

/-- `A018024(n)+A011655(n)` -/
def P9406872516472099550.Spec : Prop :=
  ∀ n, P9406872516472099550.a n = A018026 n

theorem P9406872516472099550.correct : P9406872516472099550.Spec := by
  intro n
  simp only [A018026]

end A018026

/-! ## A018026.P4616501448499682137

`A018024(n)+Δ[A004523(n)]`
-/

namespace A018026.P4616501448499682137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018024 n + (f1 (n + 1) - f1 n)

end

end A018026.P4616501448499682137

namespace A018026

/-- `A018024(n)+Δ[A004523(n)]` -/
def P4616501448499682137.Spec : Prop :=
  ∀ n, P4616501448499682137.a n = A018026 n

end A018026

/-! ## A018026.P15789026955480963399

`A018024(n)+char[A166517(n)]`
-/

namespace A018026.P15789026955480963399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018024 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018026.P15789026955480963399

namespace A018026

/-- `A018024(n)+char[A166517(n)]` -/
def P15789026955480963399.Spec : Prop :=
  ∀ n, P15789026955480963399.a n = A018026 n

end A018026

/-! ## A018026.P12093983406354818677

`A097325(2*n)+A018024(n)`
-/

namespace A018026.P12093983406354818677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 (2 * n) + A018024 n

end

end A018026.P12093983406354818677

namespace A018026

/-- `A097325(2*n)+A018024(n)` -/
def P12093983406354818677.Spec : Prop :=
  ∀ n, P12093983406354818677.a n = A018026 n

end A018026

/-! ## A018026.P12487436567769608617

`A018024(n)+and(1, A018910(n))`
-/

namespace A018026.P12487436567769608617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018024 n + Int.land 1 (A018910 n)

end

end A018026.P12487436567769608617

namespace A018026

/-- `A018024(n)+and(1, A018910(n))` -/
def P12487436567769608617.Spec : Prop :=
  ∀ n, P12487436567769608617.a n = A018026 n

end A018026

/-! ## A018026.P10845413641842636188

`A018024(n)+char[A001651(n+1)]`
-/

namespace A018026.P10845413641842636188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018024 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018026.P10845413641842636188

namespace A018026

/-- `A018024(n)+char[A001651(n+1)]` -/
def P10845413641842636188.Spec : Prop :=
  ∀ n, P10845413641842636188.a n = A018026 n

end A018026

/-! ## A018026.P254896323535204015

`A018024(n)+A000035(A002487(n))`
-/

namespace A018026.P254896323535204015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018024 n + A000035 (A002487 n).toNat

end

end A018026.P254896323535204015

namespace A018026

/-- `A018024(n)+A000035(A002487(n))` -/
def P254896323535204015.Spec : Prop :=
  ∀ n, P254896323535204015.a n = A018026 n

end A018026

/-! ## A018026.P3939666374318496143

`A018024(n)+A000035(A004396(n))`
-/

namespace A018026.P3939666374318496143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018024 n + A000035 (A004396 n).toNat

end

end A018026.P3939666374318496143

namespace A018026

/-- `A018024(n)+A000035(A004396(n))` -/
def P3939666374318496143.Spec : Prop :=
  ∀ n, P3939666374318496143.a n = A018026 n

end A018026

/-! ## A018026.P10883352857780546618

`A018024(n)+A000035(A092942(n))`
-/

namespace A018026.P10883352857780546618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018024 n + A000035 (A092942 n).toNat

end

end A018026.P10883352857780546618

namespace A018026

/-- `A018024(n)+A000035(A092942(n))` -/
def P10883352857780546618.Spec : Prop :=
  ∀ n, P10883352857780546618.a n = A018026 n

end A018026

/-!
# A018027: Powers of cube root of 18 rounded down.

The programs for A018027, the canonical program `A018027.P3102652915185541206` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018027 has offset 0).

The definition of A018027 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 239 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018027.P3102652915185541206

`floor(18^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018027

/-- `floor(18^(n/3))` -/
def P3102652915185541206.Spec : Prop :=
  ∀ n, P3102652915185541206.a n = A018027 n

theorem P3102652915185541206.correct : P3102652915185541206.Spec := by
  intro n
  simp only [A018027]

end A018027

/-! ## A018027.P11185266659536489998

`A018029(n)-n²%3`
-/

namespace A018027.P11185266659536489998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018029 n - ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018027.P11185266659536489998

namespace A018027

/-- `A018029(n)-n²%3` -/
def P11185266659536489998.Spec : Prop :=
  ∀ n, P11185266659536489998.a n = A018027 n

/-- Found by the tactic `unfold_references`. -/
theorem P11185266659536489998.correct : P11185266659536489998.Spec := by
  intro n
  simp only [A018027, Nat.add_sub_cancel, A018027.P11185266659536489998.a, A018027.P3102652915185541206.a, A018029, A018029.P1393310261986526519.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018027

/-! ## A018027.P17691319078106654210

`A018029(n)-A011655(n)`
-/

namespace A018027.P17691319078106654210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018029 n - A011655 n

end

end A018027.P17691319078106654210

namespace A018027

/-- `A018029(n)-A011655(n)` -/
def P17691319078106654210.Spec : Prop :=
  ∀ n, P17691319078106654210.a n = A018027 n

/-- Found by the tactic `unfold_references`. -/
theorem P17691319078106654210.correct : P17691319078106654210.Spec := by
  intro n
  simp only [A018027, Nat.add_sub_cancel, A018027.P17691319078106654210.a, A018027.P3102652915185541206.a, A011655, A011655.P15232422005463079339.a, A018029, A018029.P1393310261986526519.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018027

/-! ## A018027.P2247750020036789368

`A018029(n)-abs(A102283(n))`
-/

namespace A018027.P2247750020036789368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018029 n - |A102283 n|

end

end A018027.P2247750020036789368

namespace A018027

/-- `A018029(n)-abs(A102283(n))` -/
def P2247750020036789368.Spec : Prop :=
  ∀ n, P2247750020036789368.a n = A018027 n

end A018027

/-! ## A018027.P6647180787568101578

`A018029(n)-abs(A128834(n))`
-/

namespace A018027.P6647180787568101578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018029 n - |A128834 n|

end

end A018027.P6647180787568101578

namespace A018027

/-- `A018029(n)-abs(A128834(n))` -/
def P6647180787568101578.Spec : Prop :=
  ∀ n, P6647180787568101578.a n = A018027 n

end A018027

/-! ## A018027.P9862438896339875255

`A018029(n)-Δ[A004523(n)]`
-/

namespace A018027.P9862438896339875255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018029 n - (f1 (n + 1) - f1 n)

end

end A018027.P9862438896339875255

namespace A018027

/-- `A018029(n)-Δ[A004523(n)]` -/
def P9862438896339875255.Spec : Prop :=
  ∀ n, P9862438896339875255.a n = A018027 n

end A018027

/-! ## A018027.P15018959048233754794

`A018029(n)-char[A166517(n)]`
-/

namespace A018027.P15018959048233754794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018029 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018027.P15018959048233754794

namespace A018027

/-- `A018029(n)-char[A166517(n)]` -/
def P15018959048233754794.Spec : Prop :=
  ∀ n, P15018959048233754794.a n = A018027 n

end A018027

/-! ## A018027.P9231336204509214834

`A018029(n)-A097325(2*n)`
-/

namespace A018027.P9231336204509214834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018029 n - A097325 (2 * n)

end

end A018027.P9231336204509214834

namespace A018027

/-- `A018029(n)-A097325(2*n)` -/
def P9231336204509214834.Spec : Prop :=
  ∀ n, P9231336204509214834.a n = A018027 n

end A018027

/-! ## A018027.P1088846846100758438

`A018029(n)-Δ[A004396(n+1)]`
-/

namespace A018027.P1088846846100758438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018029 n - (f1 (n + 1) - f1 n)

end

end A018027.P1088846846100758438

namespace A018027

/-- `A018029(n)-Δ[A004396(n+1)]` -/
def P1088846846100758438.Spec : Prop :=
  ∀ n, P1088846846100758438.a n = A018027 n

end A018027

/-! ## A018027.P15062756967020318004

`A018029(n)-A000035(A002487(n))`
-/

namespace A018027.P15062756967020318004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018029 n - A000035 (A002487 n).toNat

end

end A018027.P15062756967020318004

namespace A018027

/-- `A018029(n)-A000035(A002487(n))` -/
def P15062756967020318004.Spec : Prop :=
  ∀ n, P15062756967020318004.a n = A018027 n

end A018027

/-! ## A018027.P6294904609561549308

`A018029(n)-A000035(A004396(n))`
-/

namespace A018027.P6294904609561549308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018029 n - A000035 (A004396 n).toNat

end

end A018027.P6294904609561549308

namespace A018027

/-- `A018029(n)-A000035(A004396(n))` -/
def P6294904609561549308.Spec : Prop :=
  ∀ n, P6294904609561549308.a n = A018027 n

end A018027

/-! ## A018027.P9492634579440847484

`A018029(n)-A000035(A092942(n))`
-/

namespace A018027.P9492634579440847484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018029 n - A000035 (A092942 n).toNat

end

end A018027.P9492634579440847484

namespace A018027

/-- `A018029(n)-A000035(A092942(n))` -/
def P9492634579440847484.Spec : Prop :=
  ∀ n, P9492634579440847484.a n = A018027 n

end A018027

/-! ## A018027.P12635650148778126373

`A018029(n)-A102283(n²)`
-/

namespace A018027.P12635650148778126373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018029 n - A102283 (n ^ 2)

end

end A018027.P12635650148778126373

namespace A018027

/-- `A018029(n)-A102283(n²)` -/
def P12635650148778126373.Spec : Prop :=
  ∀ n, P12635650148778126373.a n = A018027 n

end A018027

/-!
# A018028: Powers of cube root of 18 rounded to nearest integer.

The programs for A018028, the canonical program `A018028.P5830603224487268178` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018028 has offset 0).

The definition of A018028 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 239 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018028.P5830603224487268178

`round(18^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018028

/-- `round(18^(n/3))` -/
def P5830603224487268178.Spec : Prop :=
  ∀ n, P5830603224487268178.a n = A018028 n

theorem P5830603224487268178.correct : P5830603224487268178.Spec := by
  intro n
  simp only [A018028]

end A018028

/-! ## A018028.P967563288080872061

`floor(A018027(2*n)/A018027(n))`
-/

namespace A018028.P967563288080872061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018027 (2 * n) : ℚ) / (A018027 n : ℚ)⌋

end

end A018028.P967563288080872061

namespace A018028

/-- `floor(A018027(2*n)/A018027(n))` -/
def P967563288080872061.Spec : Prop :=
  ∀ n, P967563288080872061.a n = A018028 n

end A018028

/-! ## A018028.P4755856139235374632

`ceil(A018029(2*n)/A018029(n))`
-/

namespace A018028.P4755856139235374632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018029 (2 * n) : ℚ) / (A018029 n : ℚ)⌉

end

end A018028.P4755856139235374632

namespace A018028

/-- `ceil(A018029(2*n)/A018029(n))` -/
def P4755856139235374632.Spec : Prop :=
  ∀ n, P4755856139235374632.a n = A018028 n

end A018028

/-! ## A018028.P10350725188520269782

`A030308(A160119(n))+A018027(n)`
-/

namespace A018028.P10350725188520269782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030308 (A160119 n).toNat + A018027 n

end

end A018028.P10350725188520269782

namespace A018028

/-- `A030308(A160119(n))+A018027(n)` -/
def P10350725188520269782.Spec : Prop :=
  ∀ n, P10350725188520269782.a n = A018028 n

end A018028

/-! ## A018028.P612199804917301913

`A226464(A227679(2*n+1)+n)+A018027(n)`
-/

namespace A018028.P612199804917301913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226464 (A227679 (2 * n + 1) + (n : ℤ)).toNat + A018027 n

end

end A018028.P612199804917301913

namespace A018028

/-- `A226464(A227679(2*n+1)+n)+A018027(n)` -/
def P612199804917301913.Spec : Prop :=
  ∀ n, P612199804917301913.a n = A018028 n

end A018028

/-!
# A018029: Powers of cube root of 18 rounded up.

The programs for A018029, the canonical program `A018029.P1393310261986526519` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018029 has offset 0).

The definition of A018029 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 239 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018029.P13900156324138288166

`ceil(18^(n/3))`
-/

namespace A018029.P13900156324138288166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(18 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉

end

end A018029.P13900156324138288166

namespace A018029

/-- `ceil(18^(n/3))` -/
def P13900156324138288166.Spec : Prop :=
  ∀ n, P13900156324138288166.a n = A018029 n

end A018029

/-! ## A018029.P1393310261986526519

`A018027(n)+n²%3`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018029

/-- `A018027(n)+n²%3` -/
def P1393310261986526519.Spec : Prop :=
  ∀ n, P1393310261986526519.a n = A018029 n

theorem P1393310261986526519.correct : P1393310261986526519.Spec := by
  intro n
  simp only [A018029]

end A018029

/-! ## A018029.P11081211904680229377

`A011655(n)+floor(18^(n/3))`
-/

namespace A018029.P11081211904680229377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 n + ⌊(18 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋

end

end A018029.P11081211904680229377

namespace A018029

/-- `A011655(n)+floor(18^(n/3))` -/
def P11081211904680229377.Spec : Prop :=
  ∀ n, P11081211904680229377.a n = A018029 n

/-- Found by the tactic `unfold_references`. -/
theorem P11081211904680229377.correct : P11081211904680229377.Spec := by
  intro n
  simp only [A018029, Nat.add_sub_cancel, A018029.P11081211904680229377.a, A018029.P1393310261986526519.a, A011655, A011655.P15232422005463079339.a, A018027, A018027.P3102652915185541206.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018029

/-! ## A018029.P9663428365718483040

`floor(18^(n/3))+abs(A102283(n))`
-/

namespace A018029.P9663428365718483040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(18 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + |A102283 n|

end

end A018029.P9663428365718483040

namespace A018029

/-- `floor(18^(n/3))+abs(A102283(n))` -/
def P9663428365718483040.Spec : Prop :=
  ∀ n, P9663428365718483040.a n = A018029 n

end A018029

/-! ## A018029.P6613434605729306605

`floor(18^(n/3))+abs(A128834(n))`
-/

namespace A018029.P6613434605729306605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(18 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + |A128834 n|

end

end A018029.P6613434605729306605

namespace A018029

/-- `floor(18^(n/3))+abs(A128834(n))` -/
def P6613434605729306605.Spec : Prop :=
  ∀ n, P6613434605729306605.a n = A018029 n

end A018029

/-! ## A018029.P8608283180002231888

`A018027(n)+A011655(n)`
-/

namespace A018029.P8608283180002231888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018027 n + A011655 n

end

end A018029.P8608283180002231888

namespace A018029

/-- `A018027(n)+A011655(n)` -/
def P8608283180002231888.Spec : Prop :=
  ∀ n, P8608283180002231888.a n = A018029 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P8608283180002231888.correct : P8608283180002231888.Spec := by
  sequence_tactic Tactics.offset_window_closers [A018029] [A018029.P8608283180002231888.a, A018029.P1393310261986526519.a] []

end A018029

/-! ## A018029.P9257371778061392197

`A018027(n)+Δ[A004523(n)]`
-/

namespace A018029.P9257371778061392197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018027 n + (f1 (n + 1) - f1 n)

end

end A018029.P9257371778061392197

namespace A018029

/-- `A018027(n)+Δ[A004523(n)]` -/
def P9257371778061392197.Spec : Prop :=
  ∀ n, P9257371778061392197.a n = A018029 n

end A018029

/-! ## A018029.P17459587111908878245

`A018027(n)+char[A166517(n)]`
-/

namespace A018029.P17459587111908878245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018027 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018029.P17459587111908878245

namespace A018029

/-- `A018027(n)+char[A166517(n)]` -/
def P17459587111908878245.Spec : Prop :=
  ∀ n, P17459587111908878245.a n = A018029 n

end A018029

/-! ## A018029.P12916130952535433403

`A097325(2*n)+A018027(n)`
-/

namespace A018029.P12916130952535433403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 (2 * n) + A018027 n

end

end A018029.P12916130952535433403

namespace A018029

/-- `A097325(2*n)+A018027(n)` -/
def P12916130952535433403.Spec : Prop :=
  ∀ n, P12916130952535433403.a n = A018029 n

end A018029

/-! ## A018029.P7568042871235053241

`A018027(n)+and(1, A000032(n))`
-/

namespace A018029.P7568042871235053241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018027 n + Int.land 1 (A000032 n)

end

end A018029.P7568042871235053241

namespace A018029

/-- `A018027(n)+and(1, A000032(n))` -/
def P7568042871235053241.Spec : Prop :=
  ∀ n, P7568042871235053241.a n = A018029 n

end A018029

/-! ## A018029.P14592923030209809972

`A018027(n)+A000035(A002487(n))`
-/

namespace A018029.P14592923030209809972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018027 n + A000035 (A002487 n).toNat

end

end A018029.P14592923030209809972

namespace A018029

/-- `A018027(n)+A000035(A002487(n))` -/
def P14592923030209809972.Spec : Prop :=
  ∀ n, P14592923030209809972.a n = A018029 n

end A018029

/-! ## A018029.P3757365248755713066

`A018027(n)+A000035(A004396(n))`
-/

namespace A018029.P3757365248755713066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018027 n + A000035 (A004396 n).toNat

end

end A018029.P3757365248755713066

namespace A018029

/-- `A018027(n)+A000035(A004396(n))` -/
def P3757365248755713066.Spec : Prop :=
  ∀ n, P3757365248755713066.a n = A018029 n

end A018029

/-! ## A018029.P6367715146813131932

`A018027(n)+A000035(A092942(n))`
-/

namespace A018029.P6367715146813131932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018027 n + A000035 (A092942 n).toNat

end

end A018029.P6367715146813131932

namespace A018029

/-- `A018027(n)+A000035(A092942(n))` -/
def P6367715146813131932.Spec : Prop :=
  ∀ n, P6367715146813131932.a n = A018029 n

end A018029

/-!
# A018030: Powers of cube root of 19 rounded down.

The programs for A018030, the canonical program `A018030.P4560821027132420570` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018030 has offset 0).

The definition of A018030 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 235 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018030.P4560821027132420570

`floor(19^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018030

/-- `floor(19^(n/3))` -/
def P4560821027132420570.Spec : Prop :=
  ∀ n, P4560821027132420570.a n = A018030 n

theorem P4560821027132420570.correct : P4560821027132420570.Spec := by
  intro n
  simp only [A018030]

end A018030

/-! ## A018030.P9090369495473112129

`A018032(n)-n²%3`
-/

namespace A018030.P9090369495473112129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018032 n - ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018030.P9090369495473112129

namespace A018030

/-- `A018032(n)-n²%3` -/
def P9090369495473112129.Spec : Prop :=
  ∀ n, P9090369495473112129.a n = A018030 n

/-- Found by the tactic `unfold_references`. -/
theorem P9090369495473112129.correct : P9090369495473112129.Spec := by
  intro n
  simp only [A018030, Nat.add_sub_cancel, A018030.P9090369495473112129.a, A018030.P4560821027132420570.a, A018032, A018032.P6828655559062813698.a, A011655, A011655.P15232422005463079339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018030

/-! ## A018030.P1622167605242799327

`A018032(n)-A011655(n)`
-/

namespace A018030.P1622167605242799327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018032 n - A011655 n

end

end A018030.P1622167605242799327

namespace A018030

/-- `A018032(n)-A011655(n)` -/
def P1622167605242799327.Spec : Prop :=
  ∀ n, P1622167605242799327.a n = A018030 n

/-- Found by the tactic `unfold_references`. -/
theorem P1622167605242799327.correct : P1622167605242799327.Spec := by
  intro n
  simp only [A018030, Nat.add_sub_cancel, A018030.P1622167605242799327.a, A018030.P4560821027132420570.a, A011655, A011655.P15232422005463079339.a, A018032, A018032.P6828655559062813698.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018030

/-! ## A018030.P5218133219397113655

`A018032(n)-A128834(n)²`
-/

namespace A018030.P5218133219397113655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018032 n - A128834 n ^ 2

end

end A018030.P5218133219397113655

namespace A018030

/-- `A018032(n)-A128834(n)²` -/
def P5218133219397113655.Spec : Prop :=
  ∀ n, P5218133219397113655.a n = A018030 n

end A018030

/-! ## A018030.P14427360657518532180

`A018032(n)-Δ[A004523(n)]`
-/

namespace A018030.P14427360657518532180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018032 n - (f1 (n + 1) - f1 n)

end

end A018030.P14427360657518532180

namespace A018030

/-- `A018032(n)-Δ[A004523(n)]` -/
def P14427360657518532180.Spec : Prop :=
  ∀ n, P14427360657518532180.a n = A018030 n

end A018030

/-! ## A018030.P8534389064834942598

`A018032(n)-char[A166517(n)]`
-/

namespace A018030.P8534389064834942598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018032 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018030.P8534389064834942598

namespace A018030

/-- `A018032(n)-char[A166517(n)]` -/
def P8534389064834942598.Spec : Prop :=
  ∀ n, P8534389064834942598.a n = A018030 n

end A018030

/-! ## A018030.P10299289987369213578

`A018032(n)-A097325(2*n)`
-/

namespace A018030.P10299289987369213578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018032 n - A097325 (2 * n)

end

end A018030.P10299289987369213578

namespace A018030

/-- `A018032(n)-A097325(2*n)` -/
def P10299289987369213578.Spec : Prop :=
  ∀ n, P10299289987369213578.a n = A018030 n

end A018030

/-! ## A018030.P4245414035343567303

`A018032(n)-A000035(A002487(n))`
-/

namespace A018030.P4245414035343567303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018032 n - A000035 (A002487 n).toNat

end

end A018030.P4245414035343567303

namespace A018030

/-- `A018032(n)-A000035(A002487(n))` -/
def P4245414035343567303.Spec : Prop :=
  ∀ n, P4245414035343567303.a n = A018030 n

end A018030

/-! ## A018030.P15300370706600548889

`A018032(n)-A000035(A004396(n))`
-/

namespace A018030.P15300370706600548889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018032 n - A000035 (A004396 n).toNat

end

end A018030.P15300370706600548889

namespace A018030

/-- `A018032(n)-A000035(A004396(n))` -/
def P15300370706600548889.Spec : Prop :=
  ∀ n, P15300370706600548889.a n = A018030 n

end A018030

/-! ## A018030.P10972604135887384783

`A018032(n)-A000035(A092942(n))`
-/

namespace A018030.P10972604135887384783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018032 n - A000035 (A092942 n).toNat

end

end A018030.P10972604135887384783

namespace A018030

/-- `A018032(n)-A000035(A092942(n))` -/
def P10972604135887384783.Spec : Prop :=
  ∀ n, P10972604135887384783.a n = A018030 n

end A018030

/-!
# A018031: Powers of cube root of 19 rounded to nearest integer.

The programs for A018031, the canonical program `A018031.P16726517439334196273` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018031 has offset 0).

The definition of A018031 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 118 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018031.P5065847697922848629

`round(19^(n/3))%A300765(n+1)`
-/

namespace A018031.P5065847697922848629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((19 : ℝ) ^ ((n : ℚ) / 3 : ℝ))) (A300765 (n + 1))

end

end A018031.P5065847697922848629

namespace A018031

/-- `round(19^(n/3))%A300765(n+1)` -/
def P5065847697922848629.Spec : Prop :=
  ∀ n, P5065847697922848629.a n = A018031 n

end A018031

/-! ## A018031.P9208585519595696270

`round(sqrt(A018030(2*n)))`
-/

namespace A018031.P9208585519595696270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A018030 (2 * n) : ℝ))

end

end A018031.P9208585519595696270

namespace A018031

/-- `round(sqrt(A018030(2*n)))` -/
def P9208585519595696270.Spec : Prop :=
  ∀ n, P9208585519595696270.a n = A018031 n

end A018031

/-! ## A018031.P15634381768817508364

`round(sqrt(A018032(2*n)))`
-/

namespace A018031.P15634381768817508364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A018032 (2 * n) : ℝ))

end

end A018031.P15634381768817508364

namespace A018031

/-- `round(sqrt(A018032(2*n)))` -/
def P15634381768817508364.Spec : Prop :=
  ∀ n, P15634381768817508364.a n = A018031 n

end A018031

/-! ## A018031.P16726517439334196273

`floor(A018030(2*n)/A018030(n))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018031

/-- `floor(A018030(2*n)/A018030(n))` -/
def P16726517439334196273.Spec : Prop :=
  ∀ n, P16726517439334196273.a n = A018031 n

theorem P16726517439334196273.correct : P16726517439334196273.Spec := by
  intro n
  simp only [A018031]

end A018031

/-! ## A018031.P17588301273422073387

`ceil(A018032(2*n)/A018032(n))`
-/

namespace A018031.P17588301273422073387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018032 (2 * n) : ℚ) / (A018032 n : ℚ)⌉

end

end A018031.P17588301273422073387

namespace A018031

/-- `ceil(A018032(2*n)/A018032(n))` -/
def P17588301273422073387.Spec : Prop :=
  ∀ n, P17588301273422073387.a n = A018031 n

end A018031

/-! ## A018031.P659126038492212770

`round(root(A182609(n), 3))`
-/

namespace A018031.P659126038492212770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A182609 n : ℝ) ^ (1 / (3 : ℝ)))

end

end A018031.P659126038492212770

namespace A018031

/-- `round(root(A182609(n), 3))` -/
def P659126038492212770.Spec : Prop :=
  ∀ n, P659126038492212770.a n = A018031 n

end A018031

/-!
# A018032: Powers of cube root of 19 rounded up.

The programs for A018032, the canonical program `A018032.P6828655559062813698` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018032 has offset 0).

The definition of A018032 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 235 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018032.P1102027138409945391

`ceil(19^(n/3))`
-/

namespace A018032.P1102027138409945391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(19 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉

end

end A018032.P1102027138409945391

namespace A018032

/-- `ceil(19^(n/3))` -/
def P1102027138409945391.Spec : Prop :=
  ∀ n, P1102027138409945391.a n = A018032 n

end A018032

/-! ## A018032.P15626397568491508991

`floor(19^(n/3))+n²%3`
-/

namespace A018032.P15626397568491508991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(19 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018032.P15626397568491508991

namespace A018032

/-- `floor(19^(n/3))+n²%3` -/
def P15626397568491508991.Spec : Prop :=
  ∀ n, P15626397568491508991.a n = A018032 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15626397568491508991.correct : P15626397568491508991.Spec := by
  sequence_tactic Tactics.offset_window_closers [A018032] [A018032.P15626397568491508991.a, A018032.P6828655559062813698.a] []

end A018032

/-! ## A018032.P11907785965090321179

`A011655(n)+floor(19^(n/3))`
-/

namespace A018032.P11907785965090321179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 n + ⌊(19 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋

end

end A018032.P11907785965090321179

namespace A018032

/-- `A011655(n)+floor(19^(n/3))` -/
def P11907785965090321179.Spec : Prop :=
  ∀ n, P11907785965090321179.a n = A018032 n

/-- Found by the tactic `unfold_references`. -/
theorem P11907785965090321179.correct : P11907785965090321179.Spec := by
  intro n
  simp only [A018032, Nat.add_sub_cancel, A018032.P11907785965090321179.a, A018032.P6828655559062813698.a, A011655, A011655.P15232422005463079339.a, A018030, A018030.P4560821027132420570.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018032

/-! ## A018032.P595104852570767284

`floor(19^(n/3))+abs(A102283(n))`
-/

namespace A018032.P595104852570767284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(19 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + |A102283 n|

end

end A018032.P595104852570767284

namespace A018032

/-- `floor(19^(n/3))+abs(A102283(n))` -/
def P595104852570767284.Spec : Prop :=
  ∀ n, P595104852570767284.a n = A018032 n

end A018032

/-! ## A018032.P15927473852536566086

`floor(19^(n/3))+abs(A128834(n))`
-/

namespace A018032.P15927473852536566086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(19 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + |A128834 n|

end

end A018032.P15927473852536566086

namespace A018032

/-- `floor(19^(n/3))+abs(A128834(n))` -/
def P15927473852536566086.Spec : Prop :=
  ∀ n, P15927473852536566086.a n = A018032 n

end A018032

/-! ## A018032.P6828655559062813698

`A018030(n)+A011655(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018032

/-- `A018030(n)+A011655(n)` -/
def P6828655559062813698.Spec : Prop :=
  ∀ n, P6828655559062813698.a n = A018032 n

theorem P6828655559062813698.correct : P6828655559062813698.Spec := by
  intro n
  simp only [A018032]

end A018032

/-! ## A018032.P5841626168080028477

`A018030(n)+Δ[A004523(n)]`
-/

namespace A018032.P5841626168080028477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018030 n + (f1 (n + 1) - f1 n)

end

end A018032.P5841626168080028477

namespace A018032

/-- `A018030(n)+Δ[A004523(n)]` -/
def P5841626168080028477.Spec : Prop :=
  ∀ n, P5841626168080028477.a n = A018032 n

end A018032

/-! ## A018032.P6186611876005597584

`A018030(n)+char[A166517(n)]`
-/

namespace A018032.P6186611876005597584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018030 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018032.P6186611876005597584

namespace A018032

/-- `A018030(n)+char[A166517(n)]` -/
def P6186611876005597584.Spec : Prop :=
  ∀ n, P6186611876005597584.a n = A018032 n

end A018032

/-! ## A018032.P13587383066147831652

`A097325(2*n)+A018030(n)`
-/

namespace A018032.P13587383066147831652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 (2 * n) + A018030 n

end

end A018032.P13587383066147831652

namespace A018032

/-- `A097325(2*n)+A018030(n)` -/
def P13587383066147831652.Spec : Prop :=
  ∀ n, P13587383066147831652.a n = A018032 n

end A018032

/-! ## A018032.P14278639342200174978

`A018030(n)+Δ[A002264(2*n)]`
-/

namespace A018032.P14278639342200174978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018030 n + (f1 (n + 1) - f1 n)

end

end A018032.P14278639342200174978

namespace A018032

/-- `A018030(n)+Δ[A002264(2*n)]` -/
def P14278639342200174978.Spec : Prop :=
  ∀ n, P14278639342200174978.a n = A018032 n

end A018032

/-! ## A018032.P14124132804552519418

`A018030(n)+char[A001651(n+1)]`
-/

namespace A018032.P14124132804552519418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018030 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018032.P14124132804552519418

namespace A018032

/-- `A018030(n)+char[A001651(n+1)]` -/
def P14124132804552519418.Spec : Prop :=
  ∀ n, P14124132804552519418.a n = A018032 n

end A018032

/-! ## A018032.P15504475475284245496

`A018030(n)+A000035(A002487(n))`
-/

namespace A018032.P15504475475284245496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018030 n + A000035 (A002487 n).toNat

end

end A018032.P15504475475284245496

namespace A018032

/-- `A018030(n)+A000035(A002487(n))` -/
def P15504475475284245496.Spec : Prop :=
  ∀ n, P15504475475284245496.a n = A018032 n

end A018032

/-! ## A018032.P6727840188976791184

`A018030(n)+A000035(A004396(n))`
-/

namespace A018032.P6727840188976791184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018030 n + A000035 (A004396 n).toNat

end

end A018032.P6727840188976791184

namespace A018032

/-- `A018030(n)+A000035(A004396(n))` -/
def P6727840188976791184.Spec : Prop :=
  ∀ n, P6727840188976791184.a n = A018032 n

end A018032

/-! ## A018032.P8487930090132260725

`A018030(n)+A000035(A092942(n))`
-/

namespace A018032.P8487930090132260725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018030 n + A000035 (A092942 n).toNat

end

end A018032.P8487930090132260725

namespace A018032

/-- `A018030(n)+A000035(A092942(n))` -/
def P8487930090132260725.Spec : Prop :=
  ∀ n, P8487930090132260725.a n = A018032 n

end A018032

/-!
# A018033: Powers of cube root of 20 rounded down.

The programs for A018033, the canonical program `A018033.P15720440222189732780` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018033 has offset 0).

The definition of A018033 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 231 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018033.P15720440222189732780

`floor(20^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018033

/-- `floor(20^(n/3))` -/
def P15720440222189732780.Spec : Prop :=
  ∀ n, P15720440222189732780.a n = A018033 n

theorem P15720440222189732780.correct : P15720440222189732780.Spec := by
  intro n
  simp only [A018033]

end A018033

/-! ## A018033.P11320186024947982273

`ceil(20^(n/3))-n²%3`
-/

namespace A018033.P11320186024947982273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(20 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉ - ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018033.P11320186024947982273

namespace A018033

/-- `ceil(20^(n/3))-n²%3` -/
def P11320186024947982273.Spec : Prop :=
  ∀ n, P11320186024947982273.a n = A018033 n

end A018033

/-! ## A018033.P3398096758923093755

`A018035(n)-col(2^(n%3))`
-/

namespace A018033.P3398096758923093755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018035 n - (SequenceMachineLib.triCol (2 ^ (n % 3)) : ℤ)

end

end A018033.P3398096758923093755

namespace A018033

/-- `A018035(n)-col(2^(n%3))` -/
def P3398096758923093755.Spec : Prop :=
  ∀ n, P3398096758923093755.a n = A018033 n

end A018033

/-! ## A018033.P11632024893254183210

`A018035(n)-A011655(n)`
-/

namespace A018033.P11632024893254183210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018035 n - A011655 n

end

end A018033.P11632024893254183210

namespace A018033

/-- `A018035(n)-A011655(n)` -/
def P11632024893254183210.Spec : Prop :=
  ∀ n, P11632024893254183210.a n = A018033 n

/-- Found by the tactic `unfold_references`. -/
theorem P11632024893254183210.correct : P11632024893254183210.Spec := by
  intro n
  simp only [A018033, Nat.add_sub_cancel, A018033.P11632024893254183210.a, A018033.P15720440222189732780.a, A011655, A011655.P15232422005463079339.a, A018035, A018035.P9055610647671047137.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018033

/-! ## A018033.P13101831916151645808

`A018035(n)-Δ[A004523(n)]`
-/

namespace A018033.P13101831916151645808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018035 n - (f1 (n + 1) - f1 n)

end

end A018033.P13101831916151645808

namespace A018033

/-- `A018035(n)-Δ[A004523(n)]` -/
def P13101831916151645808.Spec : Prop :=
  ∀ n, P13101831916151645808.a n = A018033 n

end A018033

/-! ## A018033.P9109465825878551836

`A018035(n)-char[A166517(n)]`
-/

namespace A018033.P9109465825878551836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018035 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018033.P9109465825878551836

namespace A018033

/-- `A018035(n)-char[A166517(n)]` -/
def P9109465825878551836.Spec : Prop :=
  ∀ n, P9109465825878551836.a n = A018033 n

end A018033

/-! ## A018033.P460493694892516624

`A018035(n)-A097325(2*n)`
-/

namespace A018033.P460493694892516624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018035 n - A097325 (2 * n)

end

end A018033.P460493694892516624

namespace A018033

/-- `A018035(n)-A097325(2*n)` -/
def P460493694892516624.Spec : Prop :=
  ∀ n, P460493694892516624.a n = A018033 n

end A018033

/-! ## A018033.P6247892456598692285

`A018035(n)-A000035(A002487(n))`
-/

namespace A018033.P6247892456598692285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018035 n - A000035 (A002487 n).toNat

end

end A018033.P6247892456598692285

namespace A018033

/-- `A018035(n)-A000035(A002487(n))` -/
def P6247892456598692285.Spec : Prop :=
  ∀ n, P6247892456598692285.a n = A018033 n

end A018033

/-! ## A018033.P12000583105290402359

`A018035(n)-A000035(A004396(n))`
-/

namespace A018033.P12000583105290402359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018035 n - A000035 (A004396 n).toNat

end

end A018033.P12000583105290402359

namespace A018033

/-- `A018035(n)-A000035(A004396(n))` -/
def P12000583105290402359.Spec : Prop :=
  ∀ n, P12000583105290402359.a n = A018033 n

end A018033

/-! ## A018033.P1958100536113195171

`A018035(n)-A000035(A092942(n))`
-/

namespace A018033.P1958100536113195171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018035 n - A000035 (A092942 n).toNat

end

end A018033.P1958100536113195171

namespace A018033

/-- `A018035(n)-A000035(A092942(n))` -/
def P1958100536113195171.Spec : Prop :=
  ∀ n, P1958100536113195171.a n = A018033 n

end A018033

/-!
# A018034: Powers of cube root of 20 rounded to nearest integer.

The programs for A018034, the canonical program `A018034.P5652497311994361569` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018034 has offset 0).

The definition of A018034 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 116 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018034.P351934015245521545

`round(20^(n/3))%A137713(3*(n+1))`
-/

namespace A018034.P351934015245521545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((20 : ℝ) ^ ((n : ℚ) / 3 : ℝ))) (A137713 (3 * (n + 1)))

end

end A018034.P351934015245521545

namespace A018034

/-- `round(20^(n/3))%A137713(3*(n+1))` -/
def P351934015245521545.Spec : Prop :=
  ∀ n, P351934015245521545.a n = A018034 n

end A018034

/-! ## A018034.P13950188727328271421

`round(round(20^(n/2))^(2/3))`
-/

namespace A018034.P13950188727328271421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.roundAway ((20 : ℝ) ^ ((n : ℚ) / 2 : ℝ)) : ℝ) ^ ((2 : ℚ) / 3 : ℝ))

end

end A018034.P13950188727328271421

namespace A018034

/-- `round(round(20^(n/2))^(2/3))` -/
def P13950188727328271421.Spec : Prop :=
  ∀ n, P13950188727328271421.a n = A018034 n

end A018034

/-! ## A018034.P5652497311994361569

`floor(A018033(2*n)/A018033(n))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018034

/-- `floor(A018033(2*n)/A018033(n))` -/
def P5652497311994361569.Spec : Prop :=
  ∀ n, P5652497311994361569.a n = A018034 n

theorem P5652497311994361569.correct : P5652497311994361569.Spec := by
  intro n
  simp only [A018034]

end A018034

/-! ## A018034.P17079249861075978584

`ceil(A018035(2*n)/A018035(n))`
-/

namespace A018034.P17079249861075978584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018035 (2 * n) : ℚ) / (A018035 n : ℚ)⌉

end

end A018034.P17079249861075978584

namespace A018034

/-- `ceil(A018035(2*n)/A018035(n))` -/
def P17079249861075978584.Spec : Prop :=
  ∀ n, P17079249861075978584.a n = A018034 n

end A018034

/-! ## A018034.P6851636849120879010

`round(20^(n/3))%A278346(A008706(n))`
-/

namespace A018034.P6851636849120879010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((20 : ℝ) ^ ((n : ℚ) / 3 : ℝ))) (A278346 (A008706 n).toNat)

end

end A018034.P6851636849120879010

namespace A018034

/-- `round(20^(n/3))%A278346(A008706(n))` -/
def P6851636849120879010.Spec : Prop :=
  ∀ n, P6851636849120879010.a n = A018034 n

end A018034

/-!
# A018035: Powers of cube root of 20 rounded up.

The programs for A018035, the canonical program `A018035.P9055610647671047137` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018035 has offset 0).

The definition of A018035 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 231 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018035.P795665808551884664

`ceil(20^(n/3))`
-/

namespace A018035.P795665808551884664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(20 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉

end

end A018035.P795665808551884664

namespace A018035

/-- `ceil(20^(n/3))` -/
def P795665808551884664.Spec : Prop :=
  ∀ n, P795665808551884664.a n = A018035 n

end A018035

/-! ## A018035.P203771551195493474

`floor(20^(n/3))+n²%3`
-/

namespace A018035.P203771551195493474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(20 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018035.P203771551195493474

namespace A018035

/-- `floor(20^(n/3))+n²%3` -/
def P203771551195493474.Spec : Prop :=
  ∀ n, P203771551195493474.a n = A018035 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P203771551195493474.correct : P203771551195493474.Spec := by
  sequence_tactic Tactics.offset_window_closers [A018035] [A018035.P203771551195493474.a, A018035.P9055610647671047137.a] []

end A018035

/-! ## A018035.P9055610647671047137

`A018033(n)+A011655(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018035

/-- `A018033(n)+A011655(n)` -/
def P9055610647671047137.Spec : Prop :=
  ∀ n, P9055610647671047137.a n = A018035 n

theorem P9055610647671047137.correct : P9055610647671047137.Spec := by
  intro n
  simp only [A018035]

end A018035

/-! ## A018035.P8488876928104061038

`A018033(n)+A092220(n)²`
-/

namespace A018035.P8488876928104061038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018033 n + A092220 n ^ 2

end

end A018035.P8488876928104061038

namespace A018035

/-- `A018033(n)+A092220(n)²` -/
def P8488876928104061038.Spec : Prop :=
  ∀ n, P8488876928104061038.a n = A018035 n

end A018035

/-! ## A018035.P634859258923317617

`A018033(n)+A102283(n)²`
-/

namespace A018035.P634859258923317617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018033 n + A102283 n ^ 2

end

end A018035.P634859258923317617

namespace A018035

/-- `A018033(n)+A102283(n)²` -/
def P634859258923317617.Spec : Prop :=
  ∀ n, P634859258923317617.a n = A018035 n

end A018035

/-! ## A018035.P13504205798968936415

`A018033(n)+A128834(n)²`
-/

namespace A018035.P13504205798968936415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018033 n + A128834 n ^ 2

end

end A018035.P13504205798968936415

namespace A018035

/-- `A018033(n)+A128834(n)²` -/
def P13504205798968936415.Spec : Prop :=
  ∀ n, P13504205798968936415.a n = A018035 n

end A018035

/-! ## A018035.P8852424364921513209

`A018033(n)+Δ[A004523(n)]`
-/

namespace A018035.P8852424364921513209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018033 n + (f1 (n + 1) - f1 n)

end

end A018035.P8852424364921513209

namespace A018035

/-- `A018033(n)+Δ[A004523(n)]` -/
def P8852424364921513209.Spec : Prop :=
  ∀ n, P8852424364921513209.a n = A018035 n

end A018035

/-! ## A018035.P575089650121668534

`A018033(n)+char[A166517(n)]`
-/

namespace A018035.P575089650121668534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018033 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018035.P575089650121668534

namespace A018035

/-- `A018033(n)+char[A166517(n)]` -/
def P575089650121668534.Spec : Prop :=
  ∀ n, P575089650121668534.a n = A018035 n

end A018035

/-! ## A018035.P11566420599872491276

`A097325(2*n)+A018033(n)`
-/

namespace A018035.P11566420599872491276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 (2 * n) + A018033 n

end

end A018035.P11566420599872491276

namespace A018035

/-- `A097325(2*n)+A018033(n)` -/
def P11566420599872491276.Spec : Prop :=
  ∀ n, P11566420599872491276.a n = A018035 n

end A018035

/-! ## A018035.P16970432096408279627

`A018033(n)+A000035(A002487(n))`
-/

namespace A018035.P16970432096408279627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018033 n + A000035 (A002487 n).toNat

end

end A018035.P16970432096408279627

namespace A018035

/-- `A018033(n)+A000035(A002487(n))` -/
def P16970432096408279627.Spec : Prop :=
  ∀ n, P16970432096408279627.a n = A018035 n

end A018035

/-! ## A018035.P8152337939485051337

`A018033(n)+A000035(A004396(n))`
-/

namespace A018035.P8152337939485051337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018033 n + A000035 (A004396 n).toNat

end

end A018035.P8152337939485051337

namespace A018035

/-- `A018033(n)+A000035(A004396(n))` -/
def P8152337939485051337.Spec : Prop :=
  ∀ n, P8152337939485051337.a n = A018035 n

end A018035

/-! ## A018035.P3167658132358463045

`A018033(n)+A000035(A092942(n))`
-/

namespace A018035.P3167658132358463045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018033 n + A000035 (A092942 n).toNat

end

end A018035.P3167658132358463045

namespace A018035

/-- `A018033(n)+A000035(A092942(n))` -/
def P3167658132358463045.Spec : Prop :=
  ∀ n, P3167658132358463045.a n = A018035 n

end A018035

/-! ## A018035.P9660041080361368079

`A018033(n)+A102283(n²)`
-/

namespace A018035.P9660041080361368079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018033 n + A102283 (n ^ 2)

end

end A018035.P9660041080361368079

namespace A018035

/-- `A018033(n)+A102283(n²)` -/
def P9660041080361368079.Spec : Prop :=
  ∀ n, P9660041080361368079.a n = A018035 n

end A018035

/-!
# A018036: Powers of cube root of 21 rounded down.

The programs for A018036, the canonical program `A018036.P15418198874529348123` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018036 has offset 0).

The definition of A018036 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 227 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018036.P15418198874529348123

`floor(21^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018036

/-- `floor(21^(n/3))` -/
def P15418198874529348123.Spec : Prop :=
  ∀ n, P15418198874529348123.a n = A018036 n

theorem P15418198874529348123.correct : P15418198874529348123.Spec := by
  intro n
  simp only [A018036]

end A018036

/-! ## A018036.P8661529446213314608

`A018038(n)-n²%3`
-/

namespace A018036.P8661529446213314608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018038 n - ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018036.P8661529446213314608

namespace A018036

/-- `A018038(n)-n²%3` -/
def P8661529446213314608.Spec : Prop :=
  ∀ n, P8661529446213314608.a n = A018036 n

/-- Found by the tactic `unfold_references`. -/
theorem P8661529446213314608.correct : P8661529446213314608.Spec := by
  intro n
  simp only [A018036, Nat.add_sub_cancel, A018036.P8661529446213314608.a, A018036.P15418198874529348123.a, A018038, A018038.P14270364732823888752.a, A011655, A011655.P15232422005463079339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018036

/-! ## A018036.P3370956695854038799

`A018038(n)-A011655(n)`
-/

namespace A018036.P3370956695854038799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018038 n - A011655 n

end

end A018036.P3370956695854038799

namespace A018036

/-- `A018038(n)-A011655(n)` -/
def P3370956695854038799.Spec : Prop :=
  ∀ n, P3370956695854038799.a n = A018036 n

/-- Found by the tactic `unfold_references`. -/
theorem P3370956695854038799.correct : P3370956695854038799.Spec := by
  intro n
  simp only [A018036, Nat.add_sub_cancel, A018036.P3370956695854038799.a, A018036.P15418198874529348123.a, A011655, A011655.P15232422005463079339.a, A018038, A018038.P14270364732823888752.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018036

/-! ## A018036.P3669880248846027070

`A018038(n)-A092220(n)²`
-/

namespace A018036.P3669880248846027070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018038 n - A092220 n ^ 2

end

end A018036.P3669880248846027070

namespace A018036

/-- `A018038(n)-A092220(n)²` -/
def P3669880248846027070.Spec : Prop :=
  ∀ n, P3669880248846027070.a n = A018036 n

end A018036

/-! ## A018036.P18254360999732797068

`A018038(n)-A102283(n)²`
-/

namespace A018036.P18254360999732797068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018038 n - A102283 n ^ 2

end

end A018036.P18254360999732797068

namespace A018036

/-- `A018038(n)-A102283(n)²` -/
def P18254360999732797068.Spec : Prop :=
  ∀ n, P18254360999732797068.a n = A018036 n

end A018036

/-! ## A018036.P884835819903889303

`A018038(n)-Δ[A004523(n)]`
-/

namespace A018036.P884835819903889303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018038 n - (f1 (n + 1) - f1 n)

end

end A018036.P884835819903889303

namespace A018036

/-- `A018038(n)-Δ[A004523(n)]` -/
def P884835819903889303.Spec : Prop :=
  ∀ n, P884835819903889303.a n = A018036 n

end A018036

/-! ## A018036.P5813251759004337283

`A018038(n)-char[A166517(n)]`
-/

namespace A018036.P5813251759004337283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018038 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018036.P5813251759004337283

namespace A018036

/-- `A018038(n)-char[A166517(n)]` -/
def P5813251759004337283.Spec : Prop :=
  ∀ n, P5813251759004337283.a n = A018036 n

end A018036

/-! ## A018036.P2811437983904895429

`A018038(n)-A097325(2*n)`
-/

namespace A018036.P2811437983904895429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018038 n - A097325 (2 * n)

end

end A018036.P2811437983904895429

namespace A018036

/-- `A018038(n)-A097325(2*n)` -/
def P2811437983904895429.Spec : Prop :=
  ∀ n, P2811437983904895429.a n = A018036 n

end A018036

/-! ## A018036.P890228514472075464

`A018038(n)-A000035(A002487(n))`
-/

namespace A018036.P890228514472075464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018038 n - A000035 (A002487 n).toNat

end

end A018036.P890228514472075464

namespace A018036

/-- `A018038(n)-A000035(A002487(n))` -/
def P890228514472075464.Spec : Prop :=
  ∀ n, P890228514472075464.a n = A018036 n

end A018036

/-! ## A018036.P7358976252745383788

`A018038(n)-A000035(A004396(n))`
-/

namespace A018036.P7358976252745383788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018038 n - A000035 (A004396 n).toNat

end

end A018036.P7358976252745383788

namespace A018036

/-- `A018038(n)-A000035(A004396(n))` -/
def P7358976252745383788.Spec : Prop :=
  ∀ n, P7358976252745383788.a n = A018036 n

end A018036

/-! ## A018036.P14460119720316010217

`A018038(n)-A000035(A092942(n))`
-/

namespace A018036.P14460119720316010217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018038 n - A000035 (A092942 n).toNat

end

end A018036.P14460119720316010217

namespace A018036

/-- `A018038(n)-A000035(A092942(n))` -/
def P14460119720316010217.Spec : Prop :=
  ∀ n, P14460119720316010217.a n = A018036 n

end A018036

/-! ## A018036.P6300633340148434142

`A018030(n)+A018038(n)-A018032(n)`
-/

namespace A018036.P6300633340148434142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018030 n + (A018038 n - A018032 n)

end

end A018036.P6300633340148434142

namespace A018036

/-- `A018030(n)+A018038(n)-A018032(n)` -/
def P6300633340148434142.Spec : Prop :=
  ∀ n, P6300633340148434142.a n = A018036 n

/-- Found by the tactic `unfold_references`. -/
theorem P6300633340148434142.correct : P6300633340148434142.Spec := by
  intro n
  simp only [A018036, Nat.add_sub_cancel, A018036.P6300633340148434142.a, A018036.P15418198874529348123.a, A018030, A018030.P4560821027132420570.a, A018032, A018032.P6828655559062813698.a, A018038, A018038.P14270364732823888752.a, A011655, A011655.P15232422005463079339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018036

/-! ## A018036.P2184198145137493094

`A018038(n)-A102283(n²)`
-/

namespace A018036.P2184198145137493094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018038 n - A102283 (n ^ 2)

end

end A018036.P2184198145137493094

namespace A018036

/-- `A018038(n)-A102283(n²)` -/
def P2184198145137493094.Spec : Prop :=
  ∀ n, P2184198145137493094.a n = A018036 n

end A018036

/-!
# A018037: Powers of cube root of 21 rounded to nearest integer.

The programs for A018037, the canonical program `A018037.P11225067572236605742` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018037 has offset 0).

The definition of A018037 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 196 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018037.P11225067572236605742

`round(21^(n/3))%A183712(n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018037

/-- `round(21^(n/3))%A183712(n+1)` -/
def P11225067572236605742.Spec : Prop :=
  ∀ n, P11225067572236605742.a n = A018037 n

theorem P11225067572236605742.correct : P11225067572236605742.Spec := by
  intro n
  simp only [A018037]

end A018037

/-! ## A018037.P6848881976056521151

`round(sqrt(A018036(2*n)))`
-/

namespace A018037.P6848881976056521151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A018036 (2 * n) : ℝ))

end

end A018037.P6848881976056521151

namespace A018037

/-- `round(sqrt(A018036(2*n)))` -/
def P6848881976056521151.Spec : Prop :=
  ∀ n, P6848881976056521151.a n = A018037 n

end A018037

/-! ## A018037.P5436540798607646608

`round(sqrt(A018038(2*n)))`
-/

namespace A018037.P5436540798607646608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A018038 (2 * n) : ℝ))

end

end A018037.P5436540798607646608

namespace A018037

/-- `round(sqrt(A018038(2*n)))` -/
def P5436540798607646608.Spec : Prop :=
  ∀ n, P5436540798607646608.a n = A018037 n

end A018037

/-! ## A018037.P13640782452945944227

`floor(A018036(2*n)/A018036(n))`
-/

namespace A018037.P13640782452945944227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018036 (2 * n) : ℚ) / (A018036 n : ℚ)⌋

end

end A018037.P13640782452945944227

namespace A018037

/-- `floor(A018036(2*n)/A018036(n))` -/
def P13640782452945944227.Spec : Prop :=
  ∀ n, P13640782452945944227.a n = A018037 n

end A018037

/-! ## A018037.P13411667911353377943

`round(21^(n/3))%A001555(n)`
-/

namespace A018037.P13411667911353377943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((21 : ℝ) ^ ((n : ℚ) / 3 : ℝ))) (A001555 n)

end

end A018037.P13411667911353377943

namespace A018037

/-- `round(21^(n/3))%A001555(n)` -/
def P13411667911353377943.Spec : Prop :=
  ∀ n, P13411667911353377943.a n = A018037 n

end A018037

/-! ## A018037.P3016889684892835831

`round(root(A009965(n), 3))`
-/

namespace A018037.P3016889684892835831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A009965 n : ℝ) ^ (1 / (3 : ℝ)))

end

end A018037.P3016889684892835831

namespace A018037

/-- `round(root(A009965(n), 3))` -/
def P3016889684892835831.Spec : Prop :=
  ∀ n, P3016889684892835831.a n = A018037 n

end A018037

/-!
# A018038: Powers of cube root of 21 rounded up.

The programs for A018038, the canonical program `A018038.P14270364732823888752` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018038 has offset 0).

The definition of A018038 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 227 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018038.P2368312947822398184

`ceil(21^(n/3))`
-/

namespace A018038.P2368312947822398184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(21 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉

end

end A018038.P2368312947822398184

namespace A018038

/-- `ceil(21^(n/3))` -/
def P2368312947822398184.Spec : Prop :=
  ∀ n, P2368312947822398184.a n = A018038 n

end A018038

/-! ## A018038.P17073482555473812459

`A018036(n)+n²%3`
-/

namespace A018038.P17073482555473812459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018036 n + ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018038.P17073482555473812459

namespace A018038

/-- `A018036(n)+n²%3` -/
def P17073482555473812459.Spec : Prop :=
  ∀ n, P17073482555473812459.a n = A018038 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17073482555473812459.correct : P17073482555473812459.Spec := by
  sequence_tactic Tactics.offset_window_closers [A018038] [A018038.P17073482555473812459.a, A018038.P14270364732823888752.a] []

end A018038

/-! ## A018038.P14270364732823888752

`A018036(n)+A011655(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018038

/-- `A018036(n)+A011655(n)` -/
def P14270364732823888752.Spec : Prop :=
  ∀ n, P14270364732823888752.a n = A018038 n

theorem P14270364732823888752.correct : P14270364732823888752.Spec := by
  intro n
  simp only [A018038]

end A018038

/-! ## A018038.P1363360798181637113

`A018036(n)+abs(A128834(n))`
-/

namespace A018038.P1363360798181637113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018036 n + |A128834 n|

end

end A018038.P1363360798181637113

namespace A018038

/-- `A018036(n)+abs(A128834(n))` -/
def P1363360798181637113.Spec : Prop :=
  ∀ n, P1363360798181637113.a n = A018038 n

end A018038

/-! ## A018038.P7680165780783974070

`A204418(n+1)+A018036(n)`
-/

namespace A018038.P7680165780783974070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204418 (n + 1) + A018036 n

end

end A018038.P7680165780783974070

namespace A018038

/-- `A204418(n+1)+A018036(n)` -/
def P7680165780783974070.Spec : Prop :=
  ∀ n, P7680165780783974070.a n = A018038 n

end A018038

/-! ## A018038.P1625653779737527245

`A018036(n)+and(1, A000211(n))`
-/

namespace A018038.P1625653779737527245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018036 n + Int.land 1 (A000211 n)

end

end A018038.P1625653779737527245

namespace A018038

/-- `A018036(n)+and(1, A000211(n))` -/
def P1625653779737527245.Spec : Prop :=
  ∀ n, P1625653779737527245.a n = A018038 n

end A018038

/-! ## A018038.P2442533308836726819

`A018036(n)+and(1, A004396(n))`
-/

namespace A018038.P2442533308836726819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018036 n + Int.land 1 (A004396 n)

end

end A018038.P2442533308836726819

namespace A018038

/-- `A018036(n)+and(1, A004396(n))` -/
def P2442533308836726819.Spec : Prop :=
  ∀ n, P2442533308836726819.a n = A018038 n

end A018038

/-! ## A018038.P16112899641730168488

`A018036(n)+and(1, A092942(n))`
-/

namespace A018038.P16112899641730168488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018036 n + Int.land 1 (A092942 n)

end

end A018038.P16112899641730168488

namespace A018038

/-- `A018036(n)+and(1, A092942(n))` -/
def P16112899641730168488.Spec : Prop :=
  ∀ n, P16112899641730168488.a n = A018038 n

end A018038

/-! ## A018038.P16990154279967238477

`A018036(n)+char[A038502(n+1)]`
-/

namespace A018038.P16990154279967238477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038502 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018036 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018038.P16990154279967238477

namespace A018038

/-- `A018036(n)+char[A038502(n+1)]` -/
def P16990154279967238477.Spec : Prop :=
  ∀ n, P16990154279967238477.a n = A018038 n

end A018038

/-!
# A018039: Powers of cube root of 22 rounded down.

The programs for A018039, the canonical program `A018039.P10423894034091347797` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018039 has offset 0).

The definition of A018039 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 224 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018039.P10423894034091347797

`floor(22^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018039

/-- `floor(22^(n/3))` -/
def P10423894034091347797.Spec : Prop :=
  ∀ n, P10423894034091347797.a n = A018039 n

theorem P10423894034091347797.correct : P10423894034091347797.Spec := by
  intro n
  simp only [A018039]

end A018039

/-! ## A018039.P11416781449968461449

`A018041(n)-A011655(n)`
-/

namespace A018039.P11416781449968461449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018041 n - A011655 n

end

end A018039.P11416781449968461449

namespace A018039

/-- `A018041(n)-A011655(n)` -/
def P11416781449968461449.Spec : Prop :=
  ∀ n, P11416781449968461449.a n = A018039 n

/-- Found by the tactic `unfold_references`. -/
theorem P11416781449968461449.correct : P11416781449968461449.Spec := by
  intro n
  simp only [A018039, Nat.add_sub_cancel, A018039.P11416781449968461449.a, A018039.P10423894034091347797.a, A011655, A011655.P15232422005463079339.a, A018041, A018041.P12813239236874280382.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018039

/-! ## A018039.P8803740852208336289

`A018041(n)-abs(A092220(n))`
-/

namespace A018039.P8803740852208336289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018041 n - |A092220 n|

end

end A018039.P8803740852208336289

namespace A018039

/-- `A018041(n)-abs(A092220(n))` -/
def P8803740852208336289.Spec : Prop :=
  ∀ n, P8803740852208336289.a n = A018039 n

end A018039

/-! ## A018039.P1366311005793219773

`A018041(n)-abs(A102283(n))`
-/

namespace A018039.P1366311005793219773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018041 n - |A102283 n|

end

end A018039.P1366311005793219773

namespace A018039

/-- `A018041(n)-abs(A102283(n))` -/
def P1366311005793219773.Spec : Prop :=
  ∀ n, P1366311005793219773.a n = A018039 n

end A018039

/-! ## A018039.P3940720889677477973

`A018041(n)-A128834(n)²`
-/

namespace A018039.P3940720889677477973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018041 n - A128834 n ^ 2

end

end A018039.P3940720889677477973

namespace A018039

/-- `A018041(n)-A128834(n)²` -/
def P3940720889677477973.Spec : Prop :=
  ∀ n, P3940720889677477973.a n = A018039 n

end A018039

/-! ## A018039.P14491304033977762973

`A018041(n)-Δ[A004523(n)]`
-/

namespace A018039.P14491304033977762973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018041 n - (f1 (n + 1) - f1 n)

end

end A018039.P14491304033977762973

namespace A018039

/-- `A018041(n)-Δ[A004523(n)]` -/
def P14491304033977762973.Spec : Prop :=
  ∀ n, P14491304033977762973.a n = A018039 n

end A018039

/-! ## A018039.P63321913848649553

`A092220(2*n)+A018041(n)`
-/

namespace A018039.P63321913848649553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092220 (2 * n) + A018041 n

end

end A018039.P63321913848649553

namespace A018039

/-- `A092220(2*n)+A018041(n)` -/
def P63321913848649553.Spec : Prop :=
  ∀ n, P63321913848649553.a n = A018039 n

end A018039

/-! ## A018039.P8543535688541584733

`A018041(n)-char[A001651(n+1)]`
-/

namespace A018039.P8543535688541584733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018041 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018039.P8543535688541584733

namespace A018039

/-- `A018041(n)-char[A001651(n+1)]` -/
def P8543535688541584733.Spec : Prop :=
  ∀ n, P8543535688541584733.a n = A018039 n

end A018039

/-! ## A018039.P11011337086597654329

`A018041(n)-A102283(n²)`
-/

namespace A018039.P11011337086597654329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018041 n - A102283 (n ^ 2)

end

end A018039.P11011337086597654329

namespace A018039

/-- `A018041(n)-A102283(n²)` -/
def P11011337086597654329.Spec : Prop :=
  ∀ n, P11011337086597654329.a n = A018039 n

end A018039

/-!
# A018040: Powers of cube root of 22 rounded to nearest integer.

The programs for A018040, the canonical program `A018040.P12584903542677254656` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018040 has offset 0).

The definition of A018040 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 174 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018040.P12584903542677254656

`round(22^(n/3))%A106257(n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018040

/-- `round(22^(n/3))%A106257(n+1)` -/
def P12584903542677254656.Spec : Prop :=
  ∀ n, P12584903542677254656.a n = A018040 n

theorem P12584903542677254656.correct : P12584903542677254656.Spec := by
  intro n
  simp only [A018040]

end A018040

/-! ## A018040.P14911402512243892213

`round(sqrt(A018039(2*n)))`
-/

namespace A018040.P14911402512243892213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A018039 (2 * n) : ℝ))

end

end A018040.P14911402512243892213

namespace A018040

/-- `round(sqrt(A018039(2*n)))` -/
def P14911402512243892213.Spec : Prop :=
  ∀ n, P14911402512243892213.a n = A018040 n

end A018040

/-! ## A018040.P18024714029048160013

`round(sqrt(A018041(2*n)))`
-/

namespace A018040.P18024714029048160013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A018041 (2 * n) : ℝ))

end

end A018040.P18024714029048160013

namespace A018040

/-- `round(sqrt(A018041(2*n)))` -/
def P18024714029048160013.Spec : Prop :=
  ∀ n, P18024714029048160013.a n = A018040 n

end A018040

/-! ## A018040.P11571122695325609512

`round(sqrt(22^(A005843(n)/3)))`
-/

namespace A018040.P11571122695325609512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((22 : ℝ) ^ ((A005843 n : ℚ) / 3 : ℝ)))

end

end A018040.P11571122695325609512

namespace A018040

/-- `round(sqrt(22^(A005843(n)/3)))` -/
def P11571122695325609512.Spec : Prop :=
  ∀ n, P11571122695325609512.a n = A018040 n

end A018040

/-! ## A018040.P7530210667363858858

`floor(A018039(2*n)/A018039(n))`
-/

namespace A018040.P7530210667363858858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018039 (2 * n) : ℚ) / (A018039 n : ℚ)⌋

end

end A018040.P7530210667363858858

namespace A018040

/-- `floor(A018039(2*n)/A018039(n))` -/
def P7530210667363858858.Spec : Prop :=
  ∀ n, P7530210667363858858.a n = A018040 n

end A018040

/-! ## A018040.P14476671301776093830

`ceil(A018041(2*n)/A018041(n))`
-/

namespace A018040.P14476671301776093830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018041 (2 * n) : ℚ) / (A018041 n : ℚ)⌉

end

end A018040.P14476671301776093830

namespace A018040

/-- `ceil(A018041(2*n)/A018041(n))` -/
def P14476671301776093830.Spec : Prop :=
  ∀ n, P14476671301776093830.a n = A018040 n

end A018040

/-!
# A018041: Powers of cube root of 22 rounded up.

The programs for A018041, the canonical program `A018041.P12813239236874280382` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018041 has offset 0).

The definition of A018041 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 224 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018041.P14046142077598700433

`ceil(22^(n/3))`
-/

namespace A018041.P14046142077598700433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(22 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉

end

end A018041.P14046142077598700433

namespace A018041

/-- `ceil(22^(n/3))` -/
def P14046142077598700433.Spec : Prop :=
  ∀ n, P14046142077598700433.a n = A018041 n

end A018041

/-! ## A018041.P12813239236874280382

`A018039(n)+n²%3`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018041

/-- `A018039(n)+n²%3` -/
def P12813239236874280382.Spec : Prop :=
  ∀ n, P12813239236874280382.a n = A018041 n

theorem P12813239236874280382.correct : P12813239236874280382.Spec := by
  intro n
  simp only [A018041]

end A018041

/-! ## A018041.P6947224609300562228

`A011655(n)+floor(22^(n/3))`
-/

namespace A018041.P6947224609300562228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 n + ⌊(22 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋

end

end A018041.P6947224609300562228

namespace A018041

/-- `A011655(n)+floor(22^(n/3))` -/
def P6947224609300562228.Spec : Prop :=
  ∀ n, P6947224609300562228.a n = A018041 n

/-- Found by the tactic `unfold_references`. -/
theorem P6947224609300562228.correct : P6947224609300562228.Spec := by
  intro n
  simp only [A018041, Nat.add_sub_cancel, A018041.P6947224609300562228.a, A018041.P12813239236874280382.a, A011655, A011655.P15232422005463079339.a, A018039, A018039.P10423894034091347797.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018041

/-! ## A018041.P362089196823323180

`floor(22^(n/3))+abs(A102283(n))`
-/

namespace A018041.P362089196823323180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(22 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + |A102283 n|

end

end A018041.P362089196823323180

namespace A018041

/-- `floor(22^(n/3))+abs(A102283(n))` -/
def P362089196823323180.Spec : Prop :=
  ∀ n, P362089196823323180.a n = A018041 n

end A018041

/-! ## A018041.P548605128032929678

`floor(22^(n/3))+abs(A128834(n))`
-/

namespace A018041.P548605128032929678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(22 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + |A128834 n|

end

end A018041.P548605128032929678

namespace A018041

/-- `floor(22^(n/3))+abs(A128834(n))` -/
def P548605128032929678.Spec : Prop :=
  ∀ n, P548605128032929678.a n = A018041 n

end A018041

/-! ## A018041.P10988733472512097348

`A018039(n)+A011655(n)`
-/

namespace A018041.P10988733472512097348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018039 n + A011655 n

end

end A018041.P10988733472512097348

namespace A018041

/-- `A018039(n)+A011655(n)` -/
def P10988733472512097348.Spec : Prop :=
  ∀ n, P10988733472512097348.a n = A018041 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P10988733472512097348.correct : P10988733472512097348.Spec := by
  sequence_tactic Tactics.offset_window_closers [A018041] [A018041.P10988733472512097348.a, A018041.P12813239236874280382.a] []

end A018041

/-! ## A018041.P17844523187133139647

`A018039(n)+Δ[A004523(n)]`
-/

namespace A018041.P17844523187133139647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018039 n + (f1 (n + 1) - f1 n)

end

end A018041.P17844523187133139647

namespace A018041

/-- `A018039(n)+Δ[A004523(n)]` -/
def P17844523187133139647.Spec : Prop :=
  ∀ n, P17844523187133139647.a n = A018041 n

end A018041

/-! ## A018041.P6760631553328565625

`A018039(n)+char[A166517(n)]`
-/

namespace A018041.P6760631553328565625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018039 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018041.P6760631553328565625

namespace A018041

/-- `A018039(n)+char[A166517(n)]` -/
def P6760631553328565625.Spec : Prop :=
  ∀ n, P6760631553328565625.a n = A018041 n

end A018041

/-! ## A018041.P9359447342391549859

`A097325(2*n)+A018039(n)`
-/

namespace A018041.P9359447342391549859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 (2 * n) + A018039 n

end

end A018041.P9359447342391549859

namespace A018041

/-- `A097325(2*n)+A018039(n)` -/
def P9359447342391549859.Spec : Prop :=
  ∀ n, P9359447342391549859.a n = A018041 n

end A018041

/-! ## A018041.P3260973049536618671

`A018039(n)+A000035(A002487(n))`
-/

namespace A018041.P3260973049536618671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018039 n + A000035 (A002487 n).toNat

end

end A018041.P3260973049536618671

namespace A018041

/-- `A018039(n)+A000035(A002487(n))` -/
def P3260973049536618671.Spec : Prop :=
  ∀ n, P3260973049536618671.a n = A018041 n

end A018041

/-! ## A018041.P16291404293348900752

`A018039(n)+A000035(A004396(n))`
-/

namespace A018041.P16291404293348900752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018039 n + A000035 (A004396 n).toNat

end

end A018041.P16291404293348900752

namespace A018041

/-- `A018039(n)+A000035(A004396(n))` -/
def P16291404293348900752.Spec : Prop :=
  ∀ n, P16291404293348900752.a n = A018041 n

end A018041

/-! ## A018041.P7981862261124818272

`A018039(n)+A000035(A092942(n))`
-/

namespace A018041.P7981862261124818272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018039 n + A000035 (A092942 n).toNat

end

end A018041.P7981862261124818272

namespace A018041

/-- `A018039(n)+A000035(A092942(n))` -/
def P7981862261124818272.Spec : Prop :=
  ∀ n, P7981862261124818272.a n = A018041 n

end A018041

/-!
# A018042: Powers of cube root of 23 rounded down.

The programs for A018042, the canonical program `A018042.P3459466618623817975` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018042 has offset 0).

The definition of A018042 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 221 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018042.P3459466618623817975

`floor(23^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018042

/-- `floor(23^(n/3))` -/
def P3459466618623817975.Spec : Prop :=
  ∀ n, P3459466618623817975.a n = A018042 n

theorem P3459466618623817975.correct : P3459466618623817975.Spec := by
  intro n
  simp only [A018042]

end A018042

/-! ## A018042.P8542488583113209137

`A018044(n)-n²%3`
-/

namespace A018042.P8542488583113209137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018044 n - ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018042.P8542488583113209137

namespace A018042

/-- `A018044(n)-n²%3` -/
def P8542488583113209137.Spec : Prop :=
  ∀ n, P8542488583113209137.a n = A018042 n

/-- Found by the tactic `unfold_references`. -/
theorem P8542488583113209137.correct : P8542488583113209137.Spec := by
  intro n
  simp only [A018042, Nat.add_sub_cancel, A018042.P8542488583113209137.a, A018042.P3459466618623817975.a, A018044, A018044.P17736943157866595348.a, A011655, A011655.P15232422005463079339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018042

/-! ## A018042.P13803882497677246360

`A018044(n)-A011655(n)`
-/

namespace A018042.P13803882497677246360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018044 n - A011655 n

end

end A018042.P13803882497677246360

namespace A018042

/-- `A018044(n)-A011655(n)` -/
def P13803882497677246360.Spec : Prop :=
  ∀ n, P13803882497677246360.a n = A018042 n

/-- Found by the tactic `unfold_references`. -/
theorem P13803882497677246360.correct : P13803882497677246360.Spec := by
  intro n
  simp only [A018042, Nat.add_sub_cancel, A018042.P13803882497677246360.a, A018042.P3459466618623817975.a, A011655, A011655.P15232422005463079339.a, A018044, A018044.P17736943157866595348.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018042

/-! ## A018042.P10365810529757188082

`A018044(n)-abs(A102283(n))`
-/

namespace A018042.P10365810529757188082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018044 n - |A102283 n|

end

end A018042.P10365810529757188082

namespace A018042

/-- `A018044(n)-abs(A102283(n))` -/
def P10365810529757188082.Spec : Prop :=
  ∀ n, P10365810529757188082.a n = A018042 n

end A018042

/-! ## A018042.P11346578479374075106

`A018044(n)-Δ[A004523(n)]`
-/

namespace A018042.P11346578479374075106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018044 n - (f1 (n + 1) - f1 n)

end

end A018042.P11346578479374075106

namespace A018042

/-- `A018044(n)-Δ[A004523(n)]` -/
def P11346578479374075106.Spec : Prop :=
  ∀ n, P11346578479374075106.a n = A018042 n

end A018042

/-! ## A018042.P8795170927487172413

`A018044(n)-char[A166517(n)]`
-/

namespace A018042.P8795170927487172413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018044 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018042.P8795170927487172413

namespace A018042

/-- `A018044(n)-char[A166517(n)]` -/
def P8795170927487172413.Spec : Prop :=
  ∀ n, P8795170927487172413.a n = A018042 n

end A018042

/-! ## A018042.P16070771884816777048

`A018044(n)-A097325(2*n)`
-/

namespace A018042.P16070771884816777048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018044 n - A097325 (2 * n)

end

end A018042.P16070771884816777048

namespace A018042

/-- `A018044(n)-A097325(2*n)` -/
def P16070771884816777048.Spec : Prop :=
  ∀ n, P16070771884816777048.a n = A018042 n

end A018042

/-! ## A018042.P5440137516006496590

`A018044(n)-char[A001651(n+1)]`
-/

namespace A018042.P5440137516006496590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018044 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018042.P5440137516006496590

namespace A018042

/-- `A018044(n)-char[A001651(n+1)]` -/
def P5440137516006496590.Spec : Prop :=
  ∀ n, P5440137516006496590.a n = A018042 n

end A018042

/-! ## A018042.P8960747248562758599

`A018044(n)-A000035(A002487(n))`
-/

namespace A018042.P8960747248562758599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018044 n - A000035 (A002487 n).toNat

end

end A018042.P8960747248562758599

namespace A018042

/-- `A018044(n)-A000035(A002487(n))` -/
def P8960747248562758599.Spec : Prop :=
  ∀ n, P8960747248562758599.a n = A018042 n

end A018042

/-! ## A018042.P6022194974708889161

`A018044(n)-A000035(A004396(n))`
-/

namespace A018042.P6022194974708889161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018044 n - A000035 (A004396 n).toNat

end

end A018042.P6022194974708889161

namespace A018042

/-- `A018044(n)-A000035(A004396(n))` -/
def P6022194974708889161.Spec : Prop :=
  ∀ n, P6022194974708889161.a n = A018042 n

end A018042

/-! ## A018042.P3568695586229495018

`A018044(n)-A000035(A092942(n))`
-/

namespace A018042.P3568695586229495018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018044 n - A000035 (A092942 n).toNat

end

end A018042.P3568695586229495018

namespace A018042

/-- `A018044(n)-A000035(A092942(n))` -/
def P3568695586229495018.Spec : Prop :=
  ∀ n, P3568695586229495018.a n = A018042 n

end A018042

/-! ## A018042.P18365073279416312069

`A018044(n)-A000035(A066481(n+3))`
-/

namespace A018042.P18365073279416312069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018044 n - A000035 (A066481 (n + 3)).toNat

end

end A018042.P18365073279416312069

namespace A018042

/-- `A018044(n)-A000035(A066481(n+3))` -/
def P18365073279416312069.Spec : Prop :=
  ∀ n, P18365073279416312069.a n = A018042 n

end A018042

/-! ## A018042.P1497453984636699556

`A018044(n)-A102283(n²)`
-/

namespace A018042.P1497453984636699556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018044 n - A102283 (n ^ 2)

end

end A018042.P1497453984636699556

namespace A018042

/-- `A018044(n)-A102283(n²)` -/
def P1497453984636699556.Spec : Prop :=
  ∀ n, P1497453984636699556.a n = A018042 n

end A018042

/-!
# A018043: Powers of cube root of 23 rounded to nearest integer.

The programs for A018043, the canonical program `A018043.P7123361039262672170` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018043 has offset 0).

The definition of A018043 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 221 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018043.P7123361039262672170

`round(23^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018043

/-- `round(23^(n/3))` -/
def P7123361039262672170.Spec : Prop :=
  ∀ n, P7123361039262672170.a n = A018043 n

theorem P7123361039262672170.correct : P7123361039262672170.Spec := by
  intro n
  simp only [A018043]

end A018043

/-! ## A018043.P5252021437489342011

`A247357(A085281(n))`
-/

namespace A018043.P5252021437489342011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247357 (A085281 n).toNat

end

end A018043.P5252021437489342011

namespace A018043

/-- `A247357(A085281(n))` -/
def P5252021437489342011.Spec : Prop :=
  ∀ n, P5252021437489342011.a n = A018043 n

end A018043

/-!
# A018044: Powers of cube root of 23 rounded up.

The programs for A018044, the canonical program `A018044.P17736943157866595348` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018044 has offset 0).

The definition of A018044 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 221 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018044.P8664565526155373546

`floor(23^(n/3))+n²%3`
-/

namespace A018044.P8664565526155373546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(23 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018044.P8664565526155373546

namespace A018044

/-- `floor(23^(n/3))+n²%3` -/
def P8664565526155373546.Spec : Prop :=
  ∀ n, P8664565526155373546.a n = A018044 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P8664565526155373546.correct : P8664565526155373546.Spec := by
  sequence_tactic Tactics.offset_window_closers [A018044] [A018044.P8664565526155373546.a, A018044.P17736943157866595348.a] []

end A018044

/-! ## A018044.P17736943157866595348

`A018042(n)+A011655(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018044

/-- `A018042(n)+A011655(n)` -/
def P17736943157866595348.Spec : Prop :=
  ∀ n, P17736943157866595348.a n = A018044 n

theorem P17736943157866595348.correct : P17736943157866595348.Spec := by
  intro n
  simp only [A018044]

end A018044

/-! ## A018044.P18424592066830534184

`A018042(n)+abs(A102283(n))`
-/

namespace A018044.P18424592066830534184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018042 n + |A102283 n|

end

end A018044.P18424592066830534184

namespace A018044

/-- `A018042(n)+abs(A102283(n))` -/
def P18424592066830534184.Spec : Prop :=
  ∀ n, P18424592066830534184.a n = A018044 n

end A018044

/-! ## A018044.P15507089037825482203

`A018042(n)+Δ[A004523(n)]`
-/

namespace A018044.P15507089037825482203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018042 n + (f1 (n + 1) - f1 n)

end

end A018044.P15507089037825482203

namespace A018044

/-- `A018042(n)+Δ[A004523(n)]` -/
def P15507089037825482203.Spec : Prop :=
  ∀ n, P15507089037825482203.a n = A018044 n

end A018044

/-! ## A018044.P3822422033520645304

`A018042(n)+char[A166517(n)]`
-/

namespace A018044.P3822422033520645304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018042 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018044.P3822422033520645304

namespace A018044

/-- `A018042(n)+char[A166517(n)]` -/
def P3822422033520645304.Spec : Prop :=
  ∀ n, P3822422033520645304.a n = A018044 n

end A018044

/-! ## A018044.P8517061857263828751

`A097325(2*n)+A018042(n)`
-/

namespace A018044.P8517061857263828751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 (2 * n) + A018042 n

end

end A018044.P8517061857263828751

namespace A018044

/-- `A097325(2*n)+A018042(n)` -/
def P8517061857263828751.Spec : Prop :=
  ∀ n, P8517061857263828751.a n = A018044 n

end A018044

/-! ## A018044.P12779430394057353722

`A018042(n)+char[A001651(n+1)]`
-/

namespace A018044.P12779430394057353722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018042 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018044.P12779430394057353722

namespace A018044

/-- `A018042(n)+char[A001651(n+1)]` -/
def P12779430394057353722.Spec : Prop :=
  ∀ n, P12779430394057353722.a n = A018044 n

end A018044

/-! ## A018044.P2552268283348241856

`A018042(n)+A000035(A002487(n))`
-/

namespace A018044.P2552268283348241856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018042 n + A000035 (A002487 n).toNat

end

end A018044.P2552268283348241856

namespace A018044

/-- `A018042(n)+A000035(A002487(n))` -/
def P2552268283348241856.Spec : Prop :=
  ∀ n, P2552268283348241856.a n = A018044 n

end A018044

/-! ## A018044.P16669085359788390611

`A018042(n)+A000035(A004396(n))`
-/

namespace A018044.P16669085359788390611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018042 n + A000035 (A004396 n).toNat

end

end A018044.P16669085359788390611

namespace A018044

/-- `A018042(n)+A000035(A004396(n))` -/
def P16669085359788390611.Spec : Prop :=
  ∀ n, P16669085359788390611.a n = A018044 n

end A018044

/-! ## A018044.P11376938157945568263

`A018042(n)+A000035(A092942(n))`
-/

namespace A018044.P11376938157945568263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018042 n + A000035 (A092942 n).toNat

end

end A018044.P11376938157945568263

namespace A018044

/-- `A018042(n)+A000035(A092942(n))` -/
def P11376938157945568263.Spec : Prop :=
  ∀ n, P11376938157945568263.a n = A018044 n

end A018044

/-! ## A018044.P2235020082271130487

`A018042(n)+A000035(A066481(n+3))`
-/

namespace A018044.P2235020082271130487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018042 n + A000035 (A066481 (n + 3)).toNat

end

end A018044.P2235020082271130487

namespace A018044

/-- `A018042(n)+A000035(A066481(n+3))` -/
def P2235020082271130487.Spec : Prop :=
  ∀ n, P2235020082271130487.a n = A018044 n

end A018044

/-! ## A018044.P11246340287169911190

`ceil(sqrt(A018042(2*n)))`
-/

namespace A018044.P11246340287169911190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A018042 (2 * n) : ℝ)⌉

end

end A018044.P11246340287169911190

namespace A018044

/-- `ceil(sqrt(A018042(2*n)))` -/
def P11246340287169911190.Spec : Prop :=
  ∀ n, P11246340287169911190.a n = A018044 n

end A018044

/-! ## A018044.P2093957336743844828

`ceil(sqrt(A018043(2*n)))`
-/

namespace A018044.P2093957336743844828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A018043 (2 * n) : ℝ)⌉

end

end A018044.P2093957336743844828

namespace A018044

/-- `ceil(sqrt(A018043(2*n)))` -/
def P2093957336743844828.Spec : Prop :=
  ∀ n, P2093957336743844828.a n = A018044 n

end A018044

/-! ## A018044.P8719878724287042822

`ceil(A018043(2*n)/A018043(n))`
-/

namespace A018044.P8719878724287042822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018043 (2 * n) : ℚ) / (A018043 n : ℚ)⌉

end

end A018044.P8719878724287042822

namespace A018044

/-- `ceil(A018043(2*n)/A018043(n))` -/
def P8719878724287042822.Spec : Prop :=
  ∀ n, P8719878724287042822.a n = A018044 n

end A018044

/-! ## A018044.P6976365864725925591

`A102283(n²)+A018042(n)`
-/

namespace A018044.P6976365864725925591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102283 (n ^ 2) + A018042 n

end

end A018044.P6976365864725925591

namespace A018044

/-- `A102283(n²)+A018042(n)` -/
def P6976365864725925591.Spec : Prop :=
  ∀ n, P6976365864725925591.a n = A018044 n

end A018044

/-!
# A018045: Powers of cube root of 24 rounded down.

The programs for A018045, the canonical program `A018045.P11791116757497946798` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018045 has offset 0).

The definition of A018045 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 218 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018045.P11791116757497946798

`floor(24^(n/3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018045

/-- `floor(24^(n/3))` -/
def P11791116757497946798.Spec : Prop :=
  ∀ n, P11791116757497946798.a n = A018045 n

theorem P11791116757497946798.correct : P11791116757497946798.Spec := by
  intro n
  simp only [A018045]

end A018045

/-! ## A018045.P9029073364132313302

`ceil(24^(n/3))-n²%3`
-/

namespace A018045.P9029073364132313302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(24 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉ - ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018045.P9029073364132313302

namespace A018045

/-- `ceil(24^(n/3))-n²%3` -/
def P9029073364132313302.Spec : Prop :=
  ∀ n, P9029073364132313302.a n = A018045 n

end A018045

/-! ## A018045.P7596769549797831861

`A018047(n)-A011655(n)`
-/

namespace A018045.P7596769549797831861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018047 n - A011655 n

end

end A018045.P7596769549797831861

namespace A018045

/-- `A018047(n)-A011655(n)` -/
def P7596769549797831861.Spec : Prop :=
  ∀ n, P7596769549797831861.a n = A018045 n

/-- Found by the tactic `unfold_references`. -/
theorem P7596769549797831861.correct : P7596769549797831861.Spec := by
  intro n
  simp only [A018045, Nat.add_sub_cancel, A018045.P7596769549797831861.a, A018045.P11791116757497946798.a, A011655, A011655.P15232422005463079339.a, A018047, A018047.P6361301627475973376.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018045

/-! ## A018045.P3228154397537055908

`A018047(n)-abs(A092220(n))`
-/

namespace A018045.P3228154397537055908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018047 n - |A092220 n|

end

end A018045.P3228154397537055908

namespace A018045

/-- `A018047(n)-abs(A092220(n))` -/
def P3228154397537055908.Spec : Prop :=
  ∀ n, P3228154397537055908.a n = A018045 n

end A018045

/-! ## A018045.P17251833802130728503

`A018047(n)-abs(A102283(n))`
-/

namespace A018045.P17251833802130728503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018047 n - |A102283 n|

end

end A018045.P17251833802130728503

namespace A018045

/-- `A018047(n)-abs(A102283(n))` -/
def P17251833802130728503.Spec : Prop :=
  ∀ n, P17251833802130728503.a n = A018045 n

end A018045

/-! ## A018045.P14753221838401071116

`A018047(n)-abs(A128834(n))`
-/

namespace A018045.P14753221838401071116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018047 n - |A128834 n|

end

end A018045.P14753221838401071116

namespace A018045

/-- `A018047(n)-abs(A128834(n))` -/
def P14753221838401071116.Spec : Prop :=
  ∀ n, P14753221838401071116.a n = A018045 n

end A018045

/-! ## A018045.P8566805315097097118

`A018047(n)-Δ[A004523(n)]`
-/

namespace A018045.P8566805315097097118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018047 n - (f1 (n + 1) - f1 n)

end

end A018045.P8566805315097097118

namespace A018045

/-- `A018047(n)-Δ[A004523(n)]` -/
def P8566805315097097118.Spec : Prop :=
  ∀ n, P8566805315097097118.a n = A018045 n

end A018045

/-! ## A018045.P898343181802058331

`A018047(n)-A204418(n+1)`
-/

namespace A018045.P898343181802058331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018047 n - A204418 (n + 1)

end

end A018045.P898343181802058331

namespace A018045

/-- `A018047(n)-A204418(n+1)` -/
def P898343181802058331.Spec : Prop :=
  ∀ n, P898343181802058331.a n = A018045 n

end A018045

/-! ## A018045.P11261867234758372327

`A092220(2*n)+A018047(n)`
-/

namespace A018045.P11261867234758372327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092220 (2 * n) + A018047 n

end

end A018045.P11261867234758372327

namespace A018045

/-- `A092220(2*n)+A018047(n)` -/
def P11261867234758372327.Spec : Prop :=
  ∀ n, P11261867234758372327.a n = A018045 n

end A018045

/-! ## A018045.P15454078098942652499

`A018047(n)-Δ[A002264(2*n)]`
-/

namespace A018045.P15454078098942652499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018047 n - (f1 (n + 1) - f1 n)

end

end A018045.P15454078098942652499

namespace A018045

/-- `A018047(n)-Δ[A002264(2*n)]` -/
def P15454078098942652499.Spec : Prop :=
  ∀ n, P15454078098942652499.a n = A018045 n

end A018045

/-! ## A018045.P11155448753585145842

`A018039(n)+A018047(n)-A018041(n)`
-/

namespace A018045.P11155448753585145842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018039 n + (A018047 n - A018041 n)

end

end A018045.P11155448753585145842

namespace A018045

/-- `A018039(n)+A018047(n)-A018041(n)` -/
def P11155448753585145842.Spec : Prop :=
  ∀ n, P11155448753585145842.a n = A018045 n

/-- Found by the tactic `unfold_references`. -/
theorem P11155448753585145842.correct : P11155448753585145842.Spec := by
  intro n
  simp only [A018045, Nat.add_sub_cancel, A018045.P11155448753585145842.a, A018045.P11791116757497946798.a, A018039, A018039.P10423894034091347797.a, A018041, A018041.P12813239236874280382.a, A018047, A018047.P6361301627475973376.a, A011655, A011655.P15232422005463079339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018045

/-! ## A018045.P7784950726650876352

`A018047(n)-lcm(A054977(n), A128834(n))`
-/

namespace A018045.P7784950726650876352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018047 n - (Int.lcm (A054977 n) (A128834 n) : ℤ)

end

end A018045.P7784950726650876352

namespace A018045

/-- `A018047(n)-lcm(A054977(n), A128834(n))` -/
def P7784950726650876352.Spec : Prop :=
  ∀ n, P7784950726650876352.a n = A018045 n

end A018045

/-! ## A018045.P15151527093556897549

`A018047(n)-A102283(n²)`
-/

namespace A018045.P15151527093556897549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018047 n - A102283 (n ^ 2)

end

end A018045.P15151527093556897549

namespace A018045

/-- `A018047(n)-A102283(n²)` -/
def P15151527093556897549.Spec : Prop :=
  ∀ n, P15151527093556897549.a n = A018045 n

end A018045

/-!
# A018046: Powers of cube root of 24 rounded to nearest integer.

The programs for A018046, the canonical program `A018046.P4298966318019453348` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018046 has offset 0).

The definition of A018046 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 218 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018046.P4298966318019453348

`round((2*root(3, 3))^n)`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018046

/-- `round((2*root(3, 3))^n)` -/
def P4298966318019453348.Spec : Prop :=
  ∀ n, P4298966318019453348.a n = A018046 n

theorem P4298966318019453348.correct : P4298966318019453348.Spec := by
  intro n
  simp only [A018046]

end A018046

/-! ## A018046.P13667325368198792060

`round(24^(n/3))%A254463(n)`
-/

namespace A018046.P13667325368198792060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((24 : ℝ) ^ ((n : ℚ) / 3 : ℝ))) (A254463 n)

end

end A018046.P13667325368198792060

namespace A018046

/-- `round(24^(n/3))%A254463(n)` -/
def P13667325368198792060.Spec : Prop :=
  ∀ n, P13667325368198792060.a n = A018046 n

end A018046

/-! ## A018046.P16369246027015096924

`ceil(A018047(2*n)/A018047(n))`
-/

namespace A018046.P16369246027015096924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018047 (2 * n) : ℚ) / (A018047 n : ℚ)⌉

end

end A018046.P16369246027015096924

namespace A018046

/-- `ceil(A018047(2*n)/A018047(n))` -/
def P16369246027015096924.Spec : Prop :=
  ∀ n, P16369246027015096924.a n = A018046 n

end A018046

/-!
# A018047: Powers of cube root of 24 rounded up.

The programs for A018047, the canonical program `A018047.P6361301627475973376` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018047 has offset 0).

The definition of A018047 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 218 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018047.P7881793917695945952

`ceil(24^(n/3))`
-/

namespace A018047.P7881793917695945952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(24 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌉

end

end A018047.P7881793917695945952

namespace A018047

/-- `ceil(24^(n/3))` -/
def P7881793917695945952.Spec : Prop :=
  ∀ n, P7881793917695945952.a n = A018047 n

end A018047

/-! ## A018047.P11238848224281956548

`floor(24^(n/3))+n²%3`
-/

namespace A018047.P11238848224281956548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(24 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + ((n ^ 2 % 3 : ℕ) : ℤ)

end

end A018047.P11238848224281956548

namespace A018047

/-- `floor(24^(n/3))+n²%3` -/
def P11238848224281956548.Spec : Prop :=
  ∀ n, P11238848224281956548.a n = A018047 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P11238848224281956548.correct : P11238848224281956548.Spec := by
  sequence_tactic Tactics.offset_window_closers [A018047] [A018047.P11238848224281956548.a, A018047.P6361301627475973376.a] []

end A018047

/-! ## A018047.P17378395786288999987

`A011655(n)+floor(24^(n/3))`
-/

namespace A018047.P17378395786288999987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 n + ⌊(24 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋

end

end A018047.P17378395786288999987

namespace A018047

/-- `A011655(n)+floor(24^(n/3))` -/
def P17378395786288999987.Spec : Prop :=
  ∀ n, P17378395786288999987.a n = A018047 n

/-- Found by the tactic `unfold_references`. -/
theorem P17378395786288999987.correct : P17378395786288999987.Spec := by
  intro n
  simp only [A018047, Nat.add_sub_cancel, A018047.P17378395786288999987.a, A018047.P6361301627475973376.a, A011655, A011655.P15232422005463079339.a, A018045, A018045.P11791116757497946798.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018047

/-! ## A018047.P7209383825699046329

`floor(24^(n/3))+abs(A102283(n))`
-/

namespace A018047.P7209383825699046329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(24 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + |A102283 n|

end

end A018047.P7209383825699046329

namespace A018047

/-- `floor(24^(n/3))+abs(A102283(n))` -/
def P7209383825699046329.Spec : Prop :=
  ∀ n, P7209383825699046329.a n = A018047 n

end A018047

/-! ## A018047.P3168981408697375331

`floor(24^(n/3))+abs(A128834(n))`
-/

namespace A018047.P3168981408697375331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(24 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋ + |A128834 n|

end

end A018047.P3168981408697375331

namespace A018047

/-- `floor(24^(n/3))+abs(A128834(n))` -/
def P3168981408697375331.Spec : Prop :=
  ∀ n, P3168981408697375331.a n = A018047 n

end A018047

/-! ## A018047.P6361301627475973376

`A018045(n)+A011655(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018047

/-- `A018045(n)+A011655(n)` -/
def P6361301627475973376.Spec : Prop :=
  ∀ n, P6361301627475973376.a n = A018047 n

theorem P6361301627475973376.correct : P6361301627475973376.Spec := by
  intro n
  simp only [A018047]

end A018047

/-! ## A018047.P9136485691353984376

`A018045(n)+abs(A092220(n))`
-/

namespace A018047.P9136485691353984376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018045 n + |A092220 n|

end

end A018047.P9136485691353984376

namespace A018047

/-- `A018045(n)+abs(A092220(n))` -/
def P9136485691353984376.Spec : Prop :=
  ∀ n, P9136485691353984376.a n = A018047 n

end A018047

/-! ## A018047.P5749025981001412436

`A018045(n)+Δ[A004523(n)]`
-/

namespace A018047.P5749025981001412436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018045 n + (f1 (n + 1) - f1 n)

end

end A018047.P5749025981001412436

namespace A018047

/-- `A018045(n)+Δ[A004523(n)]` -/
def P5749025981001412436.Spec : Prop :=
  ∀ n, P5749025981001412436.a n = A018047 n

end A018047

/-! ## A018047.P8297147830587061267

`A018045(n)-A092220(2*n)`
-/

namespace A018047.P8297147830587061267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018045 n - A092220 (2 * n)

end

end A018047.P8297147830587061267

namespace A018047

/-- `A018045(n)-A092220(2*n)` -/
def P8297147830587061267.Spec : Prop :=
  ∀ n, P8297147830587061267.a n = A018047 n

end A018047

/-! ## A018047.P17322681172705409725

`A018045(n)+A000035(A002487(n))`
-/

namespace A018047.P17322681172705409725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018045 n + A000035 (A002487 n).toNat

end

end A018047.P17322681172705409725

namespace A018047

/-- `A018045(n)+A000035(A002487(n))` -/
def P17322681172705409725.Spec : Prop :=
  ∀ n, P17322681172705409725.a n = A018047 n

end A018047

/-! ## A018047.P17305858747019692696

`A018045(n)+A000035(A004396(n))`
-/

namespace A018047.P17305858747019692696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018045 n + A000035 (A004396 n).toNat

end

end A018047.P17305858747019692696

namespace A018047

/-- `A018045(n)+A000035(A004396(n))` -/
def P17305858747019692696.Spec : Prop :=
  ∀ n, P17305858747019692696.a n = A018047 n

end A018047

/-! ## A018047.P1447781611964003711

`A018026(n)+A018045(n)-A018024(n)`
-/

namespace A018047.P1447781611964003711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018026 n + (A018045 n - A018024 n)

end

end A018047.P1447781611964003711

namespace A018047

/-- `A018026(n)+A018045(n)-A018024(n)` -/
def P1447781611964003711.Spec : Prop :=
  ∀ n, P1447781611964003711.a n = A018047 n

/-- Found by the tactic `unfold_references`. -/
theorem P1447781611964003711.correct : P1447781611964003711.Spec := by
  intro n
  simp only [A018047, Nat.add_sub_cancel, A018047.P1447781611964003711.a, A018047.P6361301627475973376.a, A011655, A011655.P15232422005463079339.a, A018024, A018024.P14954635159169993979.a, A018026, A018026.P9406872516472099550.a, A018045, A018045.P11791116757497946798.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018047

/-!
# A018048: Powers of fourth root of 2 rounded down.

The programs for A018048, the canonical program `A018048.P631130173082114317` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018048 has offset 0).

The definition of A018048 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1329 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018048.P631130173082114317

`floor(2^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018048

/-- `floor(2^(n/4))` -/
def P631130173082114317.Spec : Prop :=
  ∀ n, P631130173082114317.a n = A018048 n

theorem P631130173082114317.correct : P631130173082114317.Spec := by
  intro n
  simp only [A018048]

end A018048

/-! ## A018048.P13262553432153359733

`A018050(n)-A166486(n)`
-/

namespace A018048.P13262553432153359733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018050 n - A166486 n

end

end A018048.P13262553432153359733

namespace A018048

/-- `A018050(n)-A166486(n)` -/
def P13262553432153359733.Spec : Prop :=
  ∀ n, P13262553432153359733.a n = A018048 n

/-- Found by the tactic `unfold_references`. -/
theorem P13262553432153359733.correct : P13262553432153359733.Spec := by
  intro n
  simp only [A018048, Nat.add_sub_cancel, A018048.P13262553432153359733.a, A018048.P631130173082114317.a, A018050, A018050.P7202811115113250674.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018048

/-! ## A018048.P13752504697274322058

`A018050(n)+A018066(n)-A018068(n)`
-/

namespace A018048.P13752504697274322058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018050 n + (A018066 n - A018068 n)

end

end A018048.P13752504697274322058

namespace A018048

/-- `A018050(n)+A018066(n)-A018068(n)` -/
def P13752504697274322058.Spec : Prop :=
  ∀ n, P13752504697274322058.a n = A018048 n

/-- Found by the tactic `unfold_references`. -/
theorem P13752504697274322058.correct : P13752504697274322058.Spec := by
  intro n
  simp only [A018048, Nat.add_sub_cancel, A018048.P13752504697274322058.a, A018048.P631130173082114317.a, A018050, A018050.P7202811115113250674.a, A018066, A018066.P7812183996928124791.a, A018068, A018068.P1534183736500244742.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018048

/-! ## A018048.P17092117341775134513

`ceil(sqrt(sqrt(A000051(n))))-1`
-/

namespace A018048.P17092117341775134513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Real.sqrt (A000051 n : ℝ))⌉ - 1

end

end A018048.P17092117341775134513

namespace A018048

/-- `ceil(sqrt(sqrt(A000051(n))))-1` -/
def P17092117341775134513.Spec : Prop :=
  ∀ n, P17092117341775134513.a n = A018048 n

end A018048

/-! ## A018048.P9624061731463483364

`ceil(sqrt(sqrt(A052531(n))))-1`
-/

namespace A018048.P9624061731463483364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Real.sqrt (A052531 n : ℝ))⌉ - 1

end

end A018048.P9624061731463483364

namespace A018048

/-- `ceil(sqrt(sqrt(A052531(n))))-1` -/
def P9624061731463483364.Spec : Prop :=
  ∀ n, P9624061731463483364.a n = A018048 n

end A018048

/-! ## A018048.P18224856546150128838

`ceil(sqrt(sqrt(A052957(n))))-1`
-/

namespace A018048.P18224856546150128838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Real.sqrt (A052957 n : ℝ))⌉ - 1

end

end A018048.P18224856546150128838

namespace A018048

/-- `ceil(sqrt(sqrt(A052957(n))))-1` -/
def P18224856546150128838.Spec : Prop :=
  ∀ n, P18224856546150128838.a n = A018048 n

end A018048

/-! ## A018048.P15065839732761026898

`ceil(sqrt(sqrt(A357751(n))))-1`
-/

namespace A018048.P15065839732761026898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Real.sqrt (A357751 n : ℝ))⌉ - 1

end

end A018048.P15065839732761026898

namespace A018048

/-- `ceil(sqrt(sqrt(A357751(n))))-1` -/
def P15065839732761026898.Spec : Prop :=
  ∀ n, P15065839732761026898.a n = A018048 n

end A018048

/-! ## A018048.P10088541302069611587

`ceil(sqrt(sqrt(A185376(n+1))))-1`
-/

namespace A018048.P10088541302069611587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Real.sqrt (A185376 (n + 1) : ℝ))⌉ - 1

end

end A018048.P10088541302069611587

namespace A018048

/-- `ceil(sqrt(sqrt(A185376(n+1))))-1` -/
def P10088541302069611587.Spec : Prop :=
  ∀ n, P10088541302069611587.a n = A018048 n

end A018048

/-! ## A018048.P14044438296358193933

`A000027(floor(sqrt(sqrt(2^n+1))))`
-/

namespace A018048.P14044438296358193933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 ⌊Real.sqrt (Real.sqrt (2 ^ n + 1 : ℝ))⌋.toNat

end

end A018048.P14044438296358193933

namespace A018048

/-- `A000027(floor(sqrt(sqrt(2^n+1))))` -/
def P14044438296358193933.Spec : Prop :=
  ∀ n, P14044438296358193933.a n = A018048 n

end A018048

/-! ## A018048.P13114768887458763487

`fp[4*log2(n+1)]`
-/

namespace A018048.P13114768887458763487
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  4 * Real.logb 2 (n + 1 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A018048.P13114768887458763487

namespace A018048

/-- `fp[4*log2(n+1)]` -/
def P13114768887458763487.Spec : Prop :=
  ∀ n, (P13114768887458763487.a n : ℤ) = A018048 n

end A018048

/-!
# A018049: Powers of fourth root of 2 rounded to nearest integer.

The programs for A018049, the canonical program `A018049.P9155946535238031673` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018049 has offset 0).

The definition of A018049 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1285 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018049.P8469557073948390073

`round(2^(n/4))`
-/

namespace A018049.P8469557073948390073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 : ℝ) ^ ((n : ℚ) / 4 : ℝ))

end

end A018049.P8469557073948390073

namespace A018049

/-- `round(2^(n/4))` -/
def P8469557073948390073.Spec : Prop :=
  ∀ n, P8469557073948390073.a n = A018049 n

end A018049

/-! ## A018049.P9155946535238031673

`A018048(A020705(n))-A018048(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018049

/-- `A018048(A020705(n))-A018048(n)` -/
def P9155946535238031673.Spec : Prop :=
  ∀ n, P9155946535238031673.a n = A018049 n

theorem P9155946535238031673.correct : P9155946535238031673.Spec := by
  intro n
  simp only [A018049]

end A018049

/-! ## A018049.P9464537428317608412

`ceil(A018050(2*n)/A018050(n))`
-/

namespace A018049.P9464537428317608412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018050 (2 * n) : ℚ) / (A018050 n : ℚ)⌉

end

end A018049.P9464537428317608412

namespace A018049

/-- `ceil(A018050(2*n)/A018050(n))` -/
def P9464537428317608412.Spec : Prop :=
  ∀ n, P9464537428317608412.a n = A018049 n

end A018049

/-! ## A018049.P5623664030016636852

`A000027(round(sqrt(sqrt(2)^n)))`
-/

namespace A018049.P5623664030016636852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (SequenceMachineLib.roundAway (Real.sqrt (Real.sqrt (2 : ℝ) ^ n))).toNat

end

end A018049.P5623664030016636852

namespace A018049

/-- `A000027(round(sqrt(sqrt(2)^n)))` -/
def P5623664030016636852.Spec : Prop :=
  ∀ n, P5623664030016636852.a n = A018049 n

end A018049

/-! ## A018049.P17951913330254179464

`fp[log2((n²+n)²+1)]`
-/

namespace A018049.P17951913330254179464
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((n ^ 2 + n) ^ 2 + 1 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A018049.P17951913330254179464

namespace A018049

/-- `fp[log2((n²+n)²+1)]` -/
def P17951913330254179464.Spec : Prop :=
  ∀ n, (P17951913330254179464.a n : ℤ) = A018049 n

end A018049

/-!
# A018050: Powers of fourth root of 2 rounded up.

The programs for A018050, the canonical program `A018050.P7202811115113250674` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018050 has offset 0).

The definition of A018050 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1329 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018050.P487729746663801618

`ceil(2^(n/4))`
-/

namespace A018050.P487729746663801618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉

end

end A018050.P487729746663801618

namespace A018050

/-- `ceil(2^(n/4))` -/
def P487729746663801618.Spec : Prop :=
  ∀ n, P487729746663801618.a n = A018050 n

end A018050

/-! ## A018050.P7202811115113250674

`A166486(n)+A018048(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018050

/-- `A166486(n)+A018048(n)` -/
def P7202811115113250674.Spec : Prop :=
  ∀ n, P7202811115113250674.a n = A018050 n

theorem P7202811115113250674.correct : P7202811115113250674.Spec := by
  intro n
  simp only [A018050]

end A018050

/-! ## A018050.P1635326747527344691

`A018048(n)+A075553(n)²`
-/

namespace A018050.P1635326747527344691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018048 n + A075553 n ^ 2

end

end A018050.P1635326747527344691

namespace A018050

/-- `A018048(n)+A075553(n)²` -/
def P1635326747527344691.Spec : Prop :=
  ∀ n, P1635326747527344691.a n = A018050 n

end A018050

/-! ## A018050.P11173325650582330314

`A018048(n)+A032527(n)%2`
-/

namespace A018050.P11173325650582330314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018048 n + Int.tmod (A032527 n) 2

end

end A018050.P11173325650582330314

namespace A018050

/-- `A018048(n)+A032527(n)%2` -/
def P11173325650582330314.Spec : Prop :=
  ∀ n, P11173325650582330314.a n = A018050 n

end A018050

/-! ## A018050.P9658052329026157968

`floor(sqrt(sqrt(2^n-a(n-1))))+1` with `a(0)=1`
-/

namespace A018050.P9658052329026157968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊Real.sqrt (Real.sqrt ((2 ^ n : ℤ) - a (n - 1) : ℝ))⌋ + 1

end

end A018050.P9658052329026157968

namespace A018050

/-- `floor(sqrt(sqrt(2^n-a(n-1))))+1` -/
def P9658052329026157968.Spec : Prop :=
  ∀ n, P9658052329026157968.a n = A018050 n

end A018050

/-! ## A018050.P8557659015717664376

`a(n-1)+ceil(sqrt(sqrt(2^n))-a(n-1))` with `a(0)=1`
-/

namespace A018050.P8557659015717664376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ⌈Real.sqrt (Real.sqrt (2 ^ n : ℝ)) - (a (n - 1) : ℝ)⌉

end

end A018050.P8557659015717664376

namespace A018050

/-- `a(n-1)+ceil(sqrt(sqrt(2^n))-a(n-1))` -/
def P8557659015717664376.Spec : Prop :=
  ∀ n, P8557659015717664376.a n = A018050 n

end A018050

/-! ## A018050.P687484391604654284

`a(n-1)-floor(a(n-1)-sqrt(sqrt(2^n)))` with `a(0)=1`
-/

namespace A018050.P687484391604654284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - ⌊(a (n - 1) : ℝ) - Real.sqrt (Real.sqrt (2 ^ n : ℝ))⌋

end

end A018050.P687484391604654284

namespace A018050

/-- `a(n-1)-floor(a(n-1)-sqrt(sqrt(2^n)))` -/
def P687484391604654284.Spec : Prop :=
  ∀ n, P687484391604654284.a n = A018050 n

end A018050

/-! ## A018050.P5319960098338900082

`floor(sqrt(sqrt(A000225(n))))+1`
-/

namespace A018050.P5319960098338900082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A000225 n : ℝ))⌋ + 1

end

end A018050.P5319960098338900082

namespace A018050

/-- `floor(sqrt(sqrt(A000225(n))))+1` -/
def P5319960098338900082.Spec : Prop :=
  ∀ n, P5319960098338900082.a n = A018050 n

end A018050

/-! ## A018050.P12603664415383530074

`ceil(sqrt(sqrt(2^n)))%A000051(n)`
-/

namespace A018050.P12603664415383530074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈Real.sqrt (Real.sqrt (2 ^ n : ℝ))⌉ (A000051 n)

end

end A018050.P12603664415383530074

namespace A018050

/-- `ceil(sqrt(sqrt(2^n)))%A000051(n)` -/
def P12603664415383530074.Spec : Prop :=
  ∀ n, P12603664415383530074.a n = A018050 n

end A018050

/-! ## A018050.P2551069692363045351

`fp[log2(n²²+1)]`
-/

namespace A018050.P2551069692363045351
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((n ^ 2) ^ 2 + 1 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A018050.P2551069692363045351

namespace A018050

/-- `fp[log2(n²²+1)]` -/
def P2551069692363045351.Spec : Prop :=
  ∀ n, (P2551069692363045351.a n : ℤ) = A018050 n

end A018050

/-!
# A018051: Powers of fourth root of 3 rounded down.

The programs for A018051, the canonical program `A018051.P9620246204428925504` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018051 has offset 0).

The definition of A018051 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 839 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018051.P9620246204428925504

`floor(3^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018051

/-- `floor(3^(n/4))` -/
def P9620246204428925504.Spec : Prop :=
  ∀ n, P9620246204428925504.a n = A018051 n

theorem P9620246204428925504.correct : P9620246204428925504.Spec := by
  intro n
  simp only [A018051]

end A018051

/-! ## A018051.P1815825439786830677

`A018053(n)-A166486(n)`
-/

namespace A018051.P1815825439786830677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018053 n - A166486 n

end

end A018051.P1815825439786830677

namespace A018051

/-- `A018053(n)-A166486(n)` -/
def P1815825439786830677.Spec : Prop :=
  ∀ n, P1815825439786830677.a n = A018051 n

/-- Found by the tactic `unfold_references`. -/
theorem P1815825439786830677.correct : P1815825439786830677.Spec := by
  intro n
  simp only [A018051, Nat.add_sub_cancel, A018051.P1815825439786830677.a, A018051.P9620246204428925504.a, A018053, A018053.P10874141411522457307.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018051

/-! ## A018051.P1384183673809034138

`A018053(n)-A059841(A008619(n)*A059841(n))`
-/

namespace A018051.P1384183673809034138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018053 n - A059841 (A008619 n * A059841 n).toNat

end

end A018051.P1384183673809034138

namespace A018051

/-- `A018053(n)-A059841(A008619(n)*A059841(n))` -/
def P1384183673809034138.Spec : Prop :=
  ∀ n, P1384183673809034138.a n = A018051 n

end A018051

/-! ## A018051.P62025885289603370

`A018053(n)+A018060(n)-A018062(n)`
-/

namespace A018051.P62025885289603370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018053 n + (A018060 n - A018062 n)

end

end A018051.P62025885289603370

namespace A018051

/-- `A018053(n)+A018060(n)-A018062(n)` -/
def P62025885289603370.Spec : Prop :=
  ∀ n, P62025885289603370.a n = A018051 n

/-- Found by the tactic `unfold_references`. -/
theorem P62025885289603370.correct : P62025885289603370.Spec := by
  intro n
  simp only [A018051, Nat.add_sub_cancel, A018051.P62025885289603370.a, A018051.P9620246204428925504.a, A018053, A018053.P10874141411522457307.a, A018060, A018060.P7176242607218543114.a, A018062, A018062.P8777464907617138448.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018051

/-! ## A018051.P7146564931705901639

`ceil(sqrt(sqrt(A102345(n))))-1`
-/

namespace A018051.P7146564931705901639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Real.sqrt (A102345 n : ℝ))⌉ - 1

end

end A018051.P7146564931705901639

namespace A018051

/-- `ceil(sqrt(sqrt(A102345(n))))-1` -/
def P7146564931705901639.Spec : Prop :=
  ∀ n, P7146564931705901639.a n = A018051 n

end A018051

/-! ## A018051.P14559709962571654994

`ceil(sqrt(sqrt(A318609(n+1))))-1`
-/

namespace A018051.P14559709962571654994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Real.sqrt (A318609 (n + 1) : ℝ))⌉ - 1

end

end A018051.P14559709962571654994

namespace A018051

/-- `ceil(sqrt(sqrt(A318609(n+1))))-1` -/
def P14559709962571654994.Spec : Prop :=
  ∀ n, P14559709962571654994.a n = A018051 n

end A018051

/-! ## A018051.P15067221237072011401

`A018053(n)-A059841(∑[A008619(n)])`
-/

namespace A018051.P15067221237072011401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018053 n - A059841 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A018051.P15067221237072011401

namespace A018051

/-- `A018053(n)-A059841(∑[A008619(n)])` -/
def P15067221237072011401.Spec : Prop :=
  ∀ n, P15067221237072011401.a n = A018051 n

end A018051

/-!
# A018052: Powers of fourth root of 3 rounded to nearest integer.

The programs for A018052, the canonical program `A018052.P5388622727807734156` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018052 has offset 0).

The definition of A018052 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 839 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018052.P5388622727807734156

`round(3^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018052

/-- `round(3^(n/4))` -/
def P5388622727807734156.Spec : Prop :=
  ∀ n, P5388622727807734156.a n = A018052 n

theorem P5388622727807734156.correct : P5388622727807734156.Spec := by
  intro n
  simp only [A018052]

end A018052

/-! ## A018052.P2737993888183041800

`lcm((-1)^n, round(sqrt(sqrt(3)^n)))`
-/

namespace A018052.P2737993888183041800
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((-1) ^ n) (SequenceMachineLib.roundAway (Real.sqrt (Real.sqrt (3 : ℝ) ^ n)))

end

end A018052.P2737993888183041800

namespace A018052

/-- `lcm((-1)^n, round(sqrt(sqrt(3)^n)))` -/
def P2737993888183041800.Spec : Prop :=
  ∀ n, (P2737993888183041800.a n : ℤ) = A018052 n

end A018052

/-! ## A018052.P8117050496722477792

`cos(-π)²*round(sqrt(sqrt(3)^n))`
-/

namespace A018052.P8117050496722477792
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos (-Real.pi) ^ 2 * (SequenceMachineLib.roundAway (Real.sqrt (Real.sqrt (3 : ℝ) ^ n)) : ℝ)

end

end A018052.P8117050496722477792

namespace A018052

/-- `cos(-π)²*round(sqrt(sqrt(3)^n))` -/
def P8117050496722477792.Spec : Prop :=
  ∀ n, P8117050496722477792.a n = (A018052 n : ℝ)

end A018052

/-! ## A018052.P3548097558231986504

`round(sqrt(sqrt(3)^n))%A059162(n)`
-/

namespace A018052.P3548097558231986504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (Real.sqrt (3 : ℝ) ^ n))) (A059162 n)

end

end A018052.P3548097558231986504

namespace A018052

/-- `round(sqrt(sqrt(3)^n))%A059162(n)` -/
def P3548097558231986504.Spec : Prop :=
  ∀ n, P3548097558231986504.a n = A018052 n

end A018052

/-! ## A018052.P13643246778817436868

`A000194(A017914(n))`
-/

namespace A018052.P13643246778817436868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A017914 n).toNat

end

end A018052.P13643246778817436868

namespace A018052

/-- `A000194(A017914(n))` -/
def P13643246778817436868.Spec : Prop :=
  ∀ n, P13643246778817436868.a n = A018052 n

end A018052

/-!
# A018053: Powers of fourth root of 3 rounded up.

The programs for A018053, the canonical program `A018053.P10874141411522457307` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018053 has offset 0).

The definition of A018053 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 839 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018053.P13696043756398534236

`ceil(3^(n/4))`
-/

namespace A018053.P13696043756398534236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉

end

end A018053.P13696043756398534236

namespace A018053

/-- `ceil(3^(n/4))` -/
def P13696043756398534236.Spec : Prop :=
  ∀ n, P13696043756398534236.a n = A018053 n

end A018053

/-! ## A018053.P10874141411522457307

`A166486(n)+A018051(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018053

/-- `A166486(n)+A018051(n)` -/
def P10874141411522457307.Spec : Prop :=
  ∀ n, P10874141411522457307.a n = A018053 n

theorem P10874141411522457307.correct : P10874141411522457307.Spec := by
  intro n
  simp only [A018053]

end A018053

/-! ## A018053.P17582270338902017599

`a(n-1)+ceil(sqrt(sqrt(3)^n)-a(n-1))` with `a(0)=1`
-/

namespace A018053.P17582270338902017599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ⌈Real.sqrt (Real.sqrt (3 : ℝ) ^ n) - (a (n - 1) : ℝ)⌉

end

end A018053.P17582270338902017599

namespace A018053

/-- `a(n-1)+ceil(sqrt(sqrt(3)^n)-a(n-1))` -/
def P17582270338902017599.Spec : Prop :=
  ∀ n, P17582270338902017599.a n = A018053 n

end A018053

/-! ## A018053.P3438186185422508070

`a(n-1)-floor(a(n-1)-sqrt(sqrt(3)^n))` with `a(0)=1`
-/

namespace A018053.P3438186185422508070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - ⌊(a (n - 1) : ℝ) - Real.sqrt (Real.sqrt (3 : ℝ) ^ n)⌋

end

end A018053.P3438186185422508070

namespace A018053

/-- `a(n-1)-floor(a(n-1)-sqrt(sqrt(3)^n))` -/
def P3438186185422508070.Spec : Prop :=
  ∀ n, P3438186185422508070.a n = A018053 n

end A018053

/-! ## A018053.P4675783185229827643

`floor(sqrt(sqrt(A024023(n))))+1`
-/

namespace A018053.P4675783185229827643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A024023 n : ℝ))⌋ + 1

end

end A018053.P4675783185229827643

namespace A018053

/-- `floor(sqrt(sqrt(A024023(n))))+1` -/
def P4675783185229827643.Spec : Prop :=
  ∀ n, P4675783185229827643.a n = A018053 n

end A018053

/-!
# A018054: Expansion of 1/((1-3*x)*(1-7*x)*(1-11*x)).

The programs for A018054, the canonical program `A018054.P1871058716084968106` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018054 has offset 0).

The definition of A018054 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+131x^2-231x^3))` (program `A018054.P1871058716084968106`, by `A018054.P1871058716084968106.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A018054.P1871058716084968106

`ogf(1/(1-21x+131x^2-231x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018054

/-- `ogf(1/(1-21x+131x^2-231x^3))` -/
def P1871058716084968106.Spec : Prop :=
  ∀ n, P1871058716084968106.a n = A018054 n

theorem P1871058716084968106.correct : P1871058716084968106.Spec := by
  intro n
  simp only [A018054]

end A018054

/-! ## A018054.P5032301371897729527

`18*a(n-1)-77*a(n-2)+3^n` with `a(0)=1, a(1)=21`
-/

namespace A018054.P5032301371897729527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21] fun n a =>
  18 * a (n - 1) - 77 * a (n - 2) + (3 ^ n : ℤ)

end

end A018054.P5032301371897729527

namespace A018054

/-- `18*a(n-1)-77*a(n-2)+3^n` -/
def P5032301371897729527.Spec : Prop :=
  ∀ n, P5032301371897729527.a n = A018054 n

/-- Found by the tactic `generating_function`. -/
theorem P5032301371897729527.correct : P5032301371897729527.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018054, Nat.add_sub_cancel, A018054.P5032301371897729527.a, A018054.P1871058716084968106.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018054

/-! ## A018054.P14066344583246387428

`(11^(n+2)-2*7^(n+2)+3^(n+2))/32`
-/

namespace A018054.P14066344583246387428
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 2) : ℤ) - (2 * 7 ^ (n + 2) : ℤ) + (3 ^ (n + 2) : ℤ) : ℚ) / 32

end

end A018054.P14066344583246387428

namespace A018054

/-- `(11^(n+2)-2*7^(n+2)+3^(n+2))/32` -/
def P14066344583246387428.Spec : Prop :=
  ∀ n, P14066344583246387428.a n = (A018054 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14066344583246387428.correct : P14066344583246387428.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018054, Nat.add_sub_cancel, A018054.P14066344583246387428.a, A018054.P1871058716084968106.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018054

/-! ## A018054.P5214148501249726224

`A016138(n)+12*a(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A018054.P5214148501249726224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016138 n + 12 * a (n - 1) - a (n - 1)

end

end A018054.P5214148501249726224

namespace A018054

/-- `A016138(n)+12*a(n-1)-a(n-1)` -/
def P5214148501249726224.Spec : Prop :=
  ∀ n, P5214148501249726224.a n = A018054 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5214148501249726224.correct : P5214148501249726224.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018054] [A018054.P5214148501249726224.a, A018054.P1871058716084968106.a] [A016138, A016138.P16394303589190341108.a]

end A018054

/-! ## A018054.P5921889339206846052

`A225469(∑[n+2]+3)`
-/

namespace A018054.P5921889339206846052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225469 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A018054.P5921889339206846052

namespace A018054

/-- `A225469(∑[n+2]+3)` -/
def P5921889339206846052.Spec : Prop :=
  ∀ n, P5921889339206846052.a n = A018054 n

end A018054

/-!
# A018055: Expansion of 1/((1-3*x)*(1-7*x)*(1-12*x)).

The programs for A018055, the canonical program `A018055.P9376019683650192817` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018055 has offset 0).

The definition of A018055 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+141x^2-252x^3))` (program `A018055.P9376019683650192817`, by `A018055.P9376019683650192817.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A018055.P15742584883694483210

`19*a(n-1)-84*a(n-2)+3^n` with `a(0)=1, a(1)=22`
-/

namespace A018055.P15742584883694483210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 22] fun n a =>
  19 * a (n - 1) - 84 * a (n - 2) + (3 ^ n : ℤ)

end

end A018055.P15742584883694483210

namespace A018055

/-- `19*a(n-1)-84*a(n-2)+3^n` -/
def P15742584883694483210.Spec : Prop :=
  ∀ n, P15742584883694483210.a n = A018055 n

/-- Found by the tactic `generating_function`. -/
theorem P15742584883694483210.correct : P15742584883694483210.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018055, Nat.add_sub_cancel, A018055.P15742584883694483210.a, A018055.P9376019683650192817.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018055

/-! ## A018055.P9376019683650192817

`ogf(1/(1-22x+141x^2-252x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018055

/-- `ogf(1/(1-22x+141x^2-252x^3))` -/
def P9376019683650192817.Spec : Prop :=
  ∀ n, P9376019683650192817.a n = A018055 n

theorem P9376019683650192817.correct : P9376019683650192817.Spec := by
  intro n
  simp only [A018055]

end A018055

/-! ## A018055.P18057597004940978833

`(4*12^(n+2)-9*7^(n+2)+5*3^(n+2))/180`
-/

namespace A018055.P18057597004940978833
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * 12 ^ (n + 2) : ℤ) - (9 * 7 ^ (n + 2) : ℤ) + (5 * 3 ^ (n + 2) : ℤ) : ℚ) / 180

end

end A018055.P18057597004940978833

namespace A018055

/-- `(4*12^(n+2)-9*7^(n+2)+5*3^(n+2))/180` -/
def P18057597004940978833.Spec : Prop :=
  ∀ n, P18057597004940978833.a n = (A018055 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P18057597004940978833.correct : P18057597004940978833.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018055, Nat.add_sub_cancel, A018055.P18057597004940978833.a, A018055.P9376019683650192817.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018055

/-! ## A018055.P5438440967753381736

`A016184(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A018055.P5438440967753381736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016184 n + 3 * a (n - 1)

end

end A018055.P5438440967753381736

namespace A018055

/-- `A016184(n)+3*a(n-1)` -/
def P5438440967753381736.Spec : Prop :=
  ∀ n, P5438440967753381736.a n = A018055 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5438440967753381736.correct : P5438440967753381736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018055] [A018055.P5438440967753381736.a, A018055.P9376019683650192817.a] [A016184, A016184.P7537934679533340713.a]

end A018055

/-! ## A018055.P2407976507095955780

`A016147(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A018055.P2407976507095955780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016147 n + 7 * a (n - 1)

end

end A018055.P2407976507095955780

namespace A018055

/-- `A016147(n)+7*a(n-1)` -/
def P2407976507095955780.Spec : Prop :=
  ∀ n, P2407976507095955780.a n = A018055 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2407976507095955780.correct : P2407976507095955780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018055] [A018055.P2407976507095955780.a, A018055.P9376019683650192817.a] [A016147, A016147.P10969337429018647893.a]

end A018055

/-! ## A018055.P16541392517070038886

`A016138(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A018055.P16541392517070038886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016138 n + 12 * a (n - 1)

end

end A018055.P16541392517070038886

namespace A018055

/-- `A016138(n)+12*a(n-1)` -/
def P16541392517070038886.Spec : Prop :=
  ∀ n, P16541392517070038886.a n = A018055 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16541392517070038886.correct : P16541392517070038886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018055] [A018055.P16541392517070038886.a, A018055.P9376019683650192817.a] [A016138, A016138.P16394303589190341108.a]

end A018055

/-! ## A018055.P7561521227945720725

`2*A016281(n)-A016276(n)`
-/

namespace A018055.P7561521227945720725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016281 n - A016276 n

end

end A018055.P7561521227945720725

namespace A018055

/-- `2*A016281(n)-A016276(n)` -/
def P7561521227945720725.Spec : Prop :=
  ∀ n, P7561521227945720725.a n = A018055 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7561521227945720725.correct : P7561521227945720725.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018055, Nat.add_sub_cancel, A018055.P7561521227945720725.a, A018055.P9376019683650192817.a, A016276, A016276.P12987353142247608090.a, A016281, A016281.P8341315224939399382.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 141, -252] [1, -12, 41, -42] [1, -34, 446, -2888, 9729, -16254, 10584] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 66, -72] [1, -17, 91, -147] [1, -34, 446, -2888, 9729, -16254, 10584] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -12, 41, -42] [1, -22, 141, -252] [1, -34, 446, -2888, 9729, -16254, 10584] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A018055

/-!
# A018056: Expansion of g.f. 1/((1-3*x)*(1-8*x)*(1-9*x)).

The programs for A018056, the canonical program `A018056.P17713825640660678899` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018056 has offset 0).

The definition of A018056 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+123x^2-216x^3))` (program `A018056.P17713825640660678899`, by `A018056.P17713825640660678899.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A018056.P17713825640660678899

`ogf(1/(1-20x+123x^2-216x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018056

/-- `ogf(1/(1-20x+123x^2-216x^3))` -/
def P17713825640660678899.Spec : Prop :=
  ∀ n, P17713825640660678899.a n = A018056 n

theorem P17713825640660678899.correct : P17713825640660678899.Spec := by
  intro n
  simp only [A018056]

end A018056

/-! ## A018056.P10299247954942043490

`17*a(n-1)-72*a(n-2)+3^n` with `a(0)=1, a(1)=20`
-/

namespace A018056.P10299247954942043490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  17 * a (n - 1) - 72 * a (n - 2) + (3 ^ n : ℤ)

end

end A018056.P10299247954942043490

namespace A018056

/-- `17*a(n-1)-72*a(n-2)+3^n` -/
def P10299247954942043490.Spec : Prop :=
  ∀ n, P10299247954942043490.a n = A018056 n

/-- Found by the tactic `generating_function`. -/
theorem P10299247954942043490.correct : P10299247954942043490.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018056, Nat.add_sub_cancel, A018056.P10299247954942043490.a, A018056.P17713825640660678899.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018056

/-! ## A018056.P7813634362262387102

`A016142(n+1)-A016140(n+1)`
-/

namespace A018056.P7813634362262387102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016142 (n + 1) - A016140 (n + 1)

end

end A018056.P7813634362262387102

namespace A018056

/-- `A016142(n+1)-A016140(n+1)` -/
def P7813634362262387102.Spec : Prop :=
  ∀ n, P7813634362262387102.a n = A018056 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7813634362262387102.correct : P7813634362262387102.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018056, Nat.add_sub_cancel, A018056.P7813634362262387102.a, A018056.P17713825640660678899.a, A016140, A016140.P9756361888958634665.a, A016142, A016142.P2605436109561722732.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -20, 123, -216] [1] [1, -20, 123, -216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -12, 27] [1, -8] [1, -20, 123, -216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -11, 24] [1, -9] [1, -20, 123, -216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A018056

/-! ## A018056.P7247002558643052252

`(5*9^(n+2)-6*8^(n+2)+3^(n+2))/30`
-/

namespace A018056.P7247002558643052252
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 9 ^ (n + 2) : ℤ) - (6 * 8 ^ (n + 2) : ℤ) + (3 ^ (n + 2) : ℤ) : ℚ) / 30

end

end A018056.P7247002558643052252

namespace A018056

/-- `(5*9^(n+2)-6*8^(n+2)+3^(n+2))/30` -/
def P7247002558643052252.Spec : Prop :=
  ∀ n, P7247002558643052252.a n = (A018056 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7247002558643052252.correct : P7247002558643052252.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018056, Nat.add_sub_cancel, A018056.P7247002558643052252.a, A018056.P17713825640660678899.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018056

/-! ## A018056.P3614661690947804409

`A016142(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A018056.P3614661690947804409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016142 n + 8 * a (n - 1)

end

end A018056.P3614661690947804409

namespace A018056

/-- `A016142(n)+8*a(n-1)` -/
def P3614661690947804409.Spec : Prop :=
  ∀ n, P3614661690947804409.a n = A018056 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3614661690947804409.correct : P3614661690947804409.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018056] [A018056.P3614661690947804409.a, A018056.P17713825640660678899.a] [A016142, A016142.P2605436109561722732.a]

end A018056

/-! ## A018056.P10409892072400116018

`A016185(n+1)+3*a(n-1)` with `a(0)=1`
-/

namespace A018056.P10409892072400116018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016185 (n + 1) + 3 * a (n - 1)

end

end A018056.P10409892072400116018

namespace A018056

/-- `A016185(n+1)+3*a(n-1)` -/
def P10409892072400116018.Spec : Prop :=
  ∀ n, P10409892072400116018.a n = A018056 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10409892072400116018.correct : P10409892072400116018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018056] [A018056.P10409892072400116018.a, A018056.P17713825640660678899.a] [A016185, A016185.P15454333231645791196.a]

end A018056

/-! ## A018056.P13686603483170322047

`2*A017998(n)-A017997(n)`
-/

namespace A018056.P13686603483170322047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A017998 n - A017997 n

end

end A018056.P13686603483170322047

namespace A018056

/-- `2*A017998(n)-A017997(n)` -/
def P13686603483170322047.Spec : Prop :=
  ∀ n, P13686603483170322047.a n = A018056 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13686603483170322047.correct : P13686603483170322047.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018056, Nat.add_sub_cancel, A018056.P13686603483170322047.a, A018056.P17713825640660678899.a, A017997, A017997.P16156139347493132526.a, A017998, A017998.P16238274345467564117.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 123, -216] [1, -18, 101, -168] [1, -38, 584, -4618, 19671, -42480, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 111, -189] [1, -19, 112, -192] [1, -38, 584, -4618, 19671, -42480, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 101, -168] [1, -20, 123, -216] [1, -38, 584, -4618, 19671, -42480, 36288] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A018056

/-! ## A018056.P2841605062334640977

`2*A018069(n)-A018090(n)`
-/

namespace A018056.P2841605062334640977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A018069 n - A018090 n

end

end A018056.P2841605062334640977

namespace A018056

/-- `2*A018069(n)-A018090(n)` -/
def P2841605062334640977.Spec : Prop :=
  ∀ n, P2841605062334640977.a n = A018056 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2841605062334640977.correct : P2841605062334640977.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018056, Nat.add_sub_cancel, A018056.P2841605062334640977.a, A018056.P17713825640660678899.a, A018069, A018069.P13104928307275191755.a, A018090, A018090.P11496031157990514494.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 123, -216] [1, -21, 134, -240] [1, -41, 677, -5719, 25818, -58464, 51840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 147, -270] [1, -19, 112, -192] [1, -41, 677, -5719, 25818, -58464, 51840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 134, -240] [1, -20, 123, -216] [1, -41, 677, -5719, 25818, -58464, 51840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A018056

/-!
# A018057: Powers of fourth root of 5 rounded down.

The programs for A018057, the canonical program `A018057.P3909655468605073223` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018057 has offset 0).

The definition of A018057 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 573 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018057.P3909655468605073223

`floor(5^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018057

/-- `floor(5^(n/4))` -/
def P3909655468605073223.Spec : Prop :=
  ∀ n, P3909655468605073223.a n = A018057 n

theorem P3909655468605073223.correct : P3909655468605073223.Spec := by
  intro n
  simp only [A018057]

end A018057

/-! ## A018057.P17915371545576946955

`A018059(n)-A166486(n)`
-/

namespace A018057.P17915371545576946955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018059 n - A166486 n

end

end A018057.P17915371545576946955

namespace A018057

/-- `A018059(n)-A166486(n)` -/
def P17915371545576946955.Spec : Prop :=
  ∀ n, P17915371545576946955.a n = A018057 n

/-- Found by the tactic `unfold_references`. -/
theorem P17915371545576946955.correct : P17915371545576946955.Spec := by
  intro n
  simp only [A018057, Nat.add_sub_cancel, A018057.P17915371545576946955.a, A018057.P3909655468605073223.a, A018059, A018059.P17236117683466257866.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018057

/-! ## A018057.P8607252842130299868

`A018059(n)-Δ[A057353(n)]`
-/

namespace A018057.P8607252842130299868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018059 n - (f1 (n + 1) - f1 n)

end

end A018057.P8607252842130299868

namespace A018057

/-- `A018059(n)-Δ[A057353(n)]` -/
def P8607252842130299868.Spec : Prop :=
  ∀ n, P8607252842130299868.a n = A018057 n

end A018057

/-! ## A018057.P14871781342863838465

`A018059(n)-char[A043547(n+1)]`
-/

namespace A018057.P14871781342863838465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043547 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018059 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018057.P14871781342863838465

namespace A018057

/-- `A018059(n)-char[A043547(n+1)]` -/
def P14871781342863838465.Spec : Prop :=
  ∀ n, P14871781342863838465.a n = A018057 n

end A018057

/-! ## A018057.P17032130669883509054

`A018051(n)+A018059(n)-A018053(n)`
-/

namespace A018057.P17032130669883509054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018051 n + (A018059 n - A018053 n)

end

end A018057.P17032130669883509054

namespace A018057

/-- `A018051(n)+A018059(n)-A018053(n)` -/
def P17032130669883509054.Spec : Prop :=
  ∀ n, P17032130669883509054.a n = A018057 n

/-- Found by the tactic `unfold_references`. -/
theorem P17032130669883509054.correct : P17032130669883509054.Spec := by
  intro n
  simp only [A018057, Nat.add_sub_cancel, A018057.P17032130669883509054.a, A018057.P3909655468605073223.a, A018051, A018051.P9620246204428925504.a, A018053, A018053.P10874141411522457307.a, A018059, A018059.P17236117683466257866.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018057

/-! ## A018057.P16622629203543969205

`A018059(n)+A018060(n)-A018062(n)`
-/

namespace A018057.P16622629203543969205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018059 n + (A018060 n - A018062 n)

end

end A018057.P16622629203543969205

namespace A018057

/-- `A018059(n)+A018060(n)-A018062(n)` -/
def P16622629203543969205.Spec : Prop :=
  ∀ n, P16622629203543969205.a n = A018057 n

/-- Found by the tactic `unfold_references`. -/
theorem P16622629203543969205.correct : P16622629203543969205.Spec := by
  intro n
  simp only [A018057, Nat.add_sub_cancel, A018057.P16622629203543969205.a, A018057.P3909655468605073223.a, A018059, A018059.P17236117683466257866.a, A018060, A018060.P7176242607218543114.a, A018062, A018062.P8777464907617138448.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018057

/-! ## A018057.P6031793973215944328

`A018059(n)+A018063(n)-A018065(n)`
-/

namespace A018057.P6031793973215944328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018059 n + (A018063 n - A018065 n)

end

end A018057.P6031793973215944328

namespace A018057

/-- `A018059(n)+A018063(n)-A018065(n)` -/
def P6031793973215944328.Spec : Prop :=
  ∀ n, P6031793973215944328.a n = A018057 n

/-- Found by the tactic `unfold_references`. -/
theorem P6031793973215944328.correct : P6031793973215944328.Spec := by
  intro n
  simp only [A018057, Nat.add_sub_cancel, A018057.P6031793973215944328.a, A018057.P3909655468605073223.a, A018059, A018059.P17236117683466257866.a, A018063, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018057

/-! ## A018057.P15391705019598306677

`A018059(n)+A018066(n)-A018068(n)`
-/

namespace A018057.P15391705019598306677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018059 n + (A018066 n - A018068 n)

end

end A018057.P15391705019598306677

namespace A018057

/-- `A018059(n)+A018066(n)-A018068(n)` -/
def P15391705019598306677.Spec : Prop :=
  ∀ n, P15391705019598306677.a n = A018057 n

/-- Found by the tactic `unfold_references`. -/
theorem P15391705019598306677.correct : P15391705019598306677.Spec := by
  intro n
  simp only [A018057, Nat.add_sub_cancel, A018057.P15391705019598306677.a, A018057.P3909655468605073223.a, A018059, A018059.P17236117683466257866.a, A018066, A018066.P7812183996928124791.a, A018068, A018068.P1534183736500244742.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018057

/-! ## A018057.P8705221393801156422

`A018059(n)+A018075(n)-A018077(n)`
-/

namespace A018057.P8705221393801156422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018059 n + (A018075 n - A018077 n)

end

end A018057.P8705221393801156422

namespace A018057

/-- `A018059(n)+A018075(n)-A018077(n)` -/
def P8705221393801156422.Spec : Prop :=
  ∀ n, P8705221393801156422.a n = A018057 n

/-- Found by the tactic `unfold_references`. -/
theorem P8705221393801156422.correct : P8705221393801156422.Spec := by
  intro n
  simp only [A018057, Nat.add_sub_cancel, A018057.P8705221393801156422.a, A018057.P3909655468605073223.a, A018059, A018059.P17236117683466257866.a, A018075, A018075.P11047111669678635786.a, A018077, A018077.P10293243021085696785.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018057

/-!
# A018058: Powers of fourth root of 5 rounded to nearest integer.

The programs for A018058, the canonical program `A018058.P5996780747590626093` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018058 has offset 0).

The definition of A018058 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 573 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018058.P5996780747590626093

`round(5^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018058

/-- `round(5^(n/4))` -/
def P5996780747590626093.Spec : Prop :=
  ∀ n, P5996780747590626093.a n = A018058 n

theorem P5996780747590626093.correct : P5996780747590626093.Spec := by
  intro n
  simp only [A018058]

end A018058

/-! ## A018058.P13417205834797028427

`floor(sqrt(A018057(n)+A017919(n)))`
-/

namespace A018058.P13417205834797028427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A018057 n + A017919 n)

end

end A018058.P13417205834797028427

namespace A018058

/-- `floor(sqrt(A018057(n)+A017919(n)))` -/
def P13417205834797028427.Spec : Prop :=
  ∀ n, P13417205834797028427.a n = A018058 n

end A018058

/-! ## A018058.P8315863353334231986

`A000194(A017919(n))`
-/

namespace A018058.P8315863353334231986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A017919 n).toNat

end

end A018058.P8315863353334231986

namespace A018058

/-- `A000194(A017919(n))` -/
def P8315863353334231986.Spec : Prop :=
  ∀ n, P8315863353334231986.a n = A018058 n

end A018058

/-! ## A018058.P72162423557567978

`A227568(A024562(n))`
-/

namespace A018058.P72162423557567978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227568 (A024562 n).toNat

end

end A018058.P72162423557567978

namespace A018058

/-- `A227568(A024562(n))` -/
def P72162423557567978.Spec : Prop :=
  ∀ n, P72162423557567978.a n = A018058 n

end A018058

/-! ## A018058.P533799997667661681

`A259361(A215335(n+2))`
-/

namespace A018058.P533799997667661681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A215335 (n + 2)).toNat

end

end A018058.P533799997667661681

namespace A018058

/-- `A259361(A215335(n+2))` -/
def P533799997667661681.Spec : Prop :=
  ∀ n, P533799997667661681.a n = A018058 n

end A018058

/-!
# A018059: Powers of fourth root of 5 rounded up.

The programs for A018059, the canonical program `A018059.P17236117683466257866` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018059 has offset 0).

The definition of A018059 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 573 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018059.P15683115395285003840

`ceil(5^(n/4))`
-/

namespace A018059.P15683115395285003840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(5 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉

end

end A018059.P15683115395285003840

namespace A018059

/-- `ceil(5^(n/4))` -/
def P15683115395285003840.Spec : Prop :=
  ∀ n, P15683115395285003840.a n = A018059 n

end A018059

/-! ## A018059.P17236117683466257866

`A166486(n)+A018057(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018059

/-- `A166486(n)+A018057(n)` -/
def P17236117683466257866.Spec : Prop :=
  ∀ n, P17236117683466257866.a n = A018059 n

theorem P17236117683466257866.correct : P17236117683466257866.Spec := by
  intro n
  simp only [A018059]

end A018059

/-! ## A018059.P17399751057956628609

`A060576(A342410(n+1))+A018057(n)`
-/

namespace A018059.P17399751057956628609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 (A342410 (n + 1)).toNat + A018057 n

end

end A018059.P17399751057956628609

namespace A018059

/-- `A060576(A342410(n+1))+A018057(n)` -/
def P17399751057956628609.Spec : Prop :=
  ∀ n, P17399751057956628609.a n = A018059 n

end A018059

/-! ## A018059.P3507894916131712499

`A018057(n)+A018062(n)-A018060(n)`
-/

namespace A018059.P3507894916131712499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018057 n + (A018062 n - A018060 n)

end

end A018059.P3507894916131712499

namespace A018059

/-- `A018057(n)+A018062(n)-A018060(n)` -/
def P3507894916131712499.Spec : Prop :=
  ∀ n, P3507894916131712499.a n = A018059 n

/-- Found by the tactic `unfold_references`. -/
theorem P3507894916131712499.correct : P3507894916131712499.Spec := by
  intro n
  simp only [A018059, Nat.add_sub_cancel, A018059.P3507894916131712499.a, A018059.P17236117683466257866.a, A018057, A018057.P3909655468605073223.a, A018060, A018060.P7176242607218543114.a, A018062, A018062.P8777464907617138448.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018059

/-! ## A018059.P5781244988880077584

`A018057(n)+A018065(n)-A018063(n)`
-/

namespace A018059.P5781244988880077584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018057 n + (A018065 n - A018063 n)

end

end A018059.P5781244988880077584

namespace A018059

/-- `A018057(n)+A018065(n)-A018063(n)` -/
def P5781244988880077584.Spec : Prop :=
  ∀ n, P5781244988880077584.a n = A018059 n

/-- Found by the tactic `unfold_references`. -/
theorem P5781244988880077584.correct : P5781244988880077584.Spec := by
  intro n
  simp only [A018059, Nat.add_sub_cancel, A018059.P5781244988880077584.a, A018059.P17236117683466257866.a, A018057, A018057.P3909655468605073223.a, A018063, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018059

/-! ## A018059.P1705183899777498585

`A018057(n)+A018068(n)-A018066(n)`
-/

namespace A018059.P1705183899777498585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018057 n + (A018068 n - A018066 n)

end

end A018059.P1705183899777498585

namespace A018059

/-- `A018057(n)+A018068(n)-A018066(n)` -/
def P1705183899777498585.Spec : Prop :=
  ∀ n, P1705183899777498585.a n = A018059 n

/-- Found by the tactic `unfold_references`. -/
theorem P1705183899777498585.correct : P1705183899777498585.Spec := by
  intro n
  simp only [A018059, Nat.add_sub_cancel, A018059.P1705183899777498585.a, A018059.P17236117683466257866.a, A018057, A018057.P3909655468605073223.a, A018066, A018066.P7812183996928124791.a, A018068, A018068.P1534183736500244742.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018059

/-! ## A018059.P1269633801953641268

`floor(sqrt(sqrt(A024049(n))))+1`
-/

namespace A018059.P1269633801953641268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A024049 n : ℝ))⌋ + 1

end

end A018059.P1269633801953641268

namespace A018059

/-- `floor(sqrt(sqrt(A024049(n))))+1` -/
def P1269633801953641268.Spec : Prop :=
  ∀ n, P1269633801953641268.a n = A018059 n

end A018059

/-! ## A018059.P8425644192044528039

`A018057(n)+A000007(A035444(n))`
-/

namespace A018059.P8425644192044528039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018057 n + A000007 (A035444 n).toNat

end

end A018059.P8425644192044528039

namespace A018059

/-- `A018057(n)+A000007(A035444(n))` -/
def P8425644192044528039.Spec : Prop :=
  ∀ n, P8425644192044528039.a n = A018059 n

end A018059

/-!
# A018060: Powers of fourth root of 6 rounded down.

The programs for A018060, the canonical program `A018060.P7176242607218543114` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018060 has offset 0).

The definition of A018060 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 515 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018060.P7176242607218543114

`floor(6^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018060

/-- `floor(6^(n/4))` -/
def P7176242607218543114.Spec : Prop :=
  ∀ n, P7176242607218543114.a n = A018060 n

theorem P7176242607218543114.correct : P7176242607218543114.Spec := by
  intro n
  simp only [A018060]

end A018060

/-! ## A018060.P14279164641130237928

`A018062(n)-A166486(n)`
-/

namespace A018060.P14279164641130237928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018062 n - A166486 n

end

end A018060.P14279164641130237928

namespace A018060

/-- `A018062(n)-A166486(n)` -/
def P14279164641130237928.Spec : Prop :=
  ∀ n, P14279164641130237928.a n = A018060 n

/-- Found by the tactic `unfold_references`. -/
theorem P14279164641130237928.correct : P14279164641130237928.Spec := by
  intro n
  simp only [A018060, Nat.add_sub_cancel, A018060.P14279164641130237928.a, A018060.P7176242607218543114.a, A018062, A018062.P8777464907617138448.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018060

/-! ## A018060.P7508473790739297049

`A018062(n)-Δ[A057353(n)]`
-/

namespace A018060.P7508473790739297049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018062 n - (f1 (n + 1) - f1 n)

end

end A018060.P7508473790739297049

namespace A018060

/-- `A018062(n)-Δ[A057353(n)]` -/
def P7508473790739297049.Spec : Prop :=
  ∀ n, P7508473790739297049.a n = A018060 n

end A018060

/-! ## A018060.P9763002890812112551

`A018057(n)+A018062(n)-A018059(n)`
-/

namespace A018060.P9763002890812112551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018057 n + (A018062 n - A018059 n)

end

end A018060.P9763002890812112551

namespace A018060

/-- `A018057(n)+A018062(n)-A018059(n)` -/
def P9763002890812112551.Spec : Prop :=
  ∀ n, P9763002890812112551.a n = A018060 n

/-- Found by the tactic `unfold_references`. -/
theorem P9763002890812112551.correct : P9763002890812112551.Spec := by
  intro n
  simp only [A018060, Nat.add_sub_cancel, A018060.P9763002890812112551.a, A018060.P7176242607218543114.a, A018057, A018057.P3909655468605073223.a, A018059, A018059.P17236117683466257866.a, A018062, A018062.P8777464907617138448.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018060

/-! ## A018060.P5155998695809073064

`A018062(n)+A018066(n)-A018068(n)`
-/

namespace A018060.P5155998695809073064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018062 n + (A018066 n - A018068 n)

end

end A018060.P5155998695809073064

namespace A018060

/-- `A018062(n)+A018066(n)-A018068(n)` -/
def P5155998695809073064.Spec : Prop :=
  ∀ n, P5155998695809073064.a n = A018060 n

/-- Found by the tactic `unfold_references`. -/
theorem P5155998695809073064.correct : P5155998695809073064.Spec := by
  intro n
  simp only [A018060, Nat.add_sub_cancel, A018060.P5155998695809073064.a, A018060.P7176242607218543114.a, A018062, A018062.P8777464907617138448.a, A018066, A018066.P7812183996928124791.a, A018068, A018068.P1534183736500244742.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018060

/-! ## A018060.P13151369633012473255

`ceil(sqrt(sqrt(A026549(2*n))+1))-1`
-/

namespace A018060.P13151369633012473255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Real.sqrt (A026549 (2 * n) : ℝ) + 1)⌉ - 1

end

end A018060.P13151369633012473255

namespace A018060

/-- `ceil(sqrt(sqrt(A026549(2*n))+1))-1` -/
def P13151369633012473255.Spec : Prop :=
  ∀ n, P13151369633012473255.a n = A018060 n

end A018060

/-!
# A018061: Powers of fourth root of 6 rounded to nearest integer.

The programs for A018061, the canonical program `A018061.P6372660784948082056` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018061 has offset 0).

The definition of A018061 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 515 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018061.P6372660784948082056

`round(6^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018061

/-- `round(6^(n/4))` -/
def P6372660784948082056.Spec : Prop :=
  ∀ n, P6372660784948082056.a n = A018061 n

theorem P6372660784948082056.correct : P6372660784948082056.Spec := by
  intro n
  simp only [A018061]

end A018061

/-! ## A018061.P3845262110596847282

`ceil(A017924(n)/A018062(n))`
-/

namespace A018061.P3845262110596847282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A017924 n : ℚ) / (A018062 n : ℚ)⌉

end

end A018061.P3845262110596847282

namespace A018061

/-- `ceil(A017924(n)/A018062(n))` -/
def P3845262110596847282.Spec : Prop :=
  ∀ n, P3845262110596847282.a n = A018061 n

end A018061

/-! ## A018061.P5451173730614318500

`ceil(A018062(2*n)/A018062(n))`
-/

namespace A018061.P5451173730614318500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018062 (2 * n) : ℚ) / (A018062 n : ℚ)⌉

end

end A018061.P5451173730614318500

namespace A018061

/-- `ceil(A018062(2*n)/A018062(n))` -/
def P5451173730614318500.Spec : Prop :=
  ∀ n, P5451173730614318500.a n = A018061 n

end A018061

/-! ## A018061.P5019359147130591681

`A276581(A000646(n))`
-/

namespace A018061.P5019359147130591681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276581 (A000646 n).toNat

end

end A018061.P5019359147130591681

namespace A018061

/-- `A276581(A000646(n))` -/
def P5019359147130591681.Spec : Prop :=
  ∀ n, P5019359147130591681.a n = A018061 n

end A018061

/-! ## A018061.P10427410890007651912

`A055086(A383497(n))`
-/

namespace A018061.P10427410890007651912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A383497 n).toNat

end

end A018061.P10427410890007651912

namespace A018061

/-- `A055086(A383497(n))` -/
def P10427410890007651912.Spec : Prop :=
  ∀ n, P10427410890007651912.a n = A018061 n

end A018061

/-!
# A018062: Powers of fourth root of 6 rounded up.

The programs for A018062, the canonical program `A018062.P8777464907617138448` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018062 has offset 0).

The definition of A018062 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 515 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018062.P10870387588998251921

`ceil(6^(n/4))`
-/

namespace A018062.P10870387588998251921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(6 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉

end

end A018062.P10870387588998251921

namespace A018062

/-- `ceil(6^(n/4))` -/
def P10870387588998251921.Spec : Prop :=
  ∀ n, P10870387588998251921.a n = A018062 n

end A018062

/-! ## A018062.P8777464907617138448

`A166486(n)+A018060(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018062

/-- `A166486(n)+A018060(n)` -/
def P8777464907617138448.Spec : Prop :=
  ∀ n, P8777464907617138448.a n = A018062 n

theorem P8777464907617138448.correct : P8777464907617138448.Spec := by
  intro n
  simp only [A018062]

end A018062

/-! ## A018062.P5572171786411046765

`A018060(n)+Δ[A057353(n)]`
-/

namespace A018062.P5572171786411046765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018060 n + (f1 (n + 1) - f1 n)

end

end A018062.P5572171786411046765

namespace A018062

/-- `A018060(n)+Δ[A057353(n)]` -/
def P5572171786411046765.Spec : Prop :=
  ∀ n, P5572171786411046765.a n = A018062 n

end A018062

/-! ## A018062.P17809169590249884341

`A018060(n)+A147685(n)%2`
-/

namespace A018062.P17809169590249884341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018060 n + Int.tmod (A147685 n) 2

end

end A018062.P17809169590249884341

namespace A018062

/-- `A018060(n)+A147685(n)%2` -/
def P17809169590249884341.Spec : Prop :=
  ∀ n, P17809169590249884341.a n = A018062 n

end A018062

/-! ## A018062.P12828908757952738540

`A018060(n)+A000035(A195140(n))`
-/

namespace A018062.P12828908757952738540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018060 n + A000035 (A195140 n).toNat

end

end A018062.P12828908757952738540

namespace A018062

/-- `A018060(n)+A000035(A195140(n))` -/
def P12828908757952738540.Spec : Prop :=
  ∀ n, P12828908757952738540.a n = A018062 n

end A018062

/-! ## A018062.P15519392085977099047

`A018060(n)+A000035(A047485(n+1))`
-/

namespace A018062.P15519392085977099047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018060 n + A000035 (A047485 (n + 1)).toNat

end

end A018062.P15519392085977099047

namespace A018062

/-- `A018060(n)+A000035(A047485(n+1))` -/
def P15519392085977099047.Spec : Prop :=
  ∀ n, P15519392085977099047.a n = A018062 n

end A018062

/-! ## A018062.P8806929275781330987

`A018053(n)+A018060(n)-A018051(n)`
-/

namespace A018062.P8806929275781330987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018053 n + (A018060 n - A018051 n)

end

end A018062.P8806929275781330987

namespace A018062

/-- `A018053(n)+A018060(n)-A018051(n)` -/
def P8806929275781330987.Spec : Prop :=
  ∀ n, P8806929275781330987.a n = A018062 n

/-- Found by the tactic `unfold_references`. -/
theorem P8806929275781330987.correct : P8806929275781330987.Spec := by
  intro n
  simp only [A018062, Nat.add_sub_cancel, A018062.P8806929275781330987.a, A018062.P8777464907617138448.a, A018051, A018051.P9620246204428925504.a, A018053, A018053.P10874141411522457307.a, A018060, A018060.P7176242607218543114.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018062

/-! ## A018062.P5336030397172543688

`A018059(n)+A018060(n)-A018057(n)`
-/

namespace A018062.P5336030397172543688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018059 n + (A018060 n - A018057 n)

end

end A018062.P5336030397172543688

namespace A018062

/-- `A018059(n)+A018060(n)-A018057(n)` -/
def P5336030397172543688.Spec : Prop :=
  ∀ n, P5336030397172543688.a n = A018062 n

/-- Found by the tactic `unfold_references`. -/
theorem P5336030397172543688.correct : P5336030397172543688.Spec := by
  intro n
  simp only [A018062, Nat.add_sub_cancel, A018062.P5336030397172543688.a, A018062.P8777464907617138448.a, A018057, A018057.P3909655468605073223.a, A018059, A018059.P17236117683466257866.a, A018060, A018060.P7176242607218543114.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018062

/-! ## A018062.P292287796718906426

`A018060(n)+A018068(n)-A018066(n)`
-/

namespace A018062.P292287796718906426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018060 n + (A018068 n - A018066 n)

end

end A018062.P292287796718906426

namespace A018062

/-- `A018060(n)+A018068(n)-A018066(n)` -/
def P292287796718906426.Spec : Prop :=
  ∀ n, P292287796718906426.a n = A018062 n

/-- Found by the tactic `unfold_references`. -/
theorem P292287796718906426.correct : P292287796718906426.Spec := by
  intro n
  simp only [A018062, Nat.add_sub_cancel, A018062.P292287796718906426.a, A018062.P8777464907617138448.a, A018060, A018060.P7176242607218543114.a, A018066, A018066.P7812183996928124791.a, A018068, A018068.P1534183736500244742.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018062

/-! ## A018062.P1337251908801721462

`A018060(n)+A000035(A147685(n))`
-/

namespace A018062.P1337251908801721462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018060 n + A000035 (A147685 n).toNat

end

end A018062.P1337251908801721462

namespace A018062

/-- `A018060(n)+A000035(A147685(n))` -/
def P1337251908801721462.Spec : Prop :=
  ∀ n, P1337251908801721462.a n = A018062 n

end A018062

/-!
# A018063: Powers of fourth root of 7 rounded down.

The programs for A018063, the canonical program `A018063.P10331666004157670674` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018063 has offset 0).

The definition of A018063 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018063.P10331666004157670674

`floor(7^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018063

/-- `floor(7^(n/4))` -/
def P10331666004157670674.Spec : Prop :=
  ∀ n, P10331666004157670674.a n = A018063 n

theorem P10331666004157670674.correct : P10331666004157670674.Spec := by
  intro n
  simp only [A018063]

end A018063

/-! ## A018063.P2559960399489392189

`A018065(n)-A166486(n)`
-/

namespace A018063.P2559960399489392189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018065 n - A166486 n

end

end A018063.P2559960399489392189

namespace A018063

/-- `A018065(n)-A166486(n)` -/
def P2559960399489392189.Spec : Prop :=
  ∀ n, P2559960399489392189.a n = A018063 n

/-- Found by the tactic `unfold_references`. -/
theorem P2559960399489392189.correct : P2559960399489392189.Spec := by
  intro n
  simp only [A018063, Nat.add_sub_cancel, A018063.P2559960399489392189.a, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018063

/-! ## A018063.P8327011092706507717

`A018065(n)-char[A098180(n)]`
-/

namespace A018063.P8327011092706507717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098180 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018065 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018063.P8327011092706507717

namespace A018063

/-- `A018065(n)-char[A098180(n)]` -/
def P8327011092706507717.Spec : Prop :=
  ∀ n, P8327011092706507717.a n = A018063 n

end A018063

/-! ## A018063.P15347056672964302395

`A018057(n)+A018065(n)-A018059(n)`
-/

namespace A018063.P15347056672964302395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018057 n + (A018065 n - A018059 n)

end

end A018063.P15347056672964302395

namespace A018063

/-- `A018057(n)+A018065(n)-A018059(n)` -/
def P15347056672964302395.Spec : Prop :=
  ∀ n, P15347056672964302395.a n = A018063 n

/-- Found by the tactic `unfold_references`. -/
theorem P15347056672964302395.correct : P15347056672964302395.Spec := by
  intro n
  simp only [A018063, Nat.add_sub_cancel, A018063.P15347056672964302395.a, A018063.P10331666004157670674.a, A018057, A018057.P3909655468605073223.a, A018059, A018059.P17236117683466257866.a, A018065, A018065.P10127883038866742777.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018063

/-! ## A018063.P16841648173857993317

`A018065(n)+A018066(n)-A018068(n)`
-/

namespace A018063.P16841648173857993317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018065 n + (A018066 n - A018068 n)

end

end A018063.P16841648173857993317

namespace A018063

/-- `A018065(n)+A018066(n)-A018068(n)` -/
def P16841648173857993317.Spec : Prop :=
  ∀ n, P16841648173857993317.a n = A018063 n

/-- Found by the tactic `unfold_references`. -/
theorem P16841648173857993317.correct : P16841648173857993317.Spec := by
  intro n
  simp only [A018063, Nat.add_sub_cancel, A018063.P16841648173857993317.a, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A018066, A018066.P7812183996928124791.a, A018068, A018068.P1534183736500244742.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018063

/-! ## A018063.P351204205317647608

`A018065(n)+A018075(n)-A018077(n)`
-/

namespace A018063.P351204205317647608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018065 n + (A018075 n - A018077 n)

end

end A018063.P351204205317647608

namespace A018063

/-- `A018065(n)+A018075(n)-A018077(n)` -/
def P351204205317647608.Spec : Prop :=
  ∀ n, P351204205317647608.a n = A018063 n

/-- Found by the tactic `unfold_references`. -/
theorem P351204205317647608.correct : P351204205317647608.Spec := by
  intro n
  simp only [A018063, Nat.add_sub_cancel, A018063.P351204205317647608.a, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A018075, A018075.P11047111669678635786.a, A018077, A018077.P10293243021085696785.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018063

/-!
# A018064: Powers of fourth root of 7 rounded to nearest integer.

The programs for A018064, the canonical program `A018064.P4767528338658594735` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018064 has offset 0).

The definition of A018064 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018064.P4767528338658594735

`round(7^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018064

/-- `round(7^(n/4))` -/
def P4767528338658594735.Spec : Prop :=
  ∀ n, P4767528338658594735.a n = A018064 n

theorem P4767528338658594735.correct : P4767528338658594735.Spec := by
  intro n
  simp only [A018064]

end A018064

/-! ## A018064.P15414747335778869267

`floor(A017925(n)/A018063(n))`
-/

namespace A018064.P15414747335778869267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A017925 n : ℚ) / (A018063 n : ℚ)⌋

end

end A018064.P15414747335778869267

namespace A018064

/-- `floor(A017925(n)/A018063(n))` -/
def P15414747335778869267.Spec : Prop :=
  ∀ n, P15414747335778869267.a n = A018064 n

end A018064

/-! ## A018064.P17375339912143152949

`floor(sqrt(A018063(n)+A017927(n)))`
-/

namespace A018064.P17375339912143152949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A018063 n + A017927 n)

end

end A018064.P17375339912143152949

namespace A018064

/-- `floor(sqrt(A018063(n)+A017927(n)))` -/
def P17375339912143152949.Spec : Prop :=
  ∀ n, P17375339912143152949.a n = A018064 n

end A018064

/-! ## A018064.P14986311249126948666

`floor(sqrt(A018065(n)+A017927(n)))`
-/

namespace A018064.P14986311249126948666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A018065 n + A017927 n)

end

end A018064.P14986311249126948666

namespace A018064

/-- `floor(sqrt(A018065(n)+A017927(n)))` -/
def P14986311249126948666.Spec : Prop :=
  ∀ n, P14986311249126948666.a n = A018064 n

end A018064

/-! ## A018064.P7504056156783152416

`floor(A018063(2*n)/A018063(n))`
-/

namespace A018064.P7504056156783152416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018063 (2 * n) : ℚ) / (A018063 n : ℚ)⌋

end

end A018064.P7504056156783152416

namespace A018064

/-- `floor(A018063(2*n)/A018063(n))` -/
def P7504056156783152416.Spec : Prop :=
  ∀ n, P7504056156783152416.a n = A018064 n

end A018064

/-!
# A018065: Powers of fourth root of 7 rounded up.

The programs for A018065, the canonical program `A018065.P10127883038866742777` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018065 has offset 0).

The definition of A018065 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 474 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018065.P48969371552209449

`ceil(7^(n/4))`
-/

namespace A018065.P48969371552209449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(7 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉

end

end A018065.P48969371552209449

namespace A018065

/-- `ceil(7^(n/4))` -/
def P48969371552209449.Spec : Prop :=
  ∀ n, P48969371552209449.a n = A018065 n

end A018065

/-! ## A018065.P10127883038866742777

`A166486(n)+A018063(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018065

/-- `A166486(n)+A018063(n)` -/
def P10127883038866742777.Spec : Prop :=
  ∀ n, P10127883038866742777.a n = A018065 n

theorem P10127883038866742777.correct : P10127883038866742777.Spec := by
  intro n
  simp only [A018065]

end A018065

/-! ## A018065.P18024923789175652900

`A018063(n)+Δ[A057353(n)]`
-/

namespace A018065.P18024923789175652900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018063 n + (f1 (n + 1) - f1 n)

end

end A018065.P18024923789175652900

namespace A018065

/-- `A018063(n)+Δ[A057353(n)]` -/
def P18024923789175652900.Spec : Prop :=
  ∀ n, P18024923789175652900.a n = A018065 n

end A018065

/-! ## A018065.P18071989294804740251

`A018063(n)+char[A065883(n+1)]`
-/

namespace A018065.P18071989294804740251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065883 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018063 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018065.P18071989294804740251

namespace A018065

/-- `A018063(n)+char[A065883(n+1)]` -/
def P18071989294804740251.Spec : Prop :=
  ∀ n, P18071989294804740251.a n = A018065 n

end A018065

/-! ## A018065.P15691549484996745054

`A018062(n)+A018063(n)-A018060(n)`
-/

namespace A018065.P15691549484996745054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018062 n + (A018063 n - A018060 n)

end

end A018065.P15691549484996745054

namespace A018065

/-- `A018062(n)+A018063(n)-A018060(n)` -/
def P15691549484996745054.Spec : Prop :=
  ∀ n, P15691549484996745054.a n = A018065 n

/-- Found by the tactic `unfold_references`. -/
theorem P15691549484996745054.correct : P15691549484996745054.Spec := by
  intro n
  simp only [A018065, Nat.add_sub_cancel, A018065.P15691549484996745054.a, A018065.P10127883038866742777.a, A018060, A018060.P7176242607218543114.a, A018062, A018062.P8777464907617138448.a, A018063, A018063.P10331666004157670674.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018065

/-! ## A018065.P6286823948776783383

`A018063(n)+A018068(n)-A018066(n)`
-/

namespace A018065.P6286823948776783383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018063 n + (A018068 n - A018066 n)

end

end A018065.P6286823948776783383

namespace A018065

/-- `A018063(n)+A018068(n)-A018066(n)` -/
def P6286823948776783383.Spec : Prop :=
  ∀ n, P6286823948776783383.a n = A018065 n

/-- Found by the tactic `unfold_references`. -/
theorem P6286823948776783383.correct : P6286823948776783383.Spec := by
  intro n
  simp only [A018065, Nat.add_sub_cancel, A018065.P6286823948776783383.a, A018065.P10127883038866742777.a, A018063, A018063.P10331666004157670674.a, A018066, A018066.P7812183996928124791.a, A018068, A018068.P1534183736500244742.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018065

/-! ## A018065.P6663088982049289573

`round(sqrt(A018064(n)+A017926(n)))`
-/

namespace A018065.P6663088982049289573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A018064 n + A017926 n : ℝ))

end

end A018065.P6663088982049289573

namespace A018065

/-- `round(sqrt(A018064(n)+A017926(n)))` -/
def P6663088982049289573.Spec : Prop :=
  ∀ n, P6663088982049289573.a n = A018065 n

end A018065

/-!
# A018066: Powers of fourth root of 8 rounded down.

The programs for A018066, the canonical program `A018066.P7812183996928124791` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018066 has offset 0).

The definition of A018066 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 443 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018066.P5882686181016213537

`floor(8^(n/4))`
-/

namespace A018066.P5882686181016213537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(8 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌋

end

end A018066.P5882686181016213537

namespace A018066

/-- `floor(8^(n/4))` -/
def P5882686181016213537.Spec : Prop :=
  ∀ n, P5882686181016213537.a n = A018066 n

end A018066

/-! ## A018066.P11851562319237886063

`A018048(3*n)`
-/

namespace A018066.P11851562319237886063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018048 (3 * n)

end

end A018066.P11851562319237886063

namespace A018066

/-- `A018048(3*n)` -/
def P11851562319237886063.Spec : Prop :=
  ∀ n, P11851562319237886063.a n = A018066 n

end A018066

/-! ## A018066.P7812183996928124791

`A018068(n)-A166486(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018066

/-- `A018068(n)-A166486(n)` -/
def P7812183996928124791.Spec : Prop :=
  ∀ n, P7812183996928124791.a n = A018066 n

theorem P7812183996928124791.correct : P7812183996928124791.Spec := by
  intro n
  simp only [A018066]

end A018066

/-! ## A018066.P9685390118211333489

`A018068(n)-and(1, A004188(n))`
-/

namespace A018066.P9685390118211333489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018068 n - Int.land 1 (A004188 n)

end

end A018066.P9685390118211333489

namespace A018066

/-- `A018068(n)-and(1, A004188(n))` -/
def P9685390118211333489.Spec : Prop :=
  ∀ n, P9685390118211333489.a n = A018066 n

end A018066

/-! ## A018066.P15916940940562630161

`A018057(n)+A018068(n)-A018059(n)`
-/

namespace A018066.P15916940940562630161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018057 n + (A018068 n - A018059 n)

end

end A018066.P15916940940562630161

namespace A018066

/-- `A018057(n)+A018068(n)-A018059(n)` -/
def P15916940940562630161.Spec : Prop :=
  ∀ n, P15916940940562630161.a n = A018066 n

/-- Found by the tactic `unfold_references`. -/
theorem P15916940940562630161.correct : P15916940940562630161.Spec := by
  intro n
  simp only [A018066, Nat.add_sub_cancel, A018066.P15916940940562630161.a, A018066.P7812183996928124791.a, A018057, A018057.P3909655468605073223.a, A018059, A018059.P17236117683466257866.a, A018068, A018068.P1534183736500244742.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018066

/-! ## A018066.P13986484145607117736

`A018060(n)+A018068(n)-A018062(n)`
-/

namespace A018066.P13986484145607117736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018060 n + (A018068 n - A018062 n)

end

end A018066.P13986484145607117736

namespace A018066

/-- `A018060(n)+A018068(n)-A018062(n)` -/
def P13986484145607117736.Spec : Prop :=
  ∀ n, P13986484145607117736.a n = A018066 n

/-- Found by the tactic `unfold_references`. -/
theorem P13986484145607117736.correct : P13986484145607117736.Spec := by
  intro n
  simp only [A018066, Nat.add_sub_cancel, A018066.P13986484145607117736.a, A018066.P7812183996928124791.a, A018060, A018060.P7176242607218543114.a, A018062, A018062.P8777464907617138448.a, A018068, A018068.P1534183736500244742.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018066

/-! ## A018066.P8630839577486590621

`A018063(n)+A018068(n)-A018065(n)`
-/

namespace A018066.P8630839577486590621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018063 n + (A018068 n - A018065 n)

end

end A018066.P8630839577486590621

namespace A018066

/-- `A018063(n)+A018068(n)-A018065(n)` -/
def P8630839577486590621.Spec : Prop :=
  ∀ n, P8630839577486590621.a n = A018066 n

/-- Found by the tactic `unfold_references`. -/
theorem P8630839577486590621.correct : P8630839577486590621.Spec := by
  intro n
  simp only [A018066, Nat.add_sub_cancel, A018066.P8630839577486590621.a, A018066.P7812183996928124791.a, A018063, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A018068, A018068.P1534183736500244742.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018066

/-! ## A018066.P17705954535703289653

`A018068(n)+A018072(n)-A018074(n)`
-/

namespace A018066.P17705954535703289653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018068 n + (A018072 n - A018074 n)

end

end A018066.P17705954535703289653

namespace A018066

/-- `A018068(n)+A018072(n)-A018074(n)` -/
def P17705954535703289653.Spec : Prop :=
  ∀ n, P17705954535703289653.a n = A018066 n

/-- Found by the tactic `unfold_references`. -/
theorem P17705954535703289653.correct : P17705954535703289653.Spec := by
  intro n
  simp only [A018066, Nat.add_sub_cancel, A018066.P17705954535703289653.a, A018066.P7812183996928124791.a, A018068, A018068.P1534183736500244742.a, A018072, A018072.P17045503792565000917.a, A018074, A018074.P3627246100912372173.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018066

/-!
# A018067: Powers of fourth root of 8 rounded to nearest integer.

The programs for A018067, the canonical program `A018067.P17008007606671554914` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018067 has offset 0).

The definition of A018067 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 443 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018067.P17008007606671554914

`round(8^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018067

/-- `round(8^(n/4))` -/
def P17008007606671554914.Spec : Prop :=
  ∀ n, P17008007606671554914.a n = A018067 n

theorem P17008007606671554914.correct : P17008007606671554914.Spec := by
  intro n
  simp only [A018067]

end A018067

/-! ## A018067.P15034318261906673010

`A018049(3*n)`
-/

namespace A018067.P15034318261906673010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018049 (3 * n)

end

end A018067.P15034318261906673010

namespace A018067

/-- `A018049(3*n)` -/
def P15034318261906673010.Spec : Prop :=
  ∀ n, P15034318261906673010.a n = A018067 n

end A018067

/-! ## A018067.P12325876776416335146

`record[A018049(A080512(1+n))]`
-/

namespace A018067.P12325876776416335146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018049 (A080512 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018067.P12325876776416335146

namespace A018067

/-- `record[A018049(A080512(1+n))]` -/
def P12325876776416335146.Spec : Prop :=
  ∀ n, P12325876776416335146.a n = A018067 n

end A018067

/-! ## A018067.P6929257255490427020

`A062108(A056766(n+1))`
-/

namespace A018067.P6929257255490427020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062108 (A056766 (n + 1)).toNat

end

end A018067.P6929257255490427020

namespace A018067

/-- `A062108(A056766(n+1))` -/
def P6929257255490427020.Spec : Prop :=
  ∀ n, P6929257255490427020.a n = A018067 n

end A018067

/-! ## A018067.P12550576319920032082

`A172471(A355040(n+1))`
-/

namespace A018067.P12550576319920032082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A355040 (n + 1)).toNat

end

end A018067.P12550576319920032082

namespace A018067

/-- `A172471(A355040(n+1))` -/
def P12550576319920032082.Spec : Prop :=
  ∀ n, P12550576319920032082.a n = A018067 n

end A018067

/-!
# A018068: Powers of fourth root of 8 rounded up.

The programs for A018068, the canonical program `A018068.P1534183736500244742` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018068 has offset 0).

The definition of A018068 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A018068.P1534183736500244742

`ceil(8^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018068

/-- `ceil(8^(n/4))` -/
def P1534183736500244742.Spec : Prop :=
  ∀ n, P1534183736500244742.a n = A018068 n

theorem P1534183736500244742.correct : P1534183736500244742.Spec := by
  intro n
  simp only [A018068]

end A018068

/-! ## A018068.P3297653010484868189

`A018050(3*n)`
-/

namespace A018068.P3297653010484868189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018050 (3 * n)

end

end A018068.P3297653010484868189

namespace A018068

/-- `A018050(3*n)` -/
def P3297653010484868189.Spec : Prop :=
  ∀ n, P3297653010484868189.a n = A018068 n

end A018068

/-! ## A018068.P5258706801444134129

`A166486(n)+A018066(n)`
-/

namespace A018068.P5258706801444134129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166486 n + A018066 n

end

end A018068.P5258706801444134129

namespace A018068

/-- `A166486(n)+A018066(n)` -/
def P5258706801444134129.Spec : Prop :=
  ∀ n, P5258706801444134129.a n = A018068 n

/-- Found by the tactic `unfold_references`. -/
theorem P5258706801444134129.correct : P5258706801444134129.Spec := by
  intro n
  simp only [A018068, Nat.add_sub_cancel, A018068.P5258706801444134129.a, A018068.P1534183736500244742.a, A018066, A018066.P7812183996928124791.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018068

/-! ## A018068.P14542308861114330099

`A018048(3*n)+A075553(n)²`
-/

namespace A018068.P14542308861114330099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018048 (3 * n) + A075553 n ^ 2

end

end A018068.P14542308861114330099

namespace A018068

/-- `A018048(3*n)+A075553(n)²` -/
def P14542308861114330099.Spec : Prop :=
  ∀ n, P14542308861114330099.a n = A018068 n

end A018068

/-! ## A018068.P6839814488151715002

`A018066(n)+A000035(A342698(n))`
-/

namespace A018068.P6839814488151715002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018066 n + A000035 (A342698 n).toNat

end

end A018068.P6839814488151715002

namespace A018068

/-- `A018066(n)+A000035(A342698(n))` -/
def P6839814488151715002.Spec : Prop :=
  ∀ n, P6839814488151715002.a n = A018068 n

end A018068

/-! ## A018068.P1193220817954833800

`A018059(n)+A018066(n)-A018057(n)`
-/

namespace A018068.P1193220817954833800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018059 n + (A018066 n - A018057 n)

end

end A018068.P1193220817954833800

namespace A018068

/-- `A018059(n)+A018066(n)-A018057(n)` -/
def P1193220817954833800.Spec : Prop :=
  ∀ n, P1193220817954833800.a n = A018068 n

/-- Found by the tactic `unfold_references`. -/
theorem P1193220817954833800.correct : P1193220817954833800.Spec := by
  intro n
  simp only [A018068, Nat.add_sub_cancel, A018068.P1193220817954833800.a, A018068.P1534183736500244742.a, A018057, A018057.P3909655468605073223.a, A018059, A018059.P17236117683466257866.a, A018066, A018066.P7812183996928124791.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018068

/-! ## A018068.P1878673279572241315

`A018065(n)+A018066(n)-A018063(n)`
-/

namespace A018068.P1878673279572241315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018065 n + (A018066 n - A018063 n)

end

end A018068.P1878673279572241315

namespace A018068

/-- `A018065(n)+A018066(n)-A018063(n)` -/
def P1878673279572241315.Spec : Prop :=
  ∀ n, P1878673279572241315.a n = A018068 n

/-- Found by the tactic `unfold_references`. -/
theorem P1878673279572241315.correct : P1878673279572241315.Spec := by
  intro n
  simp only [A018068, Nat.add_sub_cancel, A018068.P1878673279572241315.a, A018068.P1534183736500244742.a, A018063, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A018066, A018066.P7812183996928124791.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018068

/-!
# A018069: Expansion of 1/((1-3*x)*(1-8*x)*(1-10*x)).

The programs for A018069, the canonical program `A018069.P13104928307275191755` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018069 has offset 0).

The definition of A018069 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+134x^2-240x^3))` (program `A018069.P13104928307275191755`, by `A018069.P13104928307275191755.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A018069.P13104928307275191755

`ogf(1/(1-21x+134x^2-240x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018069

/-- `ogf(1/(1-21x+134x^2-240x^3))` -/
def P13104928307275191755.Spec : Prop :=
  ∀ n, P13104928307275191755.a n = A018069 n

theorem P13104928307275191755.correct : P13104928307275191755.Spec := by
  intro n
  simp only [A018069]

end A018069

/-! ## A018069.P7359042238384290821

`18*a(n-1)-80*a(n-2)+3^n` with `a(0)=1, a(1)=21`
-/

namespace A018069.P7359042238384290821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21] fun n a =>
  18 * a (n - 1) - 80 * a (n - 2) + (3 ^ n : ℤ)

end

end A018069.P7359042238384290821

namespace A018069

/-- `18*a(n-1)-80*a(n-2)+3^n` -/
def P7359042238384290821.Spec : Prop :=
  ∀ n, P7359042238384290821.a n = A018069 n

/-- Found by the tactic `generating_function`. -/
theorem P7359042238384290821.correct : P7359042238384290821.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018069, Nat.add_sub_cancel, A018069.P7359042238384290821.a, A018069.P13104928307275191755.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018069

/-! ## A018069.P6191461455346709689

`(5*10^(n+2)-7*8^(n+2)+2*3^(n+2))/70`
-/

namespace A018069.P6191461455346709689
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 10 ^ (n + 2) : ℤ) - (7 * 8 ^ (n + 2) : ℤ) + (2 * 3 ^ (n + 2) : ℤ) : ℚ) / 70

end

end A018069.P6191461455346709689

namespace A018069

/-- `(5*10^(n+2)-7*8^(n+2)+2*3^(n+2))/70` -/
def P6191461455346709689.Spec : Prop :=
  ∀ n, P6191461455346709689.a n = (A018069 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6191461455346709689.correct : P6191461455346709689.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018069, Nat.add_sub_cancel, A018069.P6191461455346709689.a, A018069.P13104928307275191755.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018069

/-! ## A018069.P12099945937673444276

`A016186(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A018069.P12099945937673444276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016186 n + 3 * a (n - 1)

end

end A018069.P12099945937673444276

namespace A018069

/-- `A016186(n)+3*a(n-1)` -/
def P12099945937673444276.Spec : Prop :=
  ∀ n, P12099945937673444276.a n = A018069 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12099945937673444276.correct : P12099945937673444276.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018069] [A018069.P12099945937673444276.a, A018069.P13104928307275191755.a] [A016186, A016186.P10502437946572276164.a]

end A018069

/-! ## A018069.P13063645667879954397

`A081203(n+1)+3*a(n-1)` with `a(0)=1`
-/

namespace A018069.P13063645667879954397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A081203 (n + 1) + 3 * a (n - 1)

end

end A018069.P13063645667879954397

namespace A018069

/-- `A081203(n+1)+3*a(n-1)` -/
def P13063645667879954397.Spec : Prop :=
  ∀ n, P13063645667879954397.a n = A018069 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13063645667879954397.correct : P13063645667879954397.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018069] [A018069.P13063645667879954397.a, A018069.P13104928307275191755.a] [A081203, A081203.P10701753157426835903.a]

end A018069

/-! ## A018069.P11456390750684274483

`A016140(n)+11*a(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A018069.P11456390750684274483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016140 n + 11 * a (n - 1) - a (n - 1)

end

end A018069.P11456390750684274483

namespace A018069

/-- `A016140(n)+11*a(n-1)-a(n-1)` -/
def P11456390750684274483.Spec : Prop :=
  ∀ n, P11456390750684274483.a n = A018069 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11456390750684274483.correct : P11456390750684274483.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018069] [A018069.P11456390750684274483.a, A018069.P13104928307275191755.a] [A016140, A016140.P9756361888958634665.a]

end A018069

/-! ## A018069.P4896110852705274518

`2*A017952(n)-A017932(n)`
-/

namespace A018069.P4896110852705274518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A017952 n - A017932 n

end

end A018069.P4896110852705274518

namespace A018069

/-- `2*A017952(n)-A017932(n)` -/
def P4896110852705274518.Spec : Prop :=
  ∀ n, P4896110852705274518.a n = A018069 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4896110852705274518.correct : P4896110852705274518.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018069, Nat.add_sub_cancel, A018069.P4896110852705274518.a, A018069.P13104928307275191755.a, A017932, A017932.P18289871446614495736.a, A017952, A017952.P11060375886441398411.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 134, -240] [1, -17, 90, -144] [1, -38, 581, -4552, 19164, -40896, 34560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 108, -180] [1, -19, 112, -192] [1, -38, 581, -4552, 19164, -40896, 34560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 90, -144] [1, -21, 134, -240] [1, -38, 581, -4552, 19164, -40896, 34560] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A018069

/-!
# A018070: Expansion of 1/((1-3*x)*(1-8*x)*(1-11*x)).

The programs for A018070, the canonical program `A018070.P15991476063474127924` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018070 has offset 0).

The definition of A018070 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+145x^2-264x^3))` (program `A018070.P15991476063474127924`, by `A018070.P15991476063474127924.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A018070.P15991476063474127924

`ogf(1/(1-22x+145x^2-264x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018070

/-- `ogf(1/(1-22x+145x^2-264x^3))` -/
def P15991476063474127924.Spec : Prop :=
  ∀ n, P15991476063474127924.a n = A018070 n

theorem P15991476063474127924.correct : P15991476063474127924.Spec := by
  intro n
  simp only [A018070]

end A018070

/-! ## A018070.P10301211138478499902

`19*a(n-1)-88*a(n-2)+3^n` with `a(0)=1, a(1)=22`
-/

namespace A018070.P10301211138478499902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 22] fun n a =>
  19 * a (n - 1) - 88 * a (n - 2) + (3 ^ n : ℤ)

end

end A018070.P10301211138478499902

namespace A018070

/-- `19*a(n-1)-88*a(n-2)+3^n` -/
def P10301211138478499902.Spec : Prop :=
  ∀ n, P10301211138478499902.a n = A018070 n

/-- Found by the tactic `generating_function`. -/
theorem P10301211138478499902.correct : P10301211138478499902.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018070, Nat.add_sub_cancel, A018070.P10301211138478499902.a, A018070.P15991476063474127924.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018070

/-! ## A018070.P15820195958810585797

`(5*11^(n+2)-8^(n+3)+3^(n+3))/120`
-/

namespace A018070.P15820195958810585797
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 11 ^ (n + 2) : ℤ) - (8 ^ (n + 3) : ℤ) + (3 ^ (n + 3) : ℤ) : ℚ) / 120

end

end A018070.P15820195958810585797

namespace A018070

/-- `(5*11^(n+2)-8^(n+3)+3^(n+3))/120` -/
def P15820195958810585797.Spec : Prop :=
  ∀ n, P15820195958810585797.a n = (A018070 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15820195958810585797.correct : P15820195958810585797.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018070, Nat.add_sub_cancel, A018070.P15820195958810585797.a, A018070.P15991476063474127924.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018070

/-! ## A018070.P15328955597903487732

`A016187(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A018070.P15328955597903487732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016187 n + 3 * a (n - 1)

end

end A018070.P15328955597903487732

namespace A018070

/-- `A016187(n)+3*a(n-1)` -/
def P15328955597903487732.Spec : Prop :=
  ∀ n, P15328955597903487732.a n = A018070 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15328955597903487732.correct : P15328955597903487732.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018070] [A018070.P15328955597903487732.a, A018070.P15991476063474127924.a] [A016187, A016187.P14001934905028497990.a]

end A018070

/-! ## A018070.P4341511560784959485

`A016140(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A018070.P4341511560784959485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016140 n + 11 * a (n - 1)

end

end A018070.P4341511560784959485

namespace A018070

/-- `A016140(n)+11*a(n-1)` -/
def P4341511560784959485.Spec : Prop :=
  ∀ n, P4341511560784959485.a n = A018070 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4341511560784959485.correct : P4341511560784959485.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018070] [A018070.P4341511560784959485.a, A018070.P15991476063474127924.a] [A016140, A016140.P9756361888958634665.a]

end A018070

/-! ## A018070.P5875131606892945953

`3*a(n-1)+A139746(n+1)/3` with `a(0)=1`
-/

namespace A018070.P5875131606892945953
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + (A139746 (n + 1) : ℚ) / 3

end

end A018070.P5875131606892945953

namespace A018070

/-- `3*a(n-1)+A139746(n+1)/3` -/
def P5875131606892945953.Spec : Prop :=
  ∀ n, P5875131606892945953.a n = (A018070 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5875131606892945953.correct : P5875131606892945953.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018070] [A018070.P5875131606892945953.a, A018070.P15991476063474127924.a] [A139746, A139746.P13811330842243583538.a]

end A018070

/-!
# A018071: Expansion of 1/((1-3x)(1-8x)(1-12x)).

The programs for A018071, the canonical program `A018071.P7053735517749827158` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018071 has offset 0).

The definition of A018071 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+156x^2-288x^3))` (program `A018071.P7053735517749827158`, by `A018071.P7053735517749827158.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A018071.P7053735517749827158

`ogf(1/(1-23x+156x^2-288x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018071

/-- `ogf(1/(1-23x+156x^2-288x^3))` -/
def P7053735517749827158.Spec : Prop :=
  ∀ n, P7053735517749827158.a n = A018071 n

theorem P7053735517749827158.correct : P7053735517749827158.Spec := by
  intro n
  simp only [A018071]

end A018071

/-! ## A018071.P15916146401560535248

`20*a(n-1)-96*a(n-2)+3^n` with `a(0)=1, a(1)=23`
-/

namespace A018071.P15916146401560535248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 23] fun n a =>
  20 * a (n - 1) - 96 * a (n - 2) + (3 ^ n : ℤ)

end

end A018071.P15916146401560535248

namespace A018071

/-- `20*a(n-1)-96*a(n-2)+3^n` -/
def P15916146401560535248.Spec : Prop :=
  ∀ n, P15916146401560535248.a n = A018071 n

/-- Found by the tactic `generating_function`. -/
theorem P15916146401560535248.correct : P15916146401560535248.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018071, Nat.add_sub_cancel, A018071.P15916146401560535248.a, A018071.P7053735517749827158.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018071

/-! ## A018071.P3135999094658251103

`(5*12^(n+2)-9*8^(n+2)+4*3^(n+2))/180`
-/

namespace A018071.P3135999094658251103
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 12 ^ (n + 2) : ℤ) - (9 * 8 ^ (n + 2) : ℤ) + (4 * 3 ^ (n + 2) : ℤ) : ℚ) / 180

end

end A018071.P3135999094658251103

namespace A018071

/-- `(5*12^(n+2)-9*8^(n+2)+4*3^(n+2))/180` -/
def P3135999094658251103.Spec : Prop :=
  ∀ n, P3135999094658251103.a n = (A018071 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3135999094658251103.correct : P3135999094658251103.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018071, Nat.add_sub_cancel, A018071.P3135999094658251103.a, A018071.P7053735517749827158.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018071

/-! ## A018071.P6805996733442717738

`A016188(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A018071.P6805996733442717738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016188 n + 3 * a (n - 1)

end

end A018071.P6805996733442717738

namespace A018071

/-- `A016188(n)+3*a(n-1)` -/
def P6805996733442717738.Spec : Prop :=
  ∀ n, P6805996733442717738.a n = A018071 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6805996733442717738.correct : P6805996733442717738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018071] [A018071.P6805996733442717738.a, A018071.P7053735517749827158.a] [A016188, A016188.P7165968794941986801.a]

end A018071

/-! ## A018071.P5417902195257972064

`A016147(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A018071.P5417902195257972064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016147 n + 8 * a (n - 1)

end

end A018071.P5417902195257972064

namespace A018071

/-- `A016147(n)+8*a(n-1)` -/
def P5417902195257972064.Spec : Prop :=
  ∀ n, P5417902195257972064.a n = A018071 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5417902195257972064.correct : P5417902195257972064.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018071] [A018071.P5417902195257972064.a, A018071.P7053735517749827158.a] [A016147, A016147.P10969337429018647893.a]

end A018071

/-! ## A018071.P8790454996888814699

`A016140(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A018071.P8790454996888814699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016140 n + 12 * a (n - 1)

end

end A018071.P8790454996888814699

namespace A018071

/-- `A016140(n)+12*a(n-1)` -/
def P8790454996888814699.Spec : Prop :=
  ∀ n, P8790454996888814699.a n = A018071 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8790454996888814699.correct : P8790454996888814699.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018071] [A018071.P8790454996888814699.a, A018071.P7053735517749827158.a] [A016140, A016140.P9756361888958634665.a]

end A018071

/-! ## A018071.P6535077421359148336

`3*a(n-1)+∑[A027649(n)]*A000302(n)` with `a(0)=1`
-/

namespace A018071.P6535077421359148336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027649 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j) * A000302 n

end

end A018071.P6535077421359148336

namespace A018071

/-- `3*a(n-1)+∑[A027649(n)]*A000302(n)` -/
def P6535077421359148336.Spec : Prop :=
  ∀ n, P6535077421359148336.a n = A018071 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6535077421359148336.correct : P6535077421359148336.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018071] [A018071.P6535077421359148336.f1, A018071.P6535077421359148336.a, A018071.P7053735517749827158.a] [A000302, A000302.P5166485833484575275.a, A027649, A027649.P2434933350896167885.a]

end A018071

/-!
# A018072: Powers of fourth root of 10 rounded down.

The programs for A018072, the canonical program `A018072.P17045503792565000917` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018072 has offset 0).

The definition of A018072 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 401 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018072.P17045503792565000917

`floor(10^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018072

/-- `floor(10^(n/4))` -/
def P17045503792565000917.Spec : Prop :=
  ∀ n, P17045503792565000917.a n = A018072 n

theorem P17045503792565000917.correct : P17045503792565000917.Spec := by
  intro n
  simp only [A018072]

end A018072

/-! ## A018072.P12598361418660124630

`A018074(n)-A166486(n)`
-/

namespace A018072.P12598361418660124630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018074 n - A166486 n

end

end A018072.P12598361418660124630

namespace A018072

/-- `A018074(n)-A166486(n)` -/
def P12598361418660124630.Spec : Prop :=
  ∀ n, P12598361418660124630.a n = A018072 n

/-- Found by the tactic `unfold_references`. -/
theorem P12598361418660124630.correct : P12598361418660124630.Spec := by
  intro n
  simp only [A018072, Nat.add_sub_cancel, A018072.P12598361418660124630.a, A018072.P17045503792565000917.a, A018074, A018074.P3627246100912372173.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018072

/-! ## A018072.P10378797430812494025

`A018074(n)-Δ[A057353(n)]`
-/

namespace A018072.P10378797430812494025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018074 n - (f1 (n + 1) - f1 n)

end

end A018072.P10378797430812494025

namespace A018072

/-- `A018074(n)-Δ[A057353(n)]` -/
def P10378797430812494025.Spec : Prop :=
  ∀ n, P10378797430812494025.a n = A018072 n

end A018072

/-! ## A018072.P16996626036390670934

`A018074(n)-A000035(A026741(n))`
-/

namespace A018072.P16996626036390670934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018074 n - A000035 (A026741 n).toNat

end

end A018072.P16996626036390670934

namespace A018072

/-- `A018074(n)-A000035(A026741(n))` -/
def P16996626036390670934.Spec : Prop :=
  ∀ n, P16996626036390670934.a n = A018072 n

end A018072

/-! ## A018072.P15581663220016194564

`A018063(n)+A018074(n)-A018065(n)`
-/

namespace A018072.P15581663220016194564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018063 n + (A018074 n - A018065 n)

end

end A018072.P15581663220016194564

namespace A018072

/-- `A018063(n)+A018074(n)-A018065(n)` -/
def P15581663220016194564.Spec : Prop :=
  ∀ n, P15581663220016194564.a n = A018072 n

/-- Found by the tactic `unfold_references`. -/
theorem P15581663220016194564.correct : P15581663220016194564.Spec := by
  intro n
  simp only [A018072, Nat.add_sub_cancel, A018072.P15581663220016194564.a, A018072.P17045503792565000917.a, A018063, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A018074, A018074.P3627246100912372173.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018072

/-! ## A018072.P3807087322779668250

`A130082(Δ[n²])-A000035(A195140(n))`
-/

namespace A018072.P3807087322779668250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130082 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - A000035 (A195140 n).toNat

end

end A018072.P3807087322779668250

namespace A018072

/-- `A130082(Δ[n²])-A000035(A195140(n))` -/
def P3807087322779668250.Spec : Prop :=
  ∀ n, P3807087322779668250.a n = A018072 n

end A018072

/-! ## A018072.P9302075749163333262

`ceil(sqrt(sqrt(A003617(n+1))))-1`
-/

namespace A018072.P9302075749163333262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Real.sqrt (A003617 (n + 1) : ℝ))⌉ - 1

end

end A018072.P9302075749163333262

namespace A018072

/-- `ceil(sqrt(sqrt(A003617(n+1))))-1` -/
def P9302075749163333262.Spec : Prop :=
  ∀ n, P9302075749163333262.a n = A018072 n

end A018072

/-!
# A018073: Powers of fourth root of 10 rounded to nearest integer.

The programs for A018073, the canonical program `A018073.P12688293634514484333` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018073 has offset 0).

The definition of A018073 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 401 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018073.P12688293634514484333

`round(10^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018073

/-- `round(10^(n/4))` -/
def P12688293634514484333.Spec : Prop :=
  ∀ n, P12688293634514484333.a n = A018073 n

theorem P12688293634514484333.correct : P12688293634514484333.Spec := by
  intro n
  simp only [A018073]

end A018073

/-! ## A018073.P12635043084205788198

`ceil(ceil(sqrt(10)^n)/A018074(n))`
-/

namespace A018073.P12635043084205788198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(⌈Real.sqrt (10 : ℝ) ^ n⌉ : ℚ) / (A018074 n : ℚ)⌉

end

end A018073.P12635043084205788198

namespace A018073

/-- `ceil(ceil(sqrt(10)^n)/A018074(n))` -/
def P12635043084205788198.Spec : Prop :=
  ∀ n, P12635043084205788198.a n = A018073 n

end A018073

/-! ## A018073.P3680679765632054271

`ceil(A017936(n+1)/ceil(10^(n/4)))`
-/

namespace A018073.P3680679765632054271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A017936 (n + 1) : ℚ) / (⌈(10 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉ : ℚ)⌉

end

end A018073.P3680679765632054271

namespace A018073

/-- `ceil(A017936(n+1)/ceil(10^(n/4)))` -/
def P3680679765632054271.Spec : Prop :=
  ∀ n, P3680679765632054271.a n = A018073 n

end A018073

/-! ## A018073.P7702151186305305474

`ceil((floor(10^(n/2))+n%2)/record[A130082(n+1)^((n+1)%2)])`
-/

namespace A018073.P7702151186305305474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130082 (n + 1) ^ ((n + 1) % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(⌊(10 : ℝ) ^ ((n : ℚ) / 2 : ℝ)⌋ + ((n % 2 : ℕ) : ℤ) : ℚ) / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)⌉

end

end A018073.P7702151186305305474

namespace A018073

/-- `ceil((floor(10^(n/2))+n%2)/record[A130082(n+1)^((n+1)%2)])` -/
def P7702151186305305474.Spec : Prop :=
  ∀ n, P7702151186305305474.a n = A018073 n

end A018073

/-! ## A018073.P8594145831110994747

`A054846(A280758(n))`
-/

namespace A018073.P8594145831110994747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054846 (A280758 n).toNat

end

end A018073.P8594145831110994747

namespace A018073

/-- `A054846(A280758(n))` -/
def P8594145831110994747.Spec : Prop :=
  ∀ n, P8594145831110994747.a n = A018073 n

end A018073

/-!
# A018074: Powers of fourth root of 10 rounded up.

The programs for A018074, the canonical program `A018074.P3627246100912372173` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018074 has offset 0).

The definition of A018074 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 401 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018074.P6934300488251412177

`ceil(10^(n/4))`
-/

namespace A018074.P6934300488251412177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(10 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉

end

end A018074.P6934300488251412177

namespace A018074

/-- `ceil(10^(n/4))` -/
def P6934300488251412177.Spec : Prop :=
  ∀ n, P6934300488251412177.a n = A018074 n

end A018074

/-! ## A018074.P1591901135632975461

`A130082(Δ[n²])`
-/

namespace A018074.P1591901135632975461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130082 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A018074.P1591901135632975461

namespace A018074

/-- `A130082(Δ[n²])` -/
def P1591901135632975461.Spec : Prop :=
  ∀ n, P1591901135632975461.a n = A018074 n

end A018074

/-! ## A018074.P5814349550497877454

`A102831(n)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A018074.P5814349550497877454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A102831 n + a (n - 1)

end

end A018074.P5814349550497877454

namespace A018074

/-- `A102831(n)+a(n-1)` -/
def P5814349550497877454.Spec : Prop :=
  ∀ n, P5814349550497877454.a n = A018074 n

end A018074

/-! ## A018074.P1911588736014706632

`record[A130082(n+1)^((n+1)%2)]`
-/

namespace A018074.P1911588736014706632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130082 (n + 1) ^ ((n + 1) % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018074.P1911588736014706632

namespace A018074

/-- `record[A130082(n+1)^((n+1)%2)]` -/
def P1911588736014706632.Spec : Prop :=
  ∀ n, P1911588736014706632.a n = A018074 n

end A018074

/-! ## A018074.P3627246100912372173

`A166486(n)+A018072(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018074

/-- `A166486(n)+A018072(n)` -/
def P3627246100912372173.Spec : Prop :=
  ∀ n, P3627246100912372173.a n = A018074 n

theorem P3627246100912372173.correct : P3627246100912372173.Spec := by
  intro n
  simp only [A018074]

end A018074

/-! ## A018074.P17646290002427544

`record[A130082(abs(A009001(n)))]`
-/

namespace A018074.P17646290002427544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130082 |A009001 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018074.P17646290002427544

namespace A018074

/-- `record[A130082(abs(A009001(n)))]` -/
def P17646290002427544.Spec : Prop :=
  ∀ n, P17646290002427544.a n = A018074 n

end A018074

/-! ## A018074.P12379819886740583432

`record[A130082(A026741(n+1))]`
-/

namespace A018074.P12379819886740583432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130082 (A026741 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018074.P12379819886740583432

namespace A018074

/-- `record[A130082(A026741(n+1))]` -/
def P12379819886740583432.Spec : Prop :=
  ∀ n, P12379819886740583432.a n = A018074 n

end A018074

/-! ## A018074.P1172011317995931739

`record[A130082(n+1)/A000034(n)]`
-/

namespace A018074.P1172011317995931739
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130082 (n + 1) : ℚ) / (A000034 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018074.P1172011317995931739

namespace A018074

/-- `record[A130082(n+1)/A000034(n)]` -/
def P1172011317995931739.Spec : Prop :=
  ∀ n, P1172011317995931739.a n = (A018074 n : ℚ)

end A018074

/-! ## A018074.P18313094171850360490

`record[A130082(n+1)/A009001(n)²]`
-/

namespace A018074.P18313094171850360490
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130082 (n + 1) : ℚ) / (A009001 n ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A018074.P18313094171850360490

namespace A018074

/-- `record[A130082(n+1)/A009001(n)²]` -/
def P18313094171850360490.Spec : Prop :=
  ∀ n, P18313094171850360490.a n = (A018074 n : ℚ)

end A018074

/-! ## A018074.P18305306989551796775

`sqrt(sqrt(A308467(n+1)))`
-/

namespace A018074.P18305306989551796775
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Real.sqrt (A308467 (n + 1) : ℝ))

end

end A018074.P18305306989551796775

namespace A018074

/-- `sqrt(sqrt(A308467(n+1)))` -/
def P18305306989551796775.Spec : Prop :=
  ∀ n, P18305306989551796775.a n = (A018074 n : ℝ)

end A018074

/-! ## A018074.P1550568172906669310

`floor(sqrt(sqrt(A002283(n))))+1`
-/

namespace A018074.P1550568172906669310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A002283 n : ℝ))⌋ + 1

end

end A018074.P1550568172906669310

namespace A018074

/-- `floor(sqrt(sqrt(A002283(n))))+1` -/
def P1550568172906669310.Spec : Prop :=
  ∀ n, P1550568172906669310.a n = A018074 n

end A018074

/-!
# A018075: Powers of fourth root of 11 rounded down.

The programs for A018075, the canonical program `A018075.P11047111669678635786` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018075 has offset 0).

The definition of A018075 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 385 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018075.P11047111669678635786

`floor(11^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018075

/-- `floor(11^(n/4))` -/
def P11047111669678635786.Spec : Prop :=
  ∀ n, P11047111669678635786.a n = A018075 n

theorem P11047111669678635786.correct : P11047111669678635786.Spec := by
  intro n
  simp only [A018075]

end A018075

/-! ## A018075.P2142124141995974037

`A018077(n)-A166486(n)`
-/

namespace A018075.P2142124141995974037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018077 n - A166486 n

end

end A018075.P2142124141995974037

namespace A018075

/-- `A018077(n)-A166486(n)` -/
def P2142124141995974037.Spec : Prop :=
  ∀ n, P2142124141995974037.a n = A018075 n

/-- Found by the tactic `unfold_references`. -/
theorem P2142124141995974037.correct : P2142124141995974037.Spec := by
  intro n
  simp only [A018075, Nat.add_sub_cancel, A018075.P2142124141995974037.a, A018075.P11047111669678635786.a, A018077, A018077.P10293243021085696785.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018075

/-! ## A018075.P5100670978453030927

`A018077(n)+A002411(n+1)%2-1`
-/

namespace A018075.P5100670978453030927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018077 n + Int.tmod (A002411 (n + 1)) 2 - 1

end

end A018075.P5100670978453030927

namespace A018075

/-- `A018077(n)+A002411(n+1)%2-1` -/
def P5100670978453030927.Spec : Prop :=
  ∀ n, P5100670978453030927.a n = A018075 n

end A018075

/-! ## A018075.P6629006443593234855

`A018063(n)+A018077(n)-A018065(n)`
-/

namespace A018075.P6629006443593234855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018063 n + (A018077 n - A018065 n)

end

end A018075.P6629006443593234855

namespace A018075

/-- `A018063(n)+A018077(n)-A018065(n)` -/
def P6629006443593234855.Spec : Prop :=
  ∀ n, P6629006443593234855.a n = A018075 n

/-- Found by the tactic `unfold_references`. -/
theorem P6629006443593234855.correct : P6629006443593234855.Spec := by
  intro n
  simp only [A018075, Nat.add_sub_cancel, A018075.P6629006443593234855.a, A018075.P11047111669678635786.a, A018063, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A018077, A018077.P10293243021085696785.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018075

/-! ## A018075.P299160959555573966

`A018072(n)+A018077(n)-A018074(n)`
-/

namespace A018075.P299160959555573966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018072 n + (A018077 n - A018074 n)

end

end A018075.P299160959555573966

namespace A018075

/-- `A018072(n)+A018077(n)-A018074(n)` -/
def P299160959555573966.Spec : Prop :=
  ∀ n, P299160959555573966.a n = A018075 n

/-- Found by the tactic `unfold_references`. -/
theorem P299160959555573966.correct : P299160959555573966.Spec := by
  intro n
  simp only [A018075, Nat.add_sub_cancel, A018075.P299160959555573966.a, A018075.P11047111669678635786.a, A018072, A018072.P17045503792565000917.a, A018074, A018074.P3627246100912372173.a, A018077, A018077.P10293243021085696785.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018075

/-! ## A018075.P11259551487844474844

`A018077(n)+A018093(n)-A018095(n)`
-/

namespace A018075.P11259551487844474844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018077 n + (A018093 n - A018095 n)

end

end A018075.P11259551487844474844

namespace A018075

/-- `A018077(n)+A018093(n)-A018095(n)` -/
def P11259551487844474844.Spec : Prop :=
  ∀ n, P11259551487844474844.a n = A018075 n

/-- Found by the tactic `unfold_references`. -/
theorem P11259551487844474844.correct : P11259551487844474844.Spec := by
  intro n
  simp only [A018075, Nat.add_sub_cancel, A018075.P11259551487844474844.a, A018075.P11047111669678635786.a, A018077, A018077.P10293243021085696785.a, A018093, A018093.P14036620867546097494.a, A018095, A018095.P14089529475957644628.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018075

/-!
# A018076: Powers of fourth root of 11 rounded to nearest integer.

The programs for A018076, the canonical program `A018076.P10992735860476291149` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018076 has offset 0).

The definition of A018076 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 385 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018076.P10992735860476291149

`round(11^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018076

/-- `round(11^(n/4))` -/
def P10992735860476291149.Spec : Prop :=
  ∀ n, P10992735860476291149.a n = A018076 n

theorem P10992735860476291149.correct : P10992735860476291149.Spec := by
  intro n
  simp only [A018076]

end A018076

/-! ## A018076.P281985901267252428

`ceil(A017939(n)/A018077(n))`
-/

namespace A018076.P281985901267252428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A017939 n : ℚ) / (A018077 n : ℚ)⌉

end

end A018076.P281985901267252428

namespace A018076

/-- `ceil(A017939(n)/A018077(n))` -/
def P281985901267252428.Spec : Prop :=
  ∀ n, P281985901267252428.a n = A018076 n

end A018076

/-! ## A018076.P8300459090590080146

`ceil(A018077(2*n)/A018077(n))`
-/

namespace A018076.P8300459090590080146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018077 (2 * n) : ℚ) / (A018077 n : ℚ)⌉

end

end A018076.P8300459090590080146

namespace A018076

/-- `ceil(A018077(2*n)/A018077(n))` -/
def P8300459090590080146.Spec : Prop :=
  ∀ n, P8300459090590080146.a n = A018076 n

end A018076

/-! ## A018076.P3552644135704924258

`A010033(A082743(n))`
-/

namespace A018076.P3552644135704924258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010033 (A082743 n).toNat

end

end A018076.P3552644135704924258

namespace A018076

/-- `A010033(A082743(n))` -/
def P3552644135704924258.Spec : Prop :=
  ∀ n, P3552644135704924258.a n = A018076 n

end A018076

/-! ## A018076.P9042485750601965574

`A082447(A152226(n))`
-/

namespace A018076.P9042485750601965574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082447 (A152226 n).toNat

end

end A018076.P9042485750601965574

namespace A018076

/-- `A082447(A152226(n))` -/
def P9042485750601965574.Spec : Prop :=
  ∀ n, P9042485750601965574.a n = A018076 n

end A018076

/-!
# A018077: Powers of fourth root of 11 rounded up.

The programs for A018077, the canonical program `A018077.P10293243021085696785` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018077 has offset 0).

The definition of A018077 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 385 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018077.P6282446466856081402

`ceil(11^(n/4))`
-/

namespace A018077.P6282446466856081402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(11 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉

end

end A018077.P6282446466856081402

namespace A018077

/-- `ceil(11^(n/4))` -/
def P6282446466856081402.Spec : Prop :=
  ∀ n, P6282446466856081402.a n = A018077 n

end A018077

/-! ## A018077.P6140336630074759759

`Δ[A057353(n)]+floor(11^(n/4))`
-/

namespace A018077.P6140336630074759759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ⌊(11 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌋

end

end A018077.P6140336630074759759

namespace A018077

/-- `Δ[A057353(n)]+floor(11^(n/4))` -/
def P6140336630074759759.Spec : Prop :=
  ∀ n, P6140336630074759759.a n = A018077 n

end A018077

/-! ## A018077.P10293243021085696785

`A166486(n)+A018075(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018077

/-- `A166486(n)+A018075(n)` -/
def P10293243021085696785.Spec : Prop :=
  ∀ n, P10293243021085696785.a n = A018077 n

theorem P10293243021085696785.correct : P10293243021085696785.Spec := by
  intro n
  simp only [A018077]

end A018077

/-! ## A018077.P18321542054542073049

`A018075(n)+Δ[A057353(n)]`
-/

namespace A018077.P18321542054542073049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018075 n + (f1 (n + 1) - f1 n)

end

end A018077.P18321542054542073049

namespace A018077

/-- `A018075(n)+Δ[A057353(n)]` -/
def P18321542054542073049.Spec : Prop :=
  ∀ n, P18321542054542073049.a n = A018077 n

end A018077

/-! ## A018077.P5393363638664379806

`A018065(n)+A018075(n)-A018063(n)`
-/

namespace A018077.P5393363638664379806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018065 n + (A018075 n - A018063 n)

end

end A018077.P5393363638664379806

namespace A018077

/-- `A018065(n)+A018075(n)-A018063(n)` -/
def P5393363638664379806.Spec : Prop :=
  ∀ n, P5393363638664379806.a n = A018077 n

/-- Found by the tactic `unfold_references`. -/
theorem P5393363638664379806.correct : P5393363638664379806.Spec := by
  intro n
  simp only [A018077, Nat.add_sub_cancel, A018077.P5393363638664379806.a, A018077.P10293243021085696785.a, A018063, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A018075, A018075.P11047111669678635786.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018077

/-! ## A018077.P13962914587100917987

`A018068(n)+A018075(n)-A018066(n)`
-/

namespace A018077.P13962914587100917987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018068 n + (A018075 n - A018066 n)

end

end A018077.P13962914587100917987

namespace A018077

/-- `A018068(n)+A018075(n)-A018066(n)` -/
def P13962914587100917987.Spec : Prop :=
  ∀ n, P13962914587100917987.a n = A018077 n

/-- Found by the tactic `unfold_references`. -/
theorem P13962914587100917987.correct : P13962914587100917987.Spec := by
  intro n
  simp only [A018077, Nat.add_sub_cancel, A018077.P13962914587100917987.a, A018077.P10293243021085696785.a, A018066, A018066.P7812183996928124791.a, A018068, A018068.P1534183736500244742.a, A018075, A018075.P11047111669678635786.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018077

/-! ## A018077.P12315895068866469140

`A018074(n)+A018075(n)-A018072(n)`
-/

namespace A018077.P12315895068866469140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018074 n + (A018075 n - A018072 n)

end

end A018077.P12315895068866469140

namespace A018077

/-- `A018074(n)+A018075(n)-A018072(n)` -/
def P12315895068866469140.Spec : Prop :=
  ∀ n, P12315895068866469140.a n = A018077 n

/-- Found by the tactic `unfold_references`. -/
theorem P12315895068866469140.correct : P12315895068866469140.Spec := by
  intro n
  simp only [A018077, Nat.add_sub_cancel, A018077.P12315895068866469140.a, A018077.P10293243021085696785.a, A018072, A018072.P17045503792565000917.a, A018074, A018074.P3627246100912372173.a, A018075, A018075.P11047111669678635786.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018077

/-!
# A018078: Powers of fourth root of 12 rounded down.

The programs for A018078, the canonical program `A018078.P5495665511050030366` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018078 has offset 0).

The definition of A018078 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A018078.P5495665511050030366

`floor(12^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018078

/-- `floor(12^(n/4))` -/
def P5495665511050030366.Spec : Prop :=
  ∀ n, P5495665511050030366.a n = A018078 n

theorem P5495665511050030366.correct : P5495665511050030366.Spec := by
  intro n
  simp only [A018078]

end A018078

/-! ## A018078.P15561219094832584421

`A018080(n)-A166486(n)`
-/

namespace A018078.P15561219094832584421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018080 n - A166486 n

end

end A018078.P15561219094832584421

namespace A018078

/-- `A018080(n)-A166486(n)` -/
def P15561219094832584421.Spec : Prop :=
  ∀ n, P15561219094832584421.a n = A018078 n

/-- Found by the tactic `unfold_references`. -/
theorem P15561219094832584421.correct : P15561219094832584421.Spec := by
  intro n
  simp only [A018078, Nat.add_sub_cancel, A018078.P15561219094832584421.a, A018078.P5495665511050030366.a, A018080, A018080.P3905317944633213150.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018078

/-! ## A018078.P66982957223798481

`A018060(n)+A018080(n)-A018062(n)`
-/

namespace A018078.P66982957223798481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018060 n + (A018080 n - A018062 n)

end

end A018078.P66982957223798481

namespace A018078

/-- `A018060(n)+A018080(n)-A018062(n)` -/
def P66982957223798481.Spec : Prop :=
  ∀ n, P66982957223798481.a n = A018078 n

/-- Found by the tactic `unfold_references`. -/
theorem P66982957223798481.correct : P66982957223798481.Spec := by
  intro n
  simp only [A018078, Nat.add_sub_cancel, A018078.P66982957223798481.a, A018078.P5495665511050030366.a, A018060, A018060.P7176242607218543114.a, A018062, A018062.P8777464907617138448.a, A018080, A018080.P3905317944633213150.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018078

/-! ## A018078.P613135032473019427

`A018063(n)+A018080(n)-A018065(n)`
-/

namespace A018078.P613135032473019427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018063 n + (A018080 n - A018065 n)

end

end A018078.P613135032473019427

namespace A018078

/-- `A018063(n)+A018080(n)-A018065(n)` -/
def P613135032473019427.Spec : Prop :=
  ∀ n, P613135032473019427.a n = A018078 n

/-- Found by the tactic `unfold_references`. -/
theorem P613135032473019427.correct : P613135032473019427.Spec := by
  intro n
  simp only [A018078, Nat.add_sub_cancel, A018078.P613135032473019427.a, A018078.P5495665511050030366.a, A018063, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A018080, A018080.P3905317944633213150.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018078

/-! ## A018078.P13008555898159597855

`A018075(n)+A018080(n)-A018077(n)`
-/

namespace A018078.P13008555898159597855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018075 n + (A018080 n - A018077 n)

end

end A018078.P13008555898159597855

namespace A018078

/-- `A018075(n)+A018080(n)-A018077(n)` -/
def P13008555898159597855.Spec : Prop :=
  ∀ n, P13008555898159597855.a n = A018078 n

/-- Found by the tactic `unfold_references`. -/
theorem P13008555898159597855.correct : P13008555898159597855.Spec := by
  intro n
  simp only [A018078, Nat.add_sub_cancel, A018078.P13008555898159597855.a, A018078.P5495665511050030366.a, A018075, A018075.P11047111669678635786.a, A018077, A018077.P10293243021085696785.a, A018080, A018080.P3905317944633213150.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018078

/-!
# A018079: Powers of fourth root of 12 rounded to nearest integer.

The programs for A018079, the canonical program `A018079.P14753023873512482232` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018079 has offset 0).

The definition of A018079 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 371 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018079.P14753023873512482232

`round(12^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018079

/-- `round(12^(n/4))` -/
def P14753023873512482232.Spec : Prop :=
  ∀ n, P14753023873512482232.a n = A018079 n

theorem P14753023873512482232.correct : P14753023873512482232.Spec := by
  intro n
  simp only [A018079]

end A018079

/-! ## A018079.P16514217798322237382

`A317137(A196161(n+1))`
-/

namespace A018079.P16514217798322237382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317137 (A196161 (n + 1)).toNat

end

end A018079.P16514217798322237382

namespace A018079

/-- `A317137(A196161(n+1))` -/
def P16514217798322237382.Spec : Prop :=
  ∀ n, P16514217798322237382.a n = A018079 n

end A018079

/-! ## A018079.P10821575758888440577

`A172471(A292087(n))`
-/

namespace A018079.P10821575758888440577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A292087 n).toNat

end

end A018079.P10821575758888440577

namespace A018079

/-- `A172471(A292087(n))` -/
def P10821575758888440577.Spec : Prop :=
  ∀ n, P10821575758888440577.a n = A018079 n

end A018079

/-! ## A018079.P16238310630551685878

`A073188(A135339(n+1))`
-/

namespace A018079.P16238310630551685878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073188 (A135339 (n + 1)).toNat

end

end A018079.P16238310630551685878

namespace A018079

/-- `A073188(A135339(n+1))` -/
def P16238310630551685878.Spec : Prop :=
  ∀ n, P16238310630551685878.a n = A018079 n

end A018079

/-! ## A018079.P6540514908642240141

`A055086(A364330(n+1))`
-/

namespace A018079.P6540514908642240141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A364330 (n + 1)).toNat

end

end A018079.P6540514908642240141

namespace A018079

/-- `A055086(A364330(n+1))` -/
def P6540514908642240141.Spec : Prop :=
  ∀ n, P6540514908642240141.a n = A018079 n

end A018079

/-!
# A018080: Powers of fourth root of 12 rounded up.

The programs for A018080, the canonical program `A018080.P3905317944633213150` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018080 has offset 0).

The definition of A018080 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 371 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018080.P2758909850904457612

`ceil(12^(n/4))`
-/

namespace A018080.P2758909850904457612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(12 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉

end

end A018080.P2758909850904457612

namespace A018080

/-- `ceil(12^(n/4))` -/
def P2758909850904457612.Spec : Prop :=
  ∀ n, P2758909850904457612.a n = A018080 n

end A018080

/-! ## A018080.P5714652463901374120

`A018078(n)+ceil(n/4)-floor(n/4)`
-/

namespace A018080.P5714652463901374120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018078 n + (⌈(n : ℚ) / 4⌉ - ⌊(n : ℚ) / 4⌋)

end

end A018080.P5714652463901374120

namespace A018080

/-- `A018078(n)+ceil(n/4)-floor(n/4)` -/
def P5714652463901374120.Spec : Prop :=
  ∀ n, P5714652463901374120.a n = A018080 n

/-- Found by the tactic `unfold_references`. -/
theorem P5714652463901374120.correct : P5714652463901374120.Spec := by
  intro n
  simp only [A018080, Nat.add_sub_cancel, A018080.P5714652463901374120.a, A018080.P3905317944633213150.a, A018078, A018078.P5495665511050030366.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018080

/-! ## A018080.P3905317944633213150

`A166486(n)+A018078(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018080

/-- `A166486(n)+A018078(n)` -/
def P3905317944633213150.Spec : Prop :=
  ∀ n, P3905317944633213150.a n = A018080 n

theorem P3905317944633213150.correct : P3905317944633213150.Spec := by
  intro n
  simp only [A018080]

end A018080

/-! ## A018080.P11860490051555154936

`(A000292(3*n+1)-1)%2+A018078(n)`
-/

namespace A018080.P11860490051555154936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000292 (3 * n + 1) - 1) 2 + A018078 n

end

end A018080.P11860490051555154936

namespace A018080

/-- `(A000292(3*n+1)-1)%2+A018078(n)` -/
def P11860490051555154936.Spec : Prop :=
  ∀ n, P11860490051555154936.a n = A018080 n

end A018080

/-! ## A018080.P14069471456921247317

`A018065(n)+A018078(n)-A018063(n)`
-/

namespace A018080.P14069471456921247317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018065 n + (A018078 n - A018063 n)

end

end A018080.P14069471456921247317

namespace A018080

/-- `A018065(n)+A018078(n)-A018063(n)` -/
def P14069471456921247317.Spec : Prop :=
  ∀ n, P14069471456921247317.a n = A018080 n

/-- Found by the tactic `unfold_references`. -/
theorem P14069471456921247317.correct : P14069471456921247317.Spec := by
  intro n
  simp only [A018080, Nat.add_sub_cancel, A018080.P14069471456921247317.a, A018080.P3905317944633213150.a, A018063, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A018078, A018078.P5495665511050030366.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018080

/-! ## A018080.P7299339966512512322

`A018068(n)+A018078(n)-A018066(n)`
-/

namespace A018080.P7299339966512512322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018068 n + (A018078 n - A018066 n)

end

end A018080.P7299339966512512322

namespace A018080

/-- `A018068(n)+A018078(n)-A018066(n)` -/
def P7299339966512512322.Spec : Prop :=
  ∀ n, P7299339966512512322.a n = A018080 n

/-- Found by the tactic `unfold_references`. -/
theorem P7299339966512512322.correct : P7299339966512512322.Spec := by
  intro n
  simp only [A018080, Nat.add_sub_cancel, A018080.P7299339966512512322.a, A018080.P3905317944633213150.a, A018066, A018066.P7812183996928124791.a, A018068, A018068.P1534183736500244742.a, A018078, A018078.P5495665511050030366.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018080

/-!
# A018081: Powers of fourth root of 13 rounded down.

The programs for A018081, the canonical program `A018081.P4755878940651221397` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018081 has offset 0).

The definition of A018081 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 360 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018081.P4755878940651221397

`floor(13^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018081

/-- `floor(13^(n/4))` -/
def P4755878940651221397.Spec : Prop :=
  ∀ n, P4755878940651221397.a n = A018081 n

theorem P4755878940651221397.correct : P4755878940651221397.Spec := by
  intro n
  simp only [A018081]

end A018081

/-! ## A018081.P12944014087709429735

`A018083(n)-A166486(n)`
-/

namespace A018081.P12944014087709429735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018083 n - A166486 n

end

end A018081.P12944014087709429735

namespace A018081

/-- `A018083(n)-A166486(n)` -/
def P12944014087709429735.Spec : Prop :=
  ∀ n, P12944014087709429735.a n = A018081 n

/-- Found by the tactic `unfold_references`. -/
theorem P12944014087709429735.correct : P12944014087709429735.Spec := by
  intro n
  simp only [A018081, Nat.add_sub_cancel, A018081.P12944014087709429735.a, A018081.P4755878940651221397.a, A018083, A018083.P16938260605876087660.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018081

/-! ## A018081.P6241831528371996740

`A018083(n)-A075553(n)²`
-/

namespace A018081.P6241831528371996740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018083 n - A075553 n ^ 2

end

end A018081.P6241831528371996740

namespace A018081

/-- `A018083(n)-A075553(n)²` -/
def P6241831528371996740.Spec : Prop :=
  ∀ n, P6241831528371996740.a n = A018081 n

end A018081

/-! ## A018081.P1008095432730166441

`A018083(n)-char[A098180(n)]`
-/

namespace A018081.P1008095432730166441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098180 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018083 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018081.P1008095432730166441

namespace A018081

/-- `A018083(n)-char[A098180(n)]` -/
def P1008095432730166441.Spec : Prop :=
  ∀ n, P1008095432730166441.a n = A018081 n

end A018081

/-! ## A018081.P9025059548087097274

`A018063(n)+A018083(n)-A018065(n)`
-/

namespace A018081.P9025059548087097274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018063 n + (A018083 n - A018065 n)

end

end A018081.P9025059548087097274

namespace A018081

/-- `A018063(n)+A018083(n)-A018065(n)` -/
def P9025059548087097274.Spec : Prop :=
  ∀ n, P9025059548087097274.a n = A018081 n

/-- Found by the tactic `unfold_references`. -/
theorem P9025059548087097274.correct : P9025059548087097274.Spec := by
  intro n
  simp only [A018081, Nat.add_sub_cancel, A018081.P9025059548087097274.a, A018081.P4755878940651221397.a, A018063, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A018083, A018083.P16938260605876087660.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018081

/-! ## A018081.P7562000971013846017

`A018083(n)+A018084(n)-A018086(n)`
-/

namespace A018081.P7562000971013846017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018083 n + (A018084 n - A018086 n)

end

end A018081.P7562000971013846017

namespace A018081

/-- `A018083(n)+A018084(n)-A018086(n)` -/
def P7562000971013846017.Spec : Prop :=
  ∀ n, P7562000971013846017.a n = A018081 n

/-- Found by the tactic `unfold_references`. -/
theorem P7562000971013846017.correct : P7562000971013846017.Spec := by
  intro n
  simp only [A018081, Nat.add_sub_cancel, A018081.P7562000971013846017.a, A018081.P4755878940651221397.a, A018083, A018083.P16938260605876087660.a, A018084, A018084.P17169660407450006236.a, A018086, A018086.P14049671221435333370.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018081

/-! ## A018081.P5533844092177808368

`ceil(sqrt(A017945(n))-A046978(n)²)`
-/

namespace A018081.P5533844092177808368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A017945 n : ℝ) - (A046978 n ^ 2 : ℝ)⌉

end

end A018081.P5533844092177808368

namespace A018081

/-- `ceil(sqrt(A017945(n))-A046978(n)²)` -/
def P5533844092177808368.Spec : Prop :=
  ∀ n, P5533844092177808368.a n = A018081 n

end A018081

/-! ## A018081.P3415829289810953691

`A018083(n)-A000035(A077043(n))`
-/

namespace A018081.P3415829289810953691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018083 n - A000035 (A077043 n).toNat

end

end A018081.P3415829289810953691

namespace A018081

/-- `A018083(n)-A000035(A077043(n))` -/
def P3415829289810953691.Spec : Prop :=
  ∀ n, P3415829289810953691.a n = A018081 n

end A018081

/-!
# A018082: Powers of fourth root of 13 rounded to nearest integer.

The programs for A018082, the canonical program `A018082.P16674709508726984476` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018082 has offset 0).

The definition of A018082 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 360 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018082.P16674709508726984476

`round(13^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018082

/-- `round(13^(n/4))` -/
def P16674709508726984476.Spec : Prop :=
  ∀ n, P16674709508726984476.a n = A018082 n

theorem P16674709508726984476.correct : P16674709508726984476.Spec := by
  intro n
  simp only [A018082]

end A018082

/-! ## A018082.P8547867410679372270

`ceil(A017943(n)/A018083(n))`
-/

namespace A018082.P8547867410679372270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A017943 n : ℚ) / (A018083 n : ℚ)⌉

end

end A018082.P8547867410679372270

namespace A018082

/-- `ceil(A017943(n)/A018083(n))` -/
def P8547867410679372270.Spec : Prop :=
  ∀ n, P8547867410679372270.a n = A018082 n

end A018082

/-! ## A018082.P8720639152341607356

`ceil(A017945(n)/A018083(n))`
-/

namespace A018082.P8720639152341607356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A017945 n : ℚ) / (A018083 n : ℚ)⌉

end

end A018082.P8720639152341607356

namespace A018082

/-- `ceil(A017945(n)/A018083(n))` -/
def P8720639152341607356.Spec : Prop :=
  ∀ n, P8720639152341607356.a n = A018082 n

end A018082

/-! ## A018082.P9925920128557414091

`ceil(A018083(2*n)/A018083(n))`
-/

namespace A018082.P9925920128557414091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018083 (2 * n) : ℚ) / (A018083 n : ℚ)⌉

end

end A018082.P9925920128557414091

namespace A018082

/-- `ceil(A018083(2*n)/A018083(n))` -/
def P9925920128557414091.Spec : Prop :=
  ∀ n, P9925920128557414091.a n = A018082 n

end A018082

/-! ## A018082.P9092907439064507141

`A298538(A120549(n))`
-/

namespace A018082.P9092907439064507141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298538 (A120549 n).toNat

end

end A018082.P9092907439064507141

namespace A018082

/-- `A298538(A120549(n))` -/
def P9092907439064507141.Spec : Prop :=
  ∀ n, P9092907439064507141.a n = A018082 n

end A018082

/-!
# A018083: Powers of fourth root of 13 rounded up.

The programs for A018083, the canonical program `A018083.P16938260605876087660` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018083 has offset 0).

The definition of A018083 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 360 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018083.P232082608403167917

`ceil(13^(n/4))`
-/

namespace A018083.P232082608403167917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(13 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉

end

end A018083.P232082608403167917

namespace A018083

/-- `ceil(13^(n/4))` -/
def P232082608403167917.Spec : Prop :=
  ∀ n, P232082608403167917.a n = A018083 n

end A018083

/-! ## A018083.P16938260605876087660

`A166486(n)+A018081(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018083

/-- `A166486(n)+A018081(n)` -/
def P16938260605876087660.Spec : Prop :=
  ∀ n, P16938260605876087660.a n = A018083 n

theorem P16938260605876087660.correct : P16938260605876087660.Spec := by
  intro n
  simp only [A018083]

end A018083

/-! ## A018083.P17371334355629541909

`A018065(n)+A018081(n)-A018063(n)`
-/

namespace A018083.P17371334355629541909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018065 n + (A018081 n - A018063 n)

end

end A018083.P17371334355629541909

namespace A018083

/-- `A018065(n)+A018081(n)-A018063(n)` -/
def P17371334355629541909.Spec : Prop :=
  ∀ n, P17371334355629541909.a n = A018083 n

/-- Found by the tactic `unfold_references`. -/
theorem P17371334355629541909.correct : P17371334355629541909.Spec := by
  intro n
  simp only [A018083, Nat.add_sub_cancel, A018083.P17371334355629541909.a, A018083.P16938260605876087660.a, A018063, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A018081, A018081.P4755878940651221397.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018083

/-! ## A018083.P3191806770071446766

`A018081(n)+A018101(n)-A018099(n)`
-/

namespace A018083.P3191806770071446766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018081 n + (A018101 n - A018099 n)

end

end A018083.P3191806770071446766

namespace A018083

/-- `A018081(n)+A018101(n)-A018099(n)` -/
def P3191806770071446766.Spec : Prop :=
  ∀ n, P3191806770071446766.a n = A018083 n

/-- Found by the tactic `unfold_references`. -/
theorem P3191806770071446766.correct : P3191806770071446766.Spec := by
  intro n
  simp only [A018083, Nat.add_sub_cancel, A018083.P3191806770071446766.a, A018083.P16938260605876087660.a, A018081, A018081.P4755878940651221397.a, A018099, A018099.P4236248226109878105.a, A018101, A018101.P8812853209003547044.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018083

/-! ## A018083.P5529567887848815057

`A018081(n)+A000035(A077043(n))`
-/

namespace A018083.P5529567887848815057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018081 n + A000035 (A077043 n).toNat

end

end A018083.P5529567887848815057

namespace A018083

/-- `A018081(n)+A000035(A077043(n))` -/
def P5529567887848815057.Spec : Prop :=
  ∀ n, P5529567887848815057.a n = A018083 n

end A018083

/-!
# A018084: Powers of fourth root of 14 rounded down.

The programs for A018084, the canonical program `A018084.P17169660407450006236` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018084 has offset 0).

The definition of A018084 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 350 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018084.P17169660407450006236

`floor(14^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018084

/-- `floor(14^(n/4))` -/
def P17169660407450006236.Spec : Prop :=
  ∀ n, P17169660407450006236.a n = A018084 n

theorem P17169660407450006236.correct : P17169660407450006236.Spec := by
  intro n
  simp only [A018084]

end A018084

/-! ## A018084.P3692560055594524851

`A018086(n)-(ceil(n/4)-floor(n/4))`
-/

namespace A018084.P3692560055594524851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018086 n - (⌈(n : ℚ) / 4⌉ - ⌊(n : ℚ) / 4⌋)

end

end A018084.P3692560055594524851

namespace A018084

/-- `A018086(n)-(ceil(n/4)-floor(n/4))` -/
def P3692560055594524851.Spec : Prop :=
  ∀ n, P3692560055594524851.a n = A018084 n

/-- Found by the tactic `unfold_references`. -/
theorem P3692560055594524851.correct : P3692560055594524851.Spec := by
  intro n
  simp only [A018084, Nat.add_sub_cancel, A018084.P3692560055594524851.a, A018084.P17169660407450006236.a, A018086, A018086.P14049671221435333370.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018084

/-! ## A018084.P7735228249104201831

`A018063(n)+A018086(n)-A018065(n)`
-/

namespace A018084.P7735228249104201831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018063 n + (A018086 n - A018065 n)

end

end A018084.P7735228249104201831

namespace A018084

/-- `A018063(n)+A018086(n)-A018065(n)` -/
def P7735228249104201831.Spec : Prop :=
  ∀ n, P7735228249104201831.a n = A018084 n

/-- Found by the tactic `unfold_references`. -/
theorem P7735228249104201831.correct : P7735228249104201831.Spec := by
  intro n
  simp only [A018084, Nat.add_sub_cancel, A018084.P7735228249104201831.a, A018084.P17169660407450006236.a, A018063, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A018086, A018086.P14049671221435333370.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018084

/-! ## A018084.P17450060190224292346

`A018072(n)+A018086(n)-A018074(n)`
-/

namespace A018084.P17450060190224292346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018072 n + (A018086 n - A018074 n)

end

end A018084.P17450060190224292346

namespace A018084

/-- `A018072(n)+A018086(n)-A018074(n)` -/
def P17450060190224292346.Spec : Prop :=
  ∀ n, P17450060190224292346.a n = A018084 n

/-- Found by the tactic `unfold_references`. -/
theorem P17450060190224292346.correct : P17450060190224292346.Spec := by
  intro n
  simp only [A018084, Nat.add_sub_cancel, A018084.P17450060190224292346.a, A018084.P17169660407450006236.a, A018072, A018072.P17045503792565000917.a, A018074, A018074.P3627246100912372173.a, A018086, A018086.P14049671221435333370.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018084

/-! ## A018084.P6851833846608732181

`A018075(n)+A018086(n)-A018077(n)`
-/

namespace A018084.P6851833846608732181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018075 n + (A018086 n - A018077 n)

end

end A018084.P6851833846608732181

namespace A018084

/-- `A018075(n)+A018086(n)-A018077(n)` -/
def P6851833846608732181.Spec : Prop :=
  ∀ n, P6851833846608732181.a n = A018084 n

/-- Found by the tactic `unfold_references`. -/
theorem P6851833846608732181.correct : P6851833846608732181.Spec := by
  intro n
  simp only [A018084, Nat.add_sub_cancel, A018084.P6851833846608732181.a, A018084.P17169660407450006236.a, A018075, A018075.P11047111669678635786.a, A018077, A018077.P10293243021085696785.a, A018086, A018086.P14049671221435333370.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018084

/-!
# A018085: Powers of fourth root of 14 rounded to nearest integer.

The programs for A018085, the canonical program `A018085.P14192843371343894989` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018085 has offset 0).

The definition of A018085 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 350 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018085.P14192843371343894989

`round(14^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018085

/-- `round(14^(n/4))` -/
def P14192843371343894989.Spec : Prop :=
  ∀ n, P14192843371343894989.a n = A018085 n

theorem P14192843371343894989.correct : P14192843371343894989.Spec := by
  intro n
  simp only [A018085]

end A018085

/-! ## A018085.P13984276937931705193

`ceil(A017946(n)/A018086(n))`
-/

namespace A018085.P13984276937931705193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A017946 n : ℚ) / (A018086 n : ℚ)⌉

end

end A018085.P13984276937931705193

namespace A018085

/-- `ceil(A017946(n)/A018086(n))` -/
def P13984276937931705193.Spec : Prop :=
  ∀ n, P13984276937931705193.a n = A018085 n

end A018085

/-! ## A018085.P8046468242414312018

`ceil(A017948(n)/A018086(n))`
-/

namespace A018085.P8046468242414312018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A017948 n : ℚ) / (A018086 n : ℚ)⌉

end

end A018085.P8046468242414312018

namespace A018085

/-- `ceil(A017948(n)/A018086(n))` -/
def P8046468242414312018.Spec : Prop :=
  ∀ n, P8046468242414312018.a n = A018085 n

end A018085

/-! ## A018085.P2728257045978246813

`ceil(A018086(2*n)/A018086(n))`
-/

namespace A018085.P2728257045978246813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018086 (2 * n) : ℚ) / (A018086 n : ℚ)⌉

end

end A018085.P2728257045978246813

namespace A018085

/-- `ceil(A018086(2*n)/A018086(n))` -/
def P2728257045978246813.Spec : Prop :=
  ∀ n, P2728257045978246813.a n = A018085 n

end A018085

/-! ## A018085.P16438586920840118569

`A073188(A005317(n))`
-/

namespace A018085.P16438586920840118569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073188 (A005317 n).toNat

end

end A018085.P16438586920840118569

namespace A018085

/-- `A073188(A005317(n))` -/
def P16438586920840118569.Spec : Prop :=
  ∀ n, P16438586920840118569.a n = A018085 n

end A018085

/-!
# A018086: Powers of fourth root of 14 rounded up.

The programs for A018086, the canonical program `A018086.P14049671221435333370` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018086 has offset 0).

The definition of A018086 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 350 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018086.P1102486996229609505

`ceil(14^(n/4))`
-/

namespace A018086.P1102486996229609505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(14 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉

end

end A018086.P1102486996229609505

namespace A018086

/-- `ceil(14^(n/4))` -/
def P1102486996229609505.Spec : Prop :=
  ∀ n, P1102486996229609505.a n = A018086 n

end A018086

/-! ## A018086.P14049671221435333370

`A166486(n)+A018084(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018086

/-- `A166486(n)+A018084(n)` -/
def P14049671221435333370.Spec : Prop :=
  ∀ n, P14049671221435333370.a n = A018086 n

theorem P14049671221435333370.correct : P14049671221435333370.Spec := by
  intro n
  simp only [A018086]

end A018086

/-! ## A018086.P17730505781505854947

`A018084(n)+char[A098180(n)]`
-/

namespace A018086.P17730505781505854947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098180 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018084 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A018086.P17730505781505854947

namespace A018086

/-- `A018084(n)+char[A098180(n)]` -/
def P17730505781505854947.Spec : Prop :=
  ∀ n, P17730505781505854947.a n = A018086 n

end A018086

/-! ## A018086.P5412931620344556223

`A018084(n)+A004525(n)%2`
-/

namespace A018086.P5412931620344556223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018084 n + Int.tmod (A004525 n) 2

end

end A018086.P5412931620344556223

namespace A018086

/-- `A018084(n)+A004525(n)%2` -/
def P5412931620344556223.Spec : Prop :=
  ∀ n, P5412931620344556223.a n = A018086 n

end A018086

/-! ## A018086.P3796064329690647788

`A018065(n)+A018084(n)-A018063(n)`
-/

namespace A018086.P3796064329690647788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018065 n + (A018084 n - A018063 n)

end

end A018086.P3796064329690647788

namespace A018086

/-- `A018065(n)+A018084(n)-A018063(n)` -/
def P3796064329690647788.Spec : Prop :=
  ∀ n, P3796064329690647788.a n = A018086 n

/-- Found by the tactic `unfold_references`. -/
theorem P3796064329690647788.correct : P3796064329690647788.Spec := by
  intro n
  simp only [A018086, Nat.add_sub_cancel, A018086.P3796064329690647788.a, A018086.P14049671221435333370.a, A018063, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A018084, A018084.P17169660407450006236.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018086

/-! ## A018086.P9568456112492902248

`A018084(n)+A018101(n)-A018099(n)`
-/

namespace A018086.P9568456112492902248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018084 n + (A018101 n - A018099 n)

end

end A018086.P9568456112492902248

namespace A018086

/-- `A018084(n)+A018101(n)-A018099(n)` -/
def P9568456112492902248.Spec : Prop :=
  ∀ n, P9568456112492902248.a n = A018086 n

/-- Found by the tactic `unfold_references`. -/
theorem P9568456112492902248.correct : P9568456112492902248.Spec := by
  intro n
  simp only [A018086, Nat.add_sub_cancel, A018086.P9568456112492902248.a, A018086.P14049671221435333370.a, A018084, A018084.P17169660407450006236.a, A018099, A018099.P4236248226109878105.a, A018101, A018101.P8812853209003547044.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018086

/-!
# A018087: Powers of fourth root of 15 rounded down.

The programs for A018087, the canonical program `A018087.P17454763579600374980` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018087 has offset 0).

The definition of A018087 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 341 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018087.P17454763579600374980

`floor(15^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018087

/-- `floor(15^(n/4))` -/
def P17454763579600374980.Spec : Prop :=
  ∀ n, P17454763579600374980.a n = A018087 n

theorem P17454763579600374980.correct : P17454763579600374980.Spec := by
  intro n
  simp only [A018087]

end A018087

/-! ## A018087.P2674919799849537791

`A018089(n)-A166486(n)`
-/

namespace A018087.P2674919799849537791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018089 n - A166486 n

end

end A018087.P2674919799849537791

namespace A018087

/-- `A018089(n)-A166486(n)` -/
def P2674919799849537791.Spec : Prop :=
  ∀ n, P2674919799849537791.a n = A018087 n

/-- Found by the tactic `unfold_references`. -/
theorem P2674919799849537791.correct : P2674919799849537791.Spec := by
  intro n
  simp only [A018087, Nat.add_sub_cancel, A018087.P2674919799849537791.a, A018087.P17454763579600374980.a, A018089, A018089.P13846765686959543665.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018087

/-! ## A018087.P11143658359610995359

`A018089(n)-A004525(n)%2`
-/

namespace A018087.P11143658359610995359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018089 n - Int.tmod (A004525 n) 2

end

end A018087.P11143658359610995359

namespace A018087

/-- `A018089(n)-A004525(n)%2` -/
def P11143658359610995359.Spec : Prop :=
  ∀ n, P11143658359610995359.a n = A018087 n

end A018087

/-! ## A018087.P15022973486821924773

`A018089(n)-A000035(A004525(n))`
-/

namespace A018087.P15022973486821924773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018089 n - A000035 (A004525 n).toNat

end

end A018087.P15022973486821924773

namespace A018087

/-- `A018089(n)-A000035(A004525(n))` -/
def P15022973486821924773.Spec : Prop :=
  ∀ n, P15022973486821924773.a n = A018087 n

end A018087

/-! ## A018087.P5201135645522238139

`A018089(n)-A000035(A026741(n))`
-/

namespace A018087.P5201135645522238139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018089 n - A000035 (A026741 n).toNat

end

end A018087.P5201135645522238139

namespace A018087

/-- `A018089(n)-A000035(A026741(n))` -/
def P5201135645522238139.Spec : Prop :=
  ∀ n, P5201135645522238139.a n = A018087 n

end A018087

/-! ## A018087.P11300368830961619547

`A018089(n)-A000035(A317313(n))`
-/

namespace A018087.P11300368830961619547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018089 n - A000035 (A317313 n).toNat

end

end A018087.P11300368830961619547

namespace A018087

/-- `A018089(n)-A000035(A317313(n))` -/
def P11300368830961619547.Spec : Prop :=
  ∀ n, P11300368830961619547.a n = A018087 n

end A018087

/-! ## A018087.P3008308998455609158

`A018063(n)+A018089(n)-A018065(n)`
-/

namespace A018087.P3008308998455609158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018063 n + (A018089 n - A018065 n)

end

end A018087.P3008308998455609158

namespace A018087

/-- `A018063(n)+A018089(n)-A018065(n)` -/
def P3008308998455609158.Spec : Prop :=
  ∀ n, P3008308998455609158.a n = A018087 n

/-- Found by the tactic `unfold_references`. -/
theorem P3008308998455609158.correct : P3008308998455609158.Spec := by
  intro n
  simp only [A018087, Nat.add_sub_cancel, A018087.P3008308998455609158.a, A018087.P17454763579600374980.a, A018063, A018063.P10331666004157670674.a, A018065, A018065.P10127883038866742777.a, A018089, A018089.P13846765686959543665.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018087

/-!
# A018088: Powers of fourth root of 15 rounded to nearest integer.

The programs for A018088, the canonical program `A018088.P18234037345618883268` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018088 has offset 0).

The definition of A018088 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 341 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018088.P18234037345618883268

`round(15^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018088

/-- `round(15^(n/4))` -/
def P18234037345618883268.Spec : Prop :=
  ∀ n, P18234037345618883268.a n = A018088 n

theorem P18234037345618883268.correct : P18234037345618883268.Spec := by
  intro n
  simp only [A018088]

end A018088

/-! ## A018088.P7849626879932975695

`ceil(A017951(n)/ceil(15^(n/4)))`
-/

namespace A018088.P7849626879932975695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A017951 n : ℚ) / (⌈(15 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉ : ℚ)⌉

end

end A018088.P7849626879932975695

namespace A018088

/-- `ceil(A017951(n)/ceil(15^(n/4)))` -/
def P7849626879932975695.Spec : Prop :=
  ∀ n, P7849626879932975695.a n = A018088 n

end A018088

/-! ## A018088.P3739417948629715342

`ceil(A017949(n)/A018089(n))`
-/

namespace A018088.P3739417948629715342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A017949 n : ℚ) / (A018089 n : ℚ)⌉

end

end A018088.P3739417948629715342

namespace A018088

/-- `ceil(A017949(n)/A018089(n))` -/
def P3739417948629715342.Spec : Prop :=
  ∀ n, P3739417948629715342.a n = A018088 n

end A018088

/-! ## A018088.P18165331398704966254

`floor(sqrt(A018087(n)+A017949(n)))`
-/

namespace A018088.P18165331398704966254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A018087 n + A017949 n)

end

end A018088.P18165331398704966254

namespace A018088

/-- `floor(sqrt(A018087(n)+A017949(n)))` -/
def P18165331398704966254.Spec : Prop :=
  ∀ n, P18165331398704966254.a n = A018088 n

end A018088

/-! ## A018088.P1563539302364761266

`floor(sqrt(A018087(n)+A017951(n)))`
-/

namespace A018088.P1563539302364761266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A018087 n + A017951 n)

end

end A018088.P1563539302364761266

namespace A018088

/-- `floor(sqrt(A018087(n)+A017951(n)))` -/
def P1563539302364761266.Spec : Prop :=
  ∀ n, P1563539302364761266.a n = A018088 n

end A018088

/-! ## A018088.P14009393030099524959

`ceil(A018087(2*n)/A018089(n))`
-/

namespace A018088.P14009393030099524959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018087 (2 * n) : ℚ) / (A018089 n : ℚ)⌉

end

end A018088.P14009393030099524959

namespace A018088

/-- `ceil(A018087(2*n)/A018089(n))` -/
def P14009393030099524959.Spec : Prop :=
  ∀ n, P14009393030099524959.a n = A018088 n

end A018088

/-! ## A018088.P9055789419681291194

`ceil(A018089(2*n)/A018089(n))`
-/

namespace A018088.P9055789419681291194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A018089 (2 * n) : ℚ) / (A018089 n : ℚ)⌉

end

end A018088.P9055789419681291194

namespace A018088

/-- `ceil(A018089(2*n)/A018089(n))` -/
def P9055789419681291194.Spec : Prop :=
  ∀ n, P9055789419681291194.a n = A018088 n

end A018088

/-!
# A018089: Powers of fourth root of 15 rounded up.

The programs for A018089, the canonical program `A018089.P13846765686959543665` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018089 has offset 0).

The definition of A018089 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 341 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018089.P7154858902320548193

`ceil(15^(n/4))`
-/

namespace A018089.P7154858902320548193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(15 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉

end

end A018089.P7154858902320548193

namespace A018089

/-- `ceil(15^(n/4))` -/
def P7154858902320548193.Spec : Prop :=
  ∀ n, P7154858902320548193.a n = A018089 n

end A018089

/-! ## A018089.P13846765686959543665

`A166486(n)+A018087(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018089

/-- `A166486(n)+A018087(n)` -/
def P13846765686959543665.Spec : Prop :=
  ∀ n, P13846765686959543665.a n = A018089 n

theorem P13846765686959543665.correct : P13846765686959543665.Spec := by
  intro n
  simp only [A018089]

end A018089

/-! ## A018089.P2469045023260289477

`A018087(n)+A000035(A004525(n))`
-/

namespace A018089.P2469045023260289477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018087 n + A000035 (A004525 n).toNat

end

end A018089.P2469045023260289477

namespace A018089

/-- `A018087(n)+A000035(A004525(n))` -/
def P2469045023260289477.Spec : Prop :=
  ∀ n, P2469045023260289477.a n = A018089 n

end A018089

/-! ## A018089.P8107011453232963410

`A059841(A052938(n)*A059841(n))+A018087(n)`
-/

namespace A018089.P8107011453232963410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A052938 n * A059841 n).toNat + A018087 n

end

end A018089.P8107011453232963410

namespace A018089

/-- `A059841(A052938(n)*A059841(n))+A018087(n)` -/
def P8107011453232963410.Spec : Prop :=
  ∀ n, P8107011453232963410.a n = A018089 n

end A018089

/-! ## A018089.P12097131664341810319

`A018087(n)+A018101(n)-A018099(n)`
-/

namespace A018089.P12097131664341810319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018087 n + (A018101 n - A018099 n)

end

end A018089.P12097131664341810319

namespace A018089

/-- `A018087(n)+A018101(n)-A018099(n)` -/
def P12097131664341810319.Spec : Prop :=
  ∀ n, P12097131664341810319.a n = A018089 n

/-- Found by the tactic `unfold_references`. -/
theorem P12097131664341810319.correct : P12097131664341810319.Spec := by
  intro n
  simp only [A018089, Nat.add_sub_cancel, A018089.P12097131664341810319.a, A018089.P13846765686959543665.a, A018087, A018087.P17454763579600374980.a, A018099, A018099.P4236248226109878105.a, A018101, A018101.P8812853209003547044.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018089

/-! ## A018089.P16309459787220735150

`A059841(∑[A052938(n)])+A018087(n)`
-/

namespace A018089.P16309459787220735150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + A018087 n

end

end A018089.P16309459787220735150

namespace A018089

/-- `A059841(∑[A052938(n)])+A018087(n)` -/
def P16309459787220735150.Spec : Prop :=
  ∀ n, P16309459787220735150.a n = A018089 n

end A018089

/-! ## A018089.P3775326535444528117

`A059841(A052938(A052938(n²)))+A018087(n)`
-/

namespace A018089.P3775326535444528117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A052938 (A052938 (n ^ 2)).toNat).toNat + A018087 n

end

end A018089.P3775326535444528117

namespace A018089

/-- `A059841(A052938(A052938(n²)))+A018087(n)` -/
def P3775326535444528117.Spec : Prop :=
  ∀ n, P3775326535444528117.a n = A018089 n

end A018089

/-!
# A018090: Expansion of 1/((1-3*x)*(1-9*x)*(1-10*x)).

The programs for A018090, the canonical program `A018090.P11496031157990514494` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018090 has offset 0).

The definition of A018090 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+147x^2-270x^3))` (program `A018090.P11496031157990514494`, by `A018090.P11496031157990514494.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A018090.P11496031157990514494

`ogf(1/(1-22x+147x^2-270x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018090

/-- `ogf(1/(1-22x+147x^2-270x^3))` -/
def P11496031157990514494.Spec : Prop :=
  ∀ n, P11496031157990514494.a n = A018090 n

theorem P11496031157990514494.correct : P11496031157990514494.Spec := by
  intro n
  simp only [A018090]

end A018090

/-! ## A018090.P12180470080737213326

`19*a(n-1)-90*a(n-2)+3^n` with `a(0)=1, a(1)=22`
-/

namespace A018090.P12180470080737213326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 22] fun n a =>
  19 * a (n - 1) - 90 * a (n - 2) + (3 ^ n : ℤ)

end

end A018090.P12180470080737213326

namespace A018090

/-- `19*a(n-1)-90*a(n-2)+3^n` -/
def P12180470080737213326.Spec : Prop :=
  ∀ n, P12180470080737213326.a n = A018090 n

/-- Found by the tactic `generating_function`. -/
theorem P12180470080737213326.correct : P12180470080737213326.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018090, Nat.add_sub_cancel, A018090.P12180470080737213326.a, A018090.P11496031157990514494.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018090

/-! ## A018090.P1326386976659097226

`(6*10^(n+2)-7*9^(n+2)+3^(n+2))/42`
-/

namespace A018090.P1326386976659097226
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 * 10 ^ (n + 2) : ℤ) - (7 * 9 ^ (n + 2) : ℤ) + (3 ^ (n + 2) : ℤ) : ℚ) / 42

end

end A018090.P1326386976659097226

namespace A018090

/-- `(6*10^(n+2)-7*9^(n+2)+3^(n+2))/42` -/
def P1326386976659097226.Spec : Prop :=
  ∀ n, P1326386976659097226.a n = (A018090 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1326386976659097226.correct : P1326386976659097226.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018090, Nat.add_sub_cancel, A018090.P1326386976659097226.a, A018090.P11496031157990514494.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018090

/-! ## A018090.P18427125050668832506

`A016142(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A018090.P18427125050668832506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016142 n + 10 * a (n - 1)

end

end A018090.P18427125050668832506

namespace A018090

/-- `A016142(n)+10*a(n-1)` -/
def P18427125050668832506.Spec : Prop :=
  ∀ n, P18427125050668832506.a n = A018090 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18427125050668832506.correct : P18427125050668832506.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018090] [A018090.P18427125050668832506.a, A018090.P11496031157990514494.a] [A016142, A016142.P2605436109561722732.a]

end A018090

/-! ## A018090.P4815925952800550454

`2*A018069(n)-A018056(n)`
-/

namespace A018090.P4815925952800550454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A018069 n - A018056 n

end

end A018090.P4815925952800550454

namespace A018090

/-- `2*A018069(n)-A018056(n)` -/
def P4815925952800550454.Spec : Prop :=
  ∀ n, P4815925952800550454.a n = A018090 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4815925952800550454.correct : P4815925952800550454.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018090, Nat.add_sub_cancel, A018090.P4815925952800550454.a, A018090.P11496031157990514494.a, A018056, A018056.P17713825640660678899.a, A018069, A018069.P13104928307275191755.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 147, -270] [1, -20, 123, -216] [1, -42, 710, -6132, 28233, -64962, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 134, -240] [1, -21, 135, -243] [1, -42, 710, -6132, 28233, -64962, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 123, -216] [1, -22, 147, -270] [1, -42, 710, -6132, 28233, -64962, 58320] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A018090

/-! ## A018090.P6816081073272227794

`A016145(n+1)-A016142(n+1)`
-/

namespace A018090.P6816081073272227794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016145 (n + 1) - A016142 (n + 1)

end

end A018090.P6816081073272227794

namespace A018090

/-- `A016145(n+1)-A016142(n+1)` -/
def P6816081073272227794.Spec : Prop :=
  ∀ n, P6816081073272227794.a n = A018090 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6816081073272227794.correct : P6816081073272227794.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018090, Nat.add_sub_cancel, A018090.P6816081073272227794.a, A018090.P11496031157990514494.a, A016142, A016142.P2605436109561722732.a, A016145, A016145.P7602505323060837533.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -22, 147, -270] [1] [1, -22, 147, -270] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 30] [1, -9] [1, -22, 147, -270] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -12, 27] [1, -10] [1, -22, 147, -270] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A018090

/-!
# A018091: Expansion of 1/((1-3*x)*(1-9*x)*(1-11*x)).

The programs for A018091, the canonical program `A018091.P12651177346172551002` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018091 has offset 0).

The definition of A018091 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+159x^2-297x^3))` (program `A018091.P12651177346172551002`, by `A018091.P12651177346172551002.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A018091.P12651177346172551002

`ogf(1/(1-23x+159x^2-297x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018091

/-- `ogf(1/(1-23x+159x^2-297x^3))` -/
def P12651177346172551002.Spec : Prop :=
  ∀ n, P12651177346172551002.a n = A018091 n

theorem P12651177346172551002.correct : P12651177346172551002.Spec := by
  intro n
  simp only [A018091]

end A018091

/-! ## A018091.P3203867766343799681

`20*a(n-1)-99*a(n-2)+3^n` with `a(0)=1, a(1)=23`
-/

namespace A018091.P3203867766343799681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 23] fun n a =>
  20 * a (n - 1) - 99 * a (n - 2) + (3 ^ n : ℤ)

end

end A018091.P3203867766343799681

namespace A018091

/-- `20*a(n-1)-99*a(n-2)+3^n` -/
def P3203867766343799681.Spec : Prop :=
  ∀ n, P3203867766343799681.a n = A018091 n

/-- Found by the tactic `generating_function`. -/
theorem P3203867766343799681.correct : P3203867766343799681.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018091, Nat.add_sub_cancel, A018091.P3203867766343799681.a, A018091.P12651177346172551002.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018091

/-! ## A018091.P3051611297241764910

`(3*11^(n+2)-4*9^(n+2)+3^(n+2))/48`
-/

namespace A018091.P3051611297241764910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 11 ^ (n + 2) : ℤ) - (4 * 9 ^ (n + 2) : ℤ) + (3 ^ (n + 2) : ℤ) : ℚ) / 48

end

end A018091.P3051611297241764910

namespace A018091

/-- `(3*11^(n+2)-4*9^(n+2)+3^(n+2))/48` -/
def P3051611297241764910.Spec : Prop :=
  ∀ n, P3051611297241764910.a n = (A018091 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3051611297241764910.correct : P3051611297241764910.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018091, Nat.add_sub_cancel, A018091.P3051611297241764910.a, A018091.P12651177346172551002.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018091

/-! ## A018091.P5917139985195747798

`A016190(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A018091.P5917139985195747798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016190 n + 3 * a (n - 1)

end

end A018091.P5917139985195747798

namespace A018091

/-- `A016190(n)+3*a(n-1)` -/
def P5917139985195747798.Spec : Prop :=
  ∀ n, P5917139985195747798.a n = A018091 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5917139985195747798.correct : P5917139985195747798.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018091] [A018091.P5917139985195747798.a, A018091.P12651177346172551002.a] [A016190, A016190.P9198965646890380271.a]

end A018091

/-! ## A018091.P11732970080022270675

`A016142(n)+12*a(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A018091.P11732970080022270675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016142 n + 12 * a (n - 1) - a (n - 1)

end

end A018091.P11732970080022270675

namespace A018091

/-- `A016142(n)+12*a(n-1)-a(n-1)` -/
def P11732970080022270675.Spec : Prop :=
  ∀ n, P11732970080022270675.a n = A018091 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11732970080022270675.correct : P11732970080022270675.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018091] [A018091.P11732970080022270675.a, A018091.P12651177346172551002.a] [A016142, A016142.P2605436109561722732.a]

end A018091

/-! ## A018091.P16572077456665744795

`a(n-1)+A161999(2*n+3)+2*a(n-1)` with `a(0)=1`
-/

namespace A018091.P16572077456665744795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A161999 (2 * n + 3) + 2 * a (n - 1))

end

end A018091.P16572077456665744795

namespace A018091

/-- `a(n-1)+A161999(2*n+3)+2*a(n-1)` -/
def P16572077456665744795.Spec : Prop :=
  ∀ n, P16572077456665744795.a n = A018091 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16572077456665744795.correct : P16572077456665744795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018091] [A018091.P16572077456665744795.a, A018091.P12651177346172551002.a] [A161999, A161999.P832693226404572067.a]

end A018091

/-!
# A018092: Expansion of 1/((1-3*x)*(1-9*x)*(1-12*x)).

The programs for A018092, the canonical program `A018092.P6580497311117903619` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018092 has offset 0).

The definition of A018092 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+171x^2-324x^3))` (program `A018092.P6580497311117903619`, by `A018092.P6580497311117903619.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A018092.P6580497311117903619

`ogf(1/(1-24x+171x^2-324x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018092

/-- `ogf(1/(1-24x+171x^2-324x^3))` -/
def P6580497311117903619.Spec : Prop :=
  ∀ n, P6580497311117903619.a n = A018092 n

theorem P6580497311117903619.correct : P6580497311117903619.Spec := by
  intro n
  simp only [A018092]

end A018092

/-! ## A018092.P18020260487620074051

`(32*4^n-27*3^n+1)*3^(n-1)/2`
-/

namespace A018092.P18020260487620074051
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((32 * 4 ^ n : ℤ) - (27 * 3 ^ n : ℤ) + 1 : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) / 2

end

end A018092.P18020260487620074051

namespace A018092

/-- `(32*4^n-27*3^n+1)*3^(n-1)/2` -/
def P18020260487620074051.Spec : Prop :=
  ∀ n, P18020260487620074051.a n = (A018092 n : ℚ)

end A018092

/-! ## A018092.P16612837315512449844

`24*a(n-1)-171*a(n-2)+324*a(n-3)` with `a(0)=1, a(1)=24, a(2)=405`
-/

namespace A018092.P16612837315512449844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 24, 405] fun n a =>
  24 * a (n - 1) - 171 * a (n - 2) + 324 * a (n - 3)

end

end A018092.P16612837315512449844

namespace A018092

/-- `24*a(n-1)-171*a(n-2)+324*a(n-3)` -/
def P16612837315512449844.Spec : Prop :=
  ∀ n, P16612837315512449844.a n = A018092 n

/-- Found by the tactic `generating_function`. -/
theorem P16612837315512449844.correct : P16612837315512449844.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A018092, Nat.add_sub_cancel, A018092.P16612837315512449844.a, A018092.P6580497311117903619.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A018092

/-! ## A018092.P9419573109236584316

`3^n*A016208(n)`
-/

namespace A018092.P9419573109236584316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A016208 n

end

end A018092.P9419573109236584316

namespace A018092

/-- `3^n*A016208(n)` -/
def P9419573109236584316.Spec : Prop :=
  ∀ n, P9419573109236584316.a n = A018092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9419573109236584316.correct : P9419573109236584316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018092] [A018092.P9419573109236584316.a, A018092.P6580497311117903619.a] [A016208, A016208.P12265354449877673901.a]

end A018092

/-! ## A018092.P5906822340735533910

`A016142(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A018092.P5906822340735533910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016142 n + 12 * a (n - 1)

end

end A018092.P5906822340735533910

namespace A018092

/-- `A016142(n)+12*a(n-1)` -/
def P5906822340735533910.Spec : Prop :=
  ∀ n, P5906822340735533910.a n = A018092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5906822340735533910.correct : P5906822340735533910.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018092] [A018092.P5906822340735533910.a, A018092.P6580497311117903619.a] [A016142, A016142.P2605436109561722732.a]

end A018092

/-! ## A018092.P8688457745356540972

`floor(A000244(n)/acot(A016208(n)))`
-/

namespace A018092.P8688457745356540972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000244 n : ℝ) / SequenceMachineLib.acot (A016208 n : ℝ)⌋

end

end A018092.P8688457745356540972

namespace A018092

/-- `floor(A000244(n)/acot(A016208(n)))` -/
def P8688457745356540972.Spec : Prop :=
  ∀ n, P8688457745356540972.a n = A018092 n

end A018092

/-! ## A018092.P5458125313793383021

`3*a(n-1)+∑[A255463(n)]*A000244(n)` with `a(0)=1`
-/

namespace A018092.P5458125313793383021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255463 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j) * A000244 n

end

end A018092.P5458125313793383021

namespace A018092

/-- `3*a(n-1)+∑[A255463(n)]*A000244(n)` -/
def P5458125313793383021.Spec : Prop :=
  ∀ n, P5458125313793383021.a n = A018092 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5458125313793383021.correct : P5458125313793383021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A018092] [A018092.P5458125313793383021.f1, A018092.P5458125313793383021.a, A018092.P6580497311117903619.a] [A000244, A000244.P17162167222172810417.a, A255463, A255463.P6563478060669698748.a]

end A018092

/-!
# A018093: Powers of fourth root of 17 rounded down.

The programs for A018093, the canonical program `A018093.P14036620867546097494` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018093 has offset 0).

The definition of A018093 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018093.P14036620867546097494

`floor(17^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018093

/-- `floor(17^(n/4))` -/
def P14036620867546097494.Spec : Prop :=
  ∀ n, P14036620867546097494.a n = A018093 n

theorem P14036620867546097494.correct : P14036620867546097494.Spec := by
  intro n
  simp only [A018093]

end A018093

/-! ## A018093.P1966297837508246722

`ceil(17^(n/4))-A166486(n)`
-/

namespace A018093.P1966297837508246722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(17 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉ - A166486 n

end

end A018093.P1966297837508246722

namespace A018093

/-- `ceil(17^(n/4))-A166486(n)` -/
def P1966297837508246722.Spec : Prop :=
  ∀ n, P1966297837508246722.a n = A018093 n

end A018093

/-! ## A018093.P13672505917688064513

`ceil(17^(n/4))-Δ[A057353(n)]`
-/

namespace A018093.P13672505917688064513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(17 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉ - (f1 (n + 1) - f1 n)

end

end A018093.P13672505917688064513

namespace A018093

/-- `ceil(17^(n/4))-Δ[A057353(n)]` -/
def P13672505917688064513.Spec : Prop :=
  ∀ n, P13672505917688064513.a n = A018093 n

end A018093

/-! ## A018093.P16480069778334257827

`A018075(n)+A018095(n)-A018077(n)`
-/

namespace A018093.P16480069778334257827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018075 n + (A018095 n - A018077 n)

end

end A018093.P16480069778334257827

namespace A018093

/-- `A018075(n)+A018095(n)-A018077(n)` -/
def P16480069778334257827.Spec : Prop :=
  ∀ n, P16480069778334257827.a n = A018093 n

/-- Found by the tactic `unfold_references`. -/
theorem P16480069778334257827.correct : P16480069778334257827.Spec := by
  intro n
  simp only [A018093, Nat.add_sub_cancel, A018093.P16480069778334257827.a, A018093.P14036620867546097494.a, A018075, A018075.P11047111669678635786.a, A018077, A018077.P10293243021085696785.a, A018095, A018095.P14089529475957644628.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018093

/-! ## A018093.P8255087481944201160

`A018078(n)+A018095(n)-A018080(n)`
-/

namespace A018093.P8255087481944201160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018078 n + (A018095 n - A018080 n)

end

end A018093.P8255087481944201160

namespace A018093

/-- `A018078(n)+A018095(n)-A018080(n)` -/
def P8255087481944201160.Spec : Prop :=
  ∀ n, P8255087481944201160.a n = A018093 n

/-- Found by the tactic `unfold_references`. -/
theorem P8255087481944201160.correct : P8255087481944201160.Spec := by
  intro n
  simp only [A018093, Nat.add_sub_cancel, A018093.P8255087481944201160.a, A018093.P14036620867546097494.a, A018078, A018078.P5495665511050030366.a, A018080, A018080.P3905317944633213150.a, A018095, A018095.P14089529475957644628.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018093

/-! ## A018093.P7844049558452434532

`A018095(n)+A018108(n)-A018110(n)`
-/

namespace A018093.P7844049558452434532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018095 n + (A018108 n - A018110 n)

end

end A018093.P7844049558452434532

namespace A018093

/-- `A018095(n)+A018108(n)-A018110(n)` -/
def P7844049558452434532.Spec : Prop :=
  ∀ n, P7844049558452434532.a n = A018093 n

/-- Found by the tactic `unfold_references`. -/
theorem P7844049558452434532.correct : P7844049558452434532.Spec := by
  intro n
  simp only [A018093, Nat.add_sub_cancel, A018093.P7844049558452434532.a, A018093.P14036620867546097494.a, A018095, A018095.P14089529475957644628.a, A018108, A018108.P6337244509870454910.a, A018110, A018110.P6128057492059747435.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018093

/-!
# A018094: Powers of fourth root of 17 rounded to nearest integer.

The programs for A018094, the canonical program `A018094.P7089206949465162185` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018094 has offset 0).

The definition of A018094 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018094.P7089206949465162185

`round(17^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018094

/-- `round(17^(n/4))` -/
def P7089206949465162185.Spec : Prop :=
  ∀ n, P7089206949465162185.a n = A018094 n

theorem P7089206949465162185.correct : P7089206949465162185.Spec := by
  intro n
  simp only [A018094]

end A018094

/-! ## A018094.P15650581992595730887

`floor(A017955(n)/A018093(n))`
-/

namespace A018094.P15650581992595730887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A017955 n : ℚ) / (A018093 n : ℚ)⌋

end

end A018094.P15650581992595730887

namespace A018094

/-- `floor(A017955(n)/A018093(n))` -/
def P15650581992595730887.Spec : Prop :=
  ∀ n, P15650581992595730887.a n = A018094 n

end A018094

/-! ## A018094.P14046429808123616432

`floor(A017957(n)/A018093(n))`
-/

namespace A018094.P14046429808123616432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A017957 n : ℚ) / (A018093 n : ℚ)⌋

end

end A018094.P14046429808123616432

namespace A018094

/-- `floor(A017957(n)/A018093(n))` -/
def P14046429808123616432.Spec : Prop :=
  ∀ n, P14046429808123616432.a n = A018094 n

end A018094

/-! ## A018094.P5156592251795599730

`floor(A018093(2*n)/A018093(n))`
-/

namespace A018094.P5156592251795599730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018093 (2 * n) : ℚ) / (A018093 n : ℚ)⌋

end

end A018094.P5156592251795599730

namespace A018094

/-- `floor(A018093(2*n)/A018093(n))` -/
def P5156592251795599730.Spec : Prop :=
  ∀ n, P5156592251795599730.a n = A018094 n

end A018094

/-!
# A018095: Powers of fourth root of 17 rounded up.

The programs for A018095, the canonical program `A018095.P14089529475957644628` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018095 has offset 0).

The definition of A018095 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018095.P6720803758695594506

`ceil(17^(n/4))`
-/

namespace A018095.P6720803758695594506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(17 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉

end

end A018095.P6720803758695594506

namespace A018095

/-- `ceil(17^(n/4))` -/
def P6720803758695594506.Spec : Prop :=
  ∀ n, P6720803758695594506.a n = A018095 n

end A018095

/-! ## A018095.P14089529475957644628

`A166486(n)+A018093(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018095

/-- `A166486(n)+A018093(n)` -/
def P14089529475957644628.Spec : Prop :=
  ∀ n, P14089529475957644628.a n = A018095 n

theorem P14089529475957644628.correct : P14089529475957644628.Spec := by
  intro n
  simp only [A018095]

end A018095

/-! ## A018095.P15088802851600095413

`A018093(n)+Δ[A057353(n)]`
-/

namespace A018095.P15088802851600095413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018093 n + (f1 (n + 1) - f1 n)

end

end A018095.P15088802851600095413

namespace A018095

/-- `A018093(n)+Δ[A057353(n)]` -/
def P15088802851600095413.Spec : Prop :=
  ∀ n, P15088802851600095413.a n = A018095 n

end A018095

/-! ## A018095.P13420154906215289427

`A018093(n)+A018101(n)-A018099(n)`
-/

namespace A018095.P13420154906215289427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018093 n + (A018101 n - A018099 n)

end

end A018095.P13420154906215289427

namespace A018095

/-- `A018093(n)+A018101(n)-A018099(n)` -/
def P13420154906215289427.Spec : Prop :=
  ∀ n, P13420154906215289427.a n = A018095 n

/-- Found by the tactic `unfold_references`. -/
theorem P13420154906215289427.correct : P13420154906215289427.Spec := by
  intro n
  simp only [A018095, Nat.add_sub_cancel, A018095.P13420154906215289427.a, A018095.P14089529475957644628.a, A018093, A018093.P14036620867546097494.a, A018099, A018099.P4236248226109878105.a, A018101, A018101.P8812853209003547044.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018095

/-! ## A018095.P4508104016768600221

`A018093(n)+A018110(n)-A018108(n)`
-/

namespace A018095.P4508104016768600221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018093 n + (A018110 n - A018108 n)

end

end A018095.P4508104016768600221

namespace A018095

/-- `A018093(n)+A018110(n)-A018108(n)` -/
def P4508104016768600221.Spec : Prop :=
  ∀ n, P4508104016768600221.a n = A018095 n

/-- Found by the tactic `unfold_references`. -/
theorem P4508104016768600221.correct : P4508104016768600221.Spec := by
  intro n
  simp only [A018095, Nat.add_sub_cancel, A018095.P4508104016768600221.a, A018095.P14089529475957644628.a, A018093, A018093.P14036620867546097494.a, A018108, A018108.P6337244509870454910.a, A018110, A018110.P6128057492059747435.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018095

/-!
# A018096: Powers of fourth root of 18 rounded down.

The programs for A018096, the canonical program `A018096.P153842857525541908` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018096 has offset 0).

The definition of A018096 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 319 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018096.P153842857525541908

`floor(18^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018096

/-- `floor(18^(n/4))` -/
def P153842857525541908.Spec : Prop :=
  ∀ n, P153842857525541908.a n = A018096 n

theorem P153842857525541908.correct : P153842857525541908.Spec := by
  intro n
  simp only [A018096]

end A018096

/-! ## A018096.P10780736845007659095

`A018098(n)-A166486(n)`
-/

namespace A018096.P10780736845007659095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018098 n - A166486 n

end

end A018096.P10780736845007659095

namespace A018096

/-- `A018098(n)-A166486(n)` -/
def P10780736845007659095.Spec : Prop :=
  ∀ n, P10780736845007659095.a n = A018096 n

end A018096

/-! ## A018096.P14637602250003959929

`A018098(n)-A000035(A004525(n))`
-/

namespace A018096.P14637602250003959929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018098 n - A000035 (A004525 n).toNat

end

end A018096.P14637602250003959929

namespace A018096

/-- `A018098(n)-A000035(A004525(n))` -/
def P14637602250003959929.Spec : Prop :=
  ∀ n, P14637602250003959929.a n = A018096 n

/-- Found by the tactic `unfold_references`. -/
theorem P14637602250003959929.correct : P14637602250003959929.Spec := by
  intro n
  simp only [A018096, Nat.add_sub_cancel, A018096.P14637602250003959929.a, A018096.P153842857525541908.a, A000035, A000035.P2023072528413494694.a, A004525, A004525.P4158271949796742323.a, A018098, A018098.P6010162774408419816.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018096

/-! ## A018096.P13874410846378756672

`A018098(n)-A000035(A026741(n))`
-/

namespace A018096.P13874410846378756672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018098 n - A000035 (A026741 n).toNat

end

end A018096.P13874410846378756672

namespace A018096

/-- `A018098(n)-A000035(A026741(n))` -/
def P13874410846378756672.Spec : Prop :=
  ∀ n, P13874410846378756672.a n = A018096 n

end A018096

/-! ## A018096.P3629986081066794303

`A018098(n)+A018105(n)-A018107(n)`
-/

namespace A018096.P3629986081066794303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018098 n + (A018105 n - A018107 n)

end

end A018096.P3629986081066794303

namespace A018096

/-- `A018098(n)+A018105(n)-A018107(n)` -/
def P3629986081066794303.Spec : Prop :=
  ∀ n, P3629986081066794303.a n = A018096 n

end A018096

/-!
# A018097: Powers of fourth root of 18 rounded to nearest integer.

The programs for A018097, the canonical program `A018097.P8047196703899382887` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018097 has offset 0).

The definition of A018097 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 319 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018097.P8047196703899382887

`round(18^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018097

/-- `round(18^(n/4))` -/
def P8047196703899382887.Spec : Prop :=
  ∀ n, P8047196703899382887.a n = A018097 n

theorem P8047196703899382887.correct : P8047196703899382887.Spec := by
  intro n
  simp only [A018097]

end A018097

/-! ## A018097.P11922807464378787856

`ceil(ceil(18^(n/2))/A018098(n))`
-/

namespace A018097.P11922807464378787856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(⌈(18 : ℝ) ^ ((n : ℚ) / 2 : ℝ)⌉ : ℚ) / (A018098 n : ℚ)⌉

end

end A018097.P11922807464378787856

namespace A018097

/-- `ceil(ceil(18^(n/2))/A018098(n))` -/
def P11922807464378787856.Spec : Prop :=
  ∀ n, P11922807464378787856.a n = A018097 n

end A018097

/-! ## A018097.P13931290557111628405

`floor(A017958(n)/A018096(n))`
-/

namespace A018097.P13931290557111628405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A017958 n : ℚ) / (A018096 n : ℚ)⌋

end

end A018097.P13931290557111628405

namespace A018097

/-- `floor(A017958(n)/A018096(n))` -/
def P13931290557111628405.Spec : Prop :=
  ∀ n, P13931290557111628405.a n = A018097 n

end A018097

/-! ## A018097.P1664285989655617177

`floor(A017960(n)/A018096(n))`
-/

namespace A018097.P1664285989655617177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A017960 n : ℚ) / (A018096 n : ℚ)⌋

end

end A018097.P1664285989655617177

namespace A018097

/-- `floor(A017960(n)/A018096(n))` -/
def P1664285989655617177.Spec : Prop :=
  ∀ n, P1664285989655617177.a n = A018097 n

end A018097

/-! ## A018097.P8905666326801494876

`floor(A018096(2*n)/A018096(n))`
-/

namespace A018097.P8905666326801494876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018096 (2 * n) : ℚ) / (A018096 n : ℚ)⌋

end

end A018097.P8905666326801494876

namespace A018097

/-- `floor(A018096(2*n)/A018096(n))` -/
def P8905666326801494876.Spec : Prop :=
  ∀ n, P8905666326801494876.a n = A018097 n

end A018097

/-!
# A018098: Powers of fourth root of 18 rounded up.

The programs for A018098, the canonical program `A018098.P6010162774408419816` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018098 has offset 0).

The definition of A018098 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 319 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018098.P12009549579246880685

`ceil(18^(n/4))`
-/

namespace A018098.P12009549579246880685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(18 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌉

end

end A018098.P12009549579246880685

namespace A018098

/-- `ceil(18^(n/4))` -/
def P12009549579246880685.Spec : Prop :=
  ∀ n, P12009549579246880685.a n = A018098 n

end A018098

/-! ## A018098.P14835819963162780302

`A166486(n)+floor(18^(n/4))`
-/

namespace A018098.P14835819963162780302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166486 n + ⌊(18 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌋

end

end A018098.P14835819963162780302

namespace A018098

/-- `A166486(n)+floor(18^(n/4))` -/
def P14835819963162780302.Spec : Prop :=
  ∀ n, P14835819963162780302.a n = A018098 n

end A018098

/-! ## A018098.P7098223570116660742

`A000035(A004525(n))+floor(18^(n/4))`
-/

namespace A018098.P7098223570116660742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A004525 n).toNat + ⌊(18 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌋

end

end A018098.P7098223570116660742

namespace A018098

/-- `A000035(A004525(n))+floor(18^(n/4))` -/
def P7098223570116660742.Spec : Prop :=
  ∀ n, P7098223570116660742.a n = A018098 n

/-- Found by the tactic `unfold_references`. -/
theorem P7098223570116660742.correct : P7098223570116660742.Spec := by
  intro n
  simp only [A018098, Nat.add_sub_cancel, A018098.P7098223570116660742.a, A018098.P6010162774408419816.a, A000035, A000035.P2023072528413494694.a, A004525, A004525.P4158271949796742323.a, A018096, A018096.P153842857525541908.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018098

/-! ## A018098.P16229065087785496275

`A000035(A026741(n))+floor(18^(n/4))`
-/

namespace A018098.P16229065087785496275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A026741 n).toNat + ⌊(18 : ℝ) ^ ((n : ℚ) / 4 : ℝ)⌋

end

end A018098.P16229065087785496275

namespace A018098

/-- `A000035(A026741(n))+floor(18^(n/4))` -/
def P16229065087785496275.Spec : Prop :=
  ∀ n, P16229065087785496275.a n = A018098 n

end A018098

/-! ## A018098.P6010162774408419816

`A018096(n)+A000035(A004525(n))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A018098

/-- `A018096(n)+A000035(A004525(n))` -/
def P6010162774408419816.Spec : Prop :=
  ∀ n, P6010162774408419816.a n = A018098 n

theorem P6010162774408419816.correct : P6010162774408419816.Spec := by
  intro n
  simp only [A018098]

end A018098

/-! ## A018098.P15350020137716982681

`A018096(n)+A000035(A026741(n))`
-/

namespace A018098.P15350020137716982681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018096 n + A000035 (A026741 n).toNat

end

end A018098.P15350020137716982681

namespace A018098

/-- `A018096(n)+A000035(A026741(n))` -/
def P15350020137716982681.Spec : Prop :=
  ∀ n, P15350020137716982681.a n = A018098 n

end A018098

/-! ## A018098.P7659486368290940848

`A018095(n)+A018096(n)-A018093(n)`
-/

namespace A018098.P7659486368290940848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018095 n + (A018096 n - A018093 n)

end

end A018098.P7659486368290940848

namespace A018098

/-- `A018095(n)+A018096(n)-A018093(n)` -/
def P7659486368290940848.Spec : Prop :=
  ∀ n, P7659486368290940848.a n = A018098 n

end A018098

/-! ## A018098.P6284090080819591249

`A018096(n)+A018110(n)-A018108(n)`
-/

namespace A018098.P6284090080819591249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018096 n + (A018110 n - A018108 n)

end

end A018098.P6284090080819591249

namespace A018098

/-- `A018096(n)+A018110(n)-A018108(n)` -/
def P6284090080819591249.Spec : Prop :=
  ∀ n, P6284090080819591249.a n = A018098 n

end A018098

/-!
# A018099: Powers of fourth root of 19 rounded down.

The programs for A018099, the canonical program `A018099.P4236248226109878105` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A018099 has offset 0).

The definition of A018099 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 313 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A018099.P4236248226109878105

`floor(19^(n/4))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A018099

/-- `floor(19^(n/4))` -/
def P4236248226109878105.Spec : Prop :=
  ∀ n, P4236248226109878105.a n = A018099 n

theorem P4236248226109878105.correct : P4236248226109878105.Spec := by
  intro n
  simp only [A018099]

end A018099

/-! ## A018099.P12257306073491752852

`A018101(n)-A166486(n)`
-/

namespace A018099.P12257306073491752852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018101 n - A166486 n

end

end A018099.P12257306073491752852

namespace A018099

/-- `A018101(n)-A166486(n)` -/
def P12257306073491752852.Spec : Prop :=
  ∀ n, P12257306073491752852.a n = A018099 n

/-- Found by the tactic `unfold_references`. -/
theorem P12257306073491752852.correct : P12257306073491752852.Spec := by
  intro n
  simp only [A018099, Nat.add_sub_cancel, A018099.P12257306073491752852.a, A018099.P4236248226109878105.a, A018101, A018101.P8812853209003547044.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018099

/-! ## A018099.P13922417079460155219

`A018101(n)-A046978(n)²`
-/

namespace A018099.P13922417079460155219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018101 n - A046978 n ^ 2

end

end A018099.P13922417079460155219

namespace A018099

/-- `A018101(n)-A046978(n)²` -/
def P13922417079460155219.Spec : Prop :=
  ∀ n, P13922417079460155219.a n = A018099 n

end A018099

/-! ## A018099.P13744721281281586577

`A018101(n)-Δ[A057353(n)]`
-/

namespace A018099.P13744721281281586577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018101 n - (f1 (n + 1) - f1 n)

end

end A018099.P13744721281281586577

namespace A018099

/-- `A018101(n)-Δ[A057353(n)]` -/
def P13744721281281586577.Spec : Prop :=
  ∀ n, P13744721281281586577.a n = A018099 n

end A018099

/-! ## A018099.P2741282737037500173

`A018087(n)+A018101(n)-A018089(n)`
-/

namespace A018099.P2741282737037500173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018087 n + (A018101 n - A018089 n)

end

end A018099.P2741282737037500173

namespace A018099

/-- `A018087(n)+A018101(n)-A018089(n)` -/
def P2741282737037500173.Spec : Prop :=
  ∀ n, P2741282737037500173.a n = A018099 n

/-- Found by the tactic `unfold_references`. -/
theorem P2741282737037500173.correct : P2741282737037500173.Spec := by
  intro n
  simp only [A018099, Nat.add_sub_cancel, A018099.P2741282737037500173.a, A018099.P4236248226109878105.a, A018087, A018087.P17454763579600374980.a, A018089, A018089.P13846765686959543665.a, A018101, A018101.P8812853209003547044.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A018099

/-! ## A018099.P4974880643537252043

`A018101(n)-A059841(A087811(n+1))`
-/

namespace A018099.P4974880643537252043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018101 n - A059841 (A087811 (n + 1)).toNat

end

end A018099.P4974880643537252043

namespace A018099

/-- `A018101(n)-A059841(A087811(n+1))` -/
def P4974880643537252043.Spec : Prop :=
  ∀ n, P4974880643537252043.a n = A018099 n

end A018099

