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
import Seq.B000.C029
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C052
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
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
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
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A121900: a(n) = ceiling((Pi - e)*sqrt(n)).

The programs for A121900, the canonical program `A121900.P10645591275071809845` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121900 has offset 0).

The definition of A121900 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil((π-e)*sqrt(n))` (program `A121900.P10645591275071809845`, by `A121900.P10645591275071809845.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121900.P10645591275071809845

`ceil((π-e)*sqrt(n))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121900

/-- `ceil((π-e)*sqrt(n))` -/
def P10645591275071809845.Spec : Prop :=
  ∀ n, P10645591275071809845.a n = A121900 n

theorem P10645591275071809845.correct : P10645591275071809845.Spec := by
  intro n
  simp only [A121900]

end A121900

/-! ## A121900.P8167409334511542166

`(floor((π-e)*sqrt(n))+1)%(n+1)`
-/

namespace A121900.P8167409334511542166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (⌊(Real.pi - Real.exp 1) * Real.sqrt (n : ℝ)⌋ + 1) (n + 1 : ℤ)

end

end A121900.P8167409334511542166

namespace A121900

/-- `(floor((π-e)*sqrt(n))+1)%(n+1)` -/
def P8167409334511542166.Spec : Prop :=
  ∀ n, P8167409334511542166.a n = A121900 n

end A121900

/-! ## A121900.P99134060709240413

`floor((π-e)*sqrt(n))-(floor(acot(n))-1)`
-/

namespace A121900.P99134060709240413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.pi - Real.exp 1) * Real.sqrt (n : ℝ)⌋ - (⌊SequenceMachineLib.acot (n : ℝ)⌋ - 1)

end

end A121900.P99134060709240413

namespace A121900

/-- `floor((π-e)*sqrt(n))-(floor(acot(n))-1)` -/
def P99134060709240413.Spec : Prop :=
  ∀ n, P99134060709240413.a n = A121900 n

end A121900

/-! ## A121900.P11013511681397137548

`A121902(n)+A057427(n)`
-/

namespace A121900.P11013511681397137548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121902 n + A057427 n

end

end A121900.P11013511681397137548

namespace A121900

/-- `A121902(n)+A057427(n)` -/
def P11013511681397137548.Spec : Prop :=
  ∀ n, P11013511681397137548.a n = A121900 n

end A121900

/-! ## A121900.P8450983719525892703

`A121902(n)-A057428(n)`
-/

namespace A121900.P8450983719525892703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121902 n - A057428 n

end

end A121900.P8450983719525892703

namespace A121900

/-- `A121902(n)-A057428(n)` -/
def P8450983719525892703.Spec : Prop :=
  ∀ n, P8450983719525892703.a n = A121900 n

end A121900

/-! ## A121900.P16971865894805322044

`A121902(n)+ceil(sin(2*n-A135481(n))²)`
-/

namespace A121900.P16971865894805322044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121902 n + ⌈Real.sin ((2 * n : ℤ) - A135481 n : ℝ) ^ 2⌉

end

end A121900.P16971865894805322044

namespace A121900

/-- `A121902(n)+ceil(sin(2*n-A135481(n))²)` -/
def P16971865894805322044.Spec : Prop :=
  ∀ n, P16971865894805322044.a n = A121900 n

end A121900

/-! ## A121900.P13553083469289710780

`A127321(∑[A060990(A046092(2*n+3))])`
-/

namespace A121900.P13553083469289710780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060990 (A046092 (2 * n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127321 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A121900.P13553083469289710780

namespace A121900

/-- `A127321(∑[A060990(A046092(2*n+3))])` -/
def P13553083469289710780.Spec : Prop :=
  ∀ n, P13553083469289710780.a n = A121900 n

end A121900

/-!
# A121901: a(n) = floor((Pi + e)*sqrt(n)).

The programs for A121901, the canonical program `A121901.P13934201212248486637` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121901 has offset 0).

The definition of A121901 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((π+e)*sqrt(n))` (program `A121901.P13934201212248486637`, by `A121901.P13934201212248486637.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121901.P13934201212248486637

`floor((π+e)*sqrt(n))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121901

/-- `floor((π+e)*sqrt(n))` -/
def P13934201212248486637.Spec : Prop :=
  ∀ n, P13934201212248486637.a n = A121901 n

theorem P13934201212248486637.correct : P13934201212248486637.Spec := by
  intro n
  simp only [A121901]

end A121901

/-! ## A121901.P4806756127416631957

`A121899(n)+A057428(n)`
-/

namespace A121901.P4806756127416631957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121899 n + A057428 n

end

end A121901.P4806756127416631957

namespace A121901

/-- `A121899(n)+A057428(n)` -/
def P4806756127416631957.Spec : Prop :=
  ∀ n, P4806756127416631957.a n = A121901 n

end A121901

/-! ## A121901.P5232258147463703278

`A121899(n)-A057427(n)`
-/

namespace A121901.P5232258147463703278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121899 n - A057427 n

end

end A121901.P5232258147463703278

namespace A121901

/-- `A121899(n)-A057427(n)` -/
def P5232258147463703278.Spec : Prop :=
  ∀ n, P5232258147463703278.a n = A121901 n

end A121901

/-! ## A121901.P14034237889115685991

`∑{e}[A067695(n+1), A121899(n)-#]`
-/

namespace A121901.P14034237889115685991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067695 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, (A121899 n - (Nat.factorization (f1 n).natAbs p : ℤ))

end

end A121901.P14034237889115685991

namespace A121901

/-- `∑{e}[A067695(n+1), A121899(n)-#]` -/
def P14034237889115685991.Spec : Prop :=
  ∀ n, P14034237889115685991.a n = A121901 n

end A121901

/-! ## A121901.P6535629002260663672

`A121899(n)-A001221(A006530(n+1))`
-/

namespace A121901.P6535629002260663672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121899 n - A001221 (A006530 (n + 1)).toNat

end

end A121901.P6535629002260663672

namespace A121901

/-- `A121899(n)-A001221(A006530(n+1))` -/
def P6535629002260663672.Spec : Prop :=
  ∀ n, P6535629002260663672.a n = A121901 n

end A121901

/-! ## A121901.P10487973391338814259

`A121854(n)+A121899(n)-A121855(n)`
-/

namespace A121901.P10487973391338814259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121854 n + (A121899 n - A121855 n)

end

end A121901.P10487973391338814259

namespace A121901

/-- `A121854(n)+A121899(n)-A121855(n)` -/
def P10487973391338814259.Spec : Prop :=
  ∀ n, P10487973391338814259.a n = A121901 n

end A121901

/-! ## A121901.P7148580705601155672

`A121856(n)+A121899(n)-A121857(n)`
-/

namespace A121901.P7148580705601155672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121856 n + (A121899 n - A121857 n)

end

end A121901.P7148580705601155672

namespace A121901

/-- `A121856(n)+A121899(n)-A121857(n)` -/
def P7148580705601155672.Spec : Prop :=
  ∀ n, P7148580705601155672.a n = A121901 n

end A121901

/-! ## A121901.P11111079630096241687

`A121899(n)+A121902(n)-A121900(n)`
-/

namespace A121901.P11111079630096241687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121899 n + (A121902 n - A121900 n)

end

end A121901.P11111079630096241687

namespace A121901

/-- `A121899(n)+A121902(n)-A121900(n)` -/
def P11111079630096241687.Spec : Prop :=
  ∀ n, P11111079630096241687.a n = A121901 n

end A121901

/-! ## A121901.P13308300059448734123

`A121899(n)+A121925(n)-A121929(n)`
-/

namespace A121901.P13308300059448734123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121899 n + (A121925 n - A121929 n)

end

end A121901.P13308300059448734123

namespace A121901

/-- `A121899(n)+A121925(n)-A121929(n)` -/
def P13308300059448734123.Spec : Prop :=
  ∀ n, P13308300059448734123.a n = A121901 n

end A121901

/-! ## A121901.P7354133879806303097

`A121899(n)-A000035(A000040(n+1))`
-/

namespace A121901.P7354133879806303097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121899 n - A000035 (A000040 (n + 1)).toNat

end

end A121901.P7354133879806303097

namespace A121901

/-- `A121899(n)-A000035(A000040(n+1))` -/
def P7354133879806303097.Spec : Prop :=
  ∀ n, P7354133879806303097.a n = A121901 n

end A121901

/-! ## A121901.P8795522346861522642

`A121899(n)-A057428(n²)²`
-/

namespace A121901.P8795522346861522642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121899 n - A057428 (n ^ 2) ^ 2

end

end A121901.P8795522346861522642

namespace A121901

/-- `A121899(n)-A057428(n²)²` -/
def P8795522346861522642.Spec : Prop :=
  ∀ n, P8795522346861522642.a n = A121901 n

end A121901

/-!
# A121902: a(n) = floor((Pi - e)*sqrt(n)).

The programs for A121902, the canonical program `A121902.P10115326510357495227` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121902 has offset 0).

The definition of A121902 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((π-e)*sqrt(n))` (program `A121902.P10115326510357495227`, by `A121902.P10115326510357495227.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121902.P10115326510357495227

`floor((π-e)*sqrt(n))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121902

/-- `floor((π-e)*sqrt(n))` -/
def P10115326510357495227.Spec : Prop :=
  ∀ n, P10115326510357495227.a n = A121902 n

theorem P10115326510357495227.correct : P10115326510357495227.Spec := by
  intro n
  simp only [A121902]

end A121902

/-! ## A121902.P3183896391649928161

`(ceil((π-e)*sqrt(n))-1)%round(1/acot(n))`
-/

namespace A121902.P3183896391649928161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (⌈(Real.pi - Real.exp 1) * Real.sqrt (n : ℝ)⌉ - 1) (SequenceMachineLib.roundAway (1 / SequenceMachineLib.acot (n : ℝ)))

end

end A121902.P3183896391649928161

namespace A121902

/-- `(ceil((π-e)*sqrt(n))-1)%round(1/acot(n))` -/
def P3183896391649928161.Spec : Prop :=
  ∀ n, P3183896391649928161.a n = A121902 n

end A121902

/-! ## A121902.P11996994442545653985

`round(log(cosh(A121900(n))))`
-/

namespace A121902.P11996994442545653985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (Real.cosh (A121900 n : ℝ)))

end

end A121902.P11996994442545653985

namespace A121902

/-- `round(log(cosh(A121900(n))))` -/
def P11996994442545653985.Spec : Prop :=
  ∀ n, P11996994442545653985.a n = A121902 n

end A121902

/-! ## A121902.P6284781943647067688

`A121900(n)+A057428(n)`
-/

namespace A121902.P6284781943647067688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121900 n + A057428 n

end

end A121902.P6284781943647067688

namespace A121902

/-- `A121900(n)+A057428(n)` -/
def P6284781943647067688.Spec : Prop :=
  ∀ n, P6284781943647067688.a n = A121902 n

end A121902

/-! ## A121902.P9021828364259866120

`A121900(n)-A057427(n)`
-/

namespace A121902.P9021828364259866120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121900 n - A057427 n

end

end A121902.P9021828364259866120

namespace A121902

/-- `A121900(n)-A057427(n)` -/
def P9021828364259866120.Spec : Prop :=
  ∀ n, P9021828364259866120.a n = A121902 n

end A121902

/-! ## A121902.P9137861059609429907

`A121854(n)+A121900(n)-A121855(n)`
-/

namespace A121902.P9137861059609429907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121854 n + (A121900 n - A121855 n)

end

end A121902.P9137861059609429907

namespace A121902

/-- `A121854(n)+A121900(n)-A121855(n)` -/
def P9137861059609429907.Spec : Prop :=
  ∀ n, P9137861059609429907.a n = A121902 n

end A121902

/-! ## A121902.P5142236210704726937

`A121900(n)+A121856(n)-A121857(n)`
-/

namespace A121902.P5142236210704726937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121900 n + A121856 n - A121857 n

end

end A121902.P5142236210704726937

namespace A121902

/-- `A121900(n)+A121856(n)-A121857(n)` -/
def P5142236210704726937.Spec : Prop :=
  ∀ n, P5142236210704726937.a n = A121902 n

end A121902

/-! ## A121902.P13383272727399965417

`A121901(n)+A121900(n)-A121899(n)`
-/

namespace A121902.P13383272727399965417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121901 n + A121900 n - A121899 n

end

end A121902.P13383272727399965417

namespace A121902

/-- `A121901(n)+A121900(n)-A121899(n)` -/
def P13383272727399965417.Spec : Prop :=
  ∀ n, P13383272727399965417.a n = A121902 n

end A121902

/-! ## A121902.P17645895035098634035

`ceil((π-e)*sqrt(n))-char[A269367(n+1)]`
-/

namespace A121902.P17645895035098634035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269367 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.pi - Real.exp 1) * Real.sqrt (n : ℝ)⌉ - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121902.P17645895035098634035

namespace A121902

/-- `ceil((π-e)*sqrt(n))-char[A269367(n+1)]` -/
def P17645895035098634035.Spec : Prop :=
  ∀ n, P17645895035098634035.a n = A121902 n

end A121902

/-! ## A121902.P3736268107703562510

`A135665(A134914((2*n+1)²))`
-/

namespace A121902.P3736268107703562510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135665 (A134914 ((2 * n + 1) ^ 2)).toNat

end

end A121902.P3736268107703562510

namespace A121902

/-- `A135665(A134914((2*n+1)²))` -/
def P3736268107703562510.Spec : Prop :=
  ∀ n, P3736268107703562510.a n = A121902 n

end A121902

/-!
# A121903: a(n) = ceiling(Pi^(n*e)).

The programs for A121903, there is no canonical definition to state claims against.
-/

/-! ## A121903.P18031304795622996201

`ceil(π^(e*n))`
-/

namespace A121903.P18031304795622996201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.pi ^ (Real.exp 1 * (n : ℝ))⌉

end

end A121903.P18031304795622996201

/-! ## A121903.P11602968414864340405

`A121904(n)+1-A000007(n)`
-/

namespace A121903.P11602968414864340405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121904 n + 1 - A000007 n

end

end A121903.P11602968414864340405

/-! ## A121903.P679860338640824514

`A040000(n)+A121904(n)-1`
-/

namespace A121903.P679860338640824514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n + (A121904 n - 1)

end

end A121903.P679860338640824514

/-! ## A121903.P8945444426473984807

`A121904(n)+char[A035513(n+1)]`
-/

namespace A121903.P8945444426473984807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035513 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121904 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121903.P8945444426473984807

/-! ## A121903.P8180458249151645223

`A121904(n)+char[A084489(n+1)]`
-/

namespace A121903.P8180458249151645223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084489 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121904 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121903.P8180458249151645223

/-! ## A121903.P13965959259912660612

`A121904(n)+char[A178528(n+1)]`
-/

namespace A121903.P13965959259912660612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178528 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121904 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121903.P13965959259912660612

/-! ## A121903.P16669944925479331004

`A121904(n)+A121900(A121900(n))`
-/

namespace A121903.P16669944925479331004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121904 n + A121900 (A121900 n).toNat

end

end A121903.P16669944925479331004

/-! ## A121903.P11122194286953133870

`A121904(n)+A001222(A066169(n+1))`
-/

namespace A121903.P11122194286953133870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121904 n + A001222 (A066169 (n + 1)).toNat

end

end A121903.P11122194286953133870

/-! ## A121903.P14749281238428061174

`A121904(n)+A100073(A066149(n+1))`
-/

namespace A121903.P14749281238428061174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121904 n + A100073 (A066149 (n + 1)).toNat

end

end A121903.P14749281238428061174

/-! ## A121903.P14888686201935917692

`A121855(n)+A121904(n)-A121854(n)`
-/

namespace A121903.P14888686201935917692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121855 n + (A121904 n - A121854 n)

end

end A121903.P14888686201935917692

/-!
# A121904: a(n) = floor(Pi^(n*e)).

The programs for A121904, there is no canonical definition to state claims against.
-/

/-! ## A121904.P13049515750541637156

`floor(π^(e*n))`
-/

namespace A121904.P13049515750541637156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.pi ^ (Real.exp 1 * (n : ℝ))⌋

end

end A121904.P13049515750541637156

/-! ## A121904.P7163027654576655899

`A121903(n)-a(C(2, n+2))` with `a(0)=1`
-/

namespace A121904.P7163027654576655899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A121903 n - a (Nat.choose 2 (n + 2))

end

end A121904.P7163027654576655899

/-! ## A121904.P11779570149598033677

`A121903(n)-A057427(n)`
-/

namespace A121904.P11779570149598033677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121903 n - A057427 n

end

end A121904.P11779570149598033677

/-! ## A121904.P6480804796078704623

`A121903(n)-A055747(C(2, n+2))`
-/

namespace A121904.P6480804796078704623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121903 n - A055747 (Nat.choose 2 (n + 2))

end

end A121904.P6480804796078704623

/-! ## A121904.P15877097006611963073

`A121903(n)-A127775(C(2, n+2)+1)`
-/

namespace A121904.P15877097006611963073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121903 n - A127775 (Nat.choose 2 (n + 2) + 1)

end

end A121904.P15877097006611963073

/-! ## A121904.P6710406784893587196

`A121903(n)-A121900(A121900(n))`
-/

namespace A121904.P6710406784893587196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121903 n - A121900 (A121900 n).toNat

end

end A121904.P6710406784893587196

/-! ## A121904.P12399148833457098096

`A121903(n)-A000035(A000040(n+1))`
-/

namespace A121904.P12399148833457098096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121903 n - A000035 (A000040 (n + 1)).toNat

end

end A121904.P12399148833457098096

/-! ## A121904.P12857401942384540576

`A121903(n)-A001221(A008578(n+1))`
-/

namespace A121904.P12857401942384540576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121903 n - A001221 (A008578 (n + 1)).toNat

end

end A121904.P12857401942384540576

/-! ## A121904.P139214963315679849

`A121903(n)-A304465(A006530(n+1))`
-/

namespace A121904.P139214963315679849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121903 n - A304465 (A006530 (n + 1)).toNat

end

end A121904.P139214963315679849

/-! ## A121904.P10961302893543707847

`A121901(n)+A121903(n)-A121899(n)`
-/

namespace A121904.P10961302893543707847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121901 n + (A121903 n - A121899 n)

end

end A121904.P10961302893543707847

/-!
# A121905: a(n) = ceiling(e^(n*Pi)).

The programs for A121905, there is no canonical definition to state claims against.
-/

/-! ## A121905.P9451044530512068822

`ceil(exp(π*n))`
-/

namespace A121905.P9451044530512068822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.exp (Real.pi * (n : ℝ))⌉

end

end A121905.P9451044530512068822

/-! ## A121905.P9513435142431857330

`A347029(2*n)`
-/

namespace A121905.P9513435142431857330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347029 (2 * n)

end

end A121905.P9513435142431857330

/-! ## A121905.P966835102879146156

`record[A347029(n)/(-1)^n]`
-/

namespace A121905.P966835102879146156
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A347029 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121905.P966835102879146156

/-! ## A121905.P15759629276226204692

`A062360(n)+1-floor(acot(n))`
-/

namespace A121905.P15759629276226204692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062360 n + (1 - ⌊SequenceMachineLib.acot (n : ℝ)⌋)

end

end A121905.P15759629276226204692

/-! ## A121905.P2316100912558918156

`A062360(n)+A057427(n)`
-/

namespace A121905.P2316100912558918156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062360 n + A057427 n

end

end A121905.P2316100912558918156

/-! ## A121905.P5509396669523113463

`A060456(n²)+A057427(n)`
-/

namespace A121905.P5509396669523113463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060456 (n ^ 2) + A057427 n

end

end A121905.P5509396669523113463

/-! ## A121905.P3549201729317606145

`A062360(n)+char[A007306(n)]`
-/

namespace A121905.P3549201729317606145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007306 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062360 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121905.P3549201729317606145

/-! ## A121905.P2869165734277866585

`A124507(2*n)+char[A029579(n)]`
-/

namespace A121905.P2869165734277866585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124507 (2 * n) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121905.P2869165734277866585

/-! ## A121905.P17847996538992531350

`A252742(A124508(2*n+1))+A124507(2*n)`
-/

namespace A121905.P17847996538992531350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252742 (A124508 (2 * n + 1)).toNat + A124507 (2 * n)

end

end A121905.P17847996538992531350

/-! ## A121905.P10200247291471377612

`A252742(A124511(2*n+1))+A124507(2*n)`
-/

namespace A121905.P10200247291471377612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252742 (A124511 (2 * n + 1)).toNat + A124507 (2 * n)

end

end A121905.P10200247291471377612

/-!
# A121906: Excess of n-th 3-almost prime A014612 over previous prime.

The programs for A121906, there is no canonical definition to state claims against.
-/

/-! ## A121906.P2550039910807065519

`A049711(A014612(n+1))`
-/

namespace A121906.P2550039910807065519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049711 (A014612 (n + 1)).toNat

end

end A121906.P2550039910807065519

/-! ## A121906.P9276268842271389187

`A064722(A226527(n+1))`
-/

namespace A121906.P9276268842271389187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064722 (A226527 (n + 1)).toNat

end

end A121906.P9276268842271389187

/-! ## A121906.P13161034608295295779

`A175851(A014612(n+1)-1)`
-/

namespace A121906.P13161034608295295779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175851 (A014612 (n + 1) - 1).toNat

end

end A121906.P13161034608295295779

/-!
# A121907: Expansion of g.f.: (1 + x + x^2)/(1 - 2*x - 2*x^2).

The programs for A121907, the canonical program `A121907.P6444750775491400594` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121907 has offset 0).

The definition of A121907 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x+x^2)/(1-2x-2x^2))` (program `A121907.P6444750775491400594`, by `A121907.P6444750775491400594.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121907.P6444750775491400594

`ogf((1+x+x^2)/(1-2x-2x^2))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121907

/-- `ogf((1+x+x^2)/(1-2x-2x^2))` -/
def P6444750775491400594.Spec : Prop :=
  ∀ n, P6444750775491400594.a n = A121907 n

theorem P6444750775491400594.correct : P6444750775491400594.Spec := by
  intro n
  simp only [A121907]

end A121907

/-! ## A121907.P8467463221226147892

`2*(a(n-1)+a(n-2))` with `a(0)=1, a(1)=3, a(2)=9`
-/

namespace A121907.P8467463221226147892
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 9] fun n a =>
  2 * (a (n - 1) + a (n - 2))

end

end A121907.P8467463221226147892

namespace A121907

/-- `2*(a(n-1)+a(n-2))` -/
def P8467463221226147892.Spec : Prop :=
  ∀ n, (P8467463221226147892.a n : ℤ) = A121907 n

/-- Found by the tactic `generating_function`. -/
theorem P8467463221226147892.correct : P8467463221226147892.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121907, Nat.add_sub_cancel, A121907.P8467463221226147892.a, A121907.P6444750775491400594.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A121907

/-! ## A121907.P17050712503018123983

`Δ[round((sqrt(3)+1)*a(n-1))]` with `a(0)=1, a(1)=2`
-/

namespace A121907.P17050712503018123983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  SequenceMachineLib.roundAway ((Real.sqrt (3 : ℝ) + 1) * (f1 (n - 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A121907.P17050712503018123983

namespace A121907

/-- `Δ[round((sqrt(3)+1)*a(n-1))]` -/
def P17050712503018123983.Spec : Prop :=
  ∀ n, P17050712503018123983.a n = A121907 n

end A121907

/-! ## A121907.P9991982185447586566

`Δ[A052945(n)]`
-/

namespace A121907.P9991982185447586566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052945 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A121907.P9991982185447586566

namespace A121907

/-- `Δ[A052945(n)]` -/
def P9991982185447586566.Spec : Prop :=
  ∀ n, P9991982185447586566.a n = A121907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9991982185447586566.correct : P9991982185447586566.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121907] [A121907.P9991982185447586566.f1, A121907.P9991982185447586566.a, A121907.P6444750775491400594.a] [A052945, A052945.P3457878619843099141.a]

end A121907

/-! ## A121907.P15885708739386081669

`floor(A083337(n+1)/2)`
-/

namespace A121907.P15885708739386081669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A083337 (n + 1) : ℚ) / 2⌋

end

end A121907.P15885708739386081669

namespace A121907

/-- `floor(A083337(n+1)/2)` -/
def P15885708739386081669.Spec : Prop :=
  ∀ n, P15885708739386081669.a n = A121907 n

end A121907

/-! ## A121907.P1884383896659568011

`floor(3*A002605(n+1)/2)`
-/

namespace A121907.P1884383896659568011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * ((A002605 (n + 1) : ℚ) / 2)⌋

end

end A121907.P1884383896659568011

namespace A121907

/-- `floor(3*A002605(n+1)/2)` -/
def P1884383896659568011.Spec : Prop :=
  ∀ n, P1884383896659568011.a n = A121907 n

end A121907

/-! ## A121907.P3998881429758438858

`A212823(n+2)-a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A121907.P3998881429758438858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A212823 (n + 2) - a (n - 1)

end

end A121907.P3998881429758438858

namespace A121907

/-- `A212823(n+2)-a(n-1)` -/
def P3998881429758438858.Spec : Prop :=
  ∀ n, P3998881429758438858.a n = A121907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3998881429758438858.correct : P3998881429758438858.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121907] [A121907.P3998881429758438858.a, A121907.P6444750775491400594.a] [A212823, A212823.P17659278422770184725.a]

end A121907

/-! ## A121907.P12120707342191302800

`A122553(n)*A155020(n)`
-/

namespace A121907.P12120707342191302800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122553 n * A155020 n

end

end A121907.P12120707342191302800

namespace A121907

/-- `A122553(n)*A155020(n)` -/
def P12120707342191302800.Spec : Prop :=
  ∀ n, P12120707342191302800.a n = A121907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12120707342191302800.correct : P12120707342191302800.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121907] [A121907.P12120707342191302800.a, A121907.P6444750775491400594.a] [A122553, A122553.P3927573479016407879.a, A155020, A155020.P8513865519749884637.a]

end A121907

/-! ## A121907.P16835080887905757133

`Δ[A155020(n)+A002605(n)]`
-/

namespace A121907.P16835080887905757133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155020 n + A002605 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A121907.P16835080887905757133

namespace A121907

/-- `Δ[A155020(n)+A002605(n)]` -/
def P16835080887905757133.Spec : Prop :=
  ∀ n, P16835080887905757133.a n = A121907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16835080887905757133.correct : P16835080887905757133.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121907] [A121907.P16835080887905757133.f1, A121907.P16835080887905757133.a, A121907.P6444750775491400594.a] [A002605, A002605.P4908228614026404610.a, A155020, A155020.P8513865519749884637.a]

end A121907

/-! ## A121907.P4846341127490273784

`A026150(n)+Δ[A155020(n)]`
-/

namespace A121907.P4846341127490273784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155020 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026150 n + (f1 (n + 1) - f1 n)

end

end A121907.P4846341127490273784

namespace A121907

/-- `A026150(n)+Δ[A155020(n)]` -/
def P4846341127490273784.Spec : Prop :=
  ∀ n, P4846341127490273784.a n = A121907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4846341127490273784.correct : P4846341127490273784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121907] [A121907.P4846341127490273784.f1, A121907.P4846341127490273784.a, A121907.P6444750775491400594.a] [A026150, A026150.P9924932656140297593.a, A155020, A155020.P8513865519749884637.a]

end A121907

/-! ## A121907.P4854642672968404990

`∑[A080040(n)]-A155020(n)`
-/

namespace A121907.P4854642672968404990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A155020 n

end

end A121907.P4854642672968404990

namespace A121907

/-- `∑[A080040(n)]-A155020(n)` -/
def P4854642672968404990.Spec : Prop :=
  ∀ n, P4854642672968404990.a n = A121907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4854642672968404990.correct : P4854642672968404990.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121907] [A121907.P4854642672968404990.f1, A121907.P4854642672968404990.a, A121907.P6444750775491400594.a] [A080040, A080040.P13554563392356567984.a, A155020, A155020.P8513865519749884637.a]

end A121907

/-! ## A121907.P13707088224866754664

`A052945(n+1)-A052945(n)`
-/

namespace A121907.P13707088224866754664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052945 (n + 1) - A052945 n

end

end A121907.P13707088224866754664

namespace A121907

/-- `A052945(n+1)-A052945(n)` -/
def P13707088224866754664.Spec : Prop :=
  ∀ n, P13707088224866754664.a n = A121907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13707088224866754664.correct : P13707088224866754664.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121907] [A121907.P13707088224866754664.a, A121907.P6444750775491400594.a] [A052945, A052945.P3457878619843099141.a]

end A121907

/-! ## A121907.P10653687813472678881

`Δ[A000007(n)+Δ[A155020(n)]]`
-/

namespace A121907.P10653687813472678881
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155020 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A121907.P10653687813472678881

namespace A121907

/-- `Δ[A000007(n)+Δ[A155020(n)]]` -/
def P10653687813472678881.Spec : Prop :=
  ∀ n, P10653687813472678881.a n = A121907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10653687813472678881.correct : P10653687813472678881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121907] [A121907.P10653687813472678881.f2, A121907.P10653687813472678881.f1, A121907.P10653687813472678881.a, A121907.P6444750775491400594.a] [A000007, A000007.P6599383543502402472.a, A155020, A155020.P8513865519749884637.a]

end A121907

/-! ## A121907.P12148795397600318477

`Δ[Δ[A155020(n)+A040000(n)]]`
-/

namespace A121907.P12148795397600318477
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155020 n + A040000 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A121907.P12148795397600318477

namespace A121907

/-- `Δ[Δ[A155020(n)+A040000(n)]]` -/
def P12148795397600318477.Spec : Prop :=
  ∀ n, P12148795397600318477.a n = A121907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12148795397600318477.correct : P12148795397600318477.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121907] [A121907.P12148795397600318477.f2, A121907.P12148795397600318477.f1, A121907.P12148795397600318477.a, A121907.P6444750775491400594.a] [A040000, A040000.P13981935369101830614.a, A155020, A155020.P8513865519749884637.a]

end A121907

/-! ## A121907.P10561135040986780434

`A028859(n)+A002605((2*n)%(n+1))`
-/

namespace A121907.P10561135040986780434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028859 n + A002605 (2 * n % (n + 1))

end

end A121907.P10561135040986780434

namespace A121907

/-- `A028859(n)+A002605((2*n)%(n+1))` -/
def P10561135040986780434.Spec : Prop :=
  ∀ n, P10561135040986780434.a n = A121907 n

end A121907

/-! ## A121907.P9655878522965755155

`A080040(n)-(A052945(n)-A083337(n))`
-/

namespace A121907.P9655878522965755155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080040 n - (A052945 n - A083337 n)

end

end A121907.P9655878522965755155

namespace A121907

/-- `A080040(n)-(A052945(n)-A083337(n))` -/
def P9655878522965755155.Spec : Prop :=
  ∀ n, P9655878522965755155.a n = A121907 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9655878522965755155.correct : P9655878522965755155.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121907] [A121907.P9655878522965755155.a, A121907.P6444750775491400594.a] [A052945, A052945.P3457878619843099141.a, A080040, A080040.P13554563392356567984.a, A083337, A083337.P3424264278947881640.a]

end A121907

/-! ## A121907.P2942206517173490936

`round(A028859(n)/A155020(n))*A155020(n)`
-/

namespace A121907.P2942206517173490936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A028859 n : ℚ) / (A155020 n : ℚ)) * A155020 n

end

end A121907.P2942206517173490936

namespace A121907

/-- `round(A028859(n)/A155020(n))*A155020(n)` -/
def P2942206517173490936.Spec : Prop :=
  ∀ n, P2942206517173490936.a n = A121907 n

end A121907

/-! ## A121907.P16412249038820548862

`A074323(2*n)/A074323(2*n+1)*A002605(n+1)`
-/

namespace A121907.P16412249038820548862
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074323 (2 * n) : ℚ) / (A074323 (2 * n + 1) : ℚ) * (A002605 (n + 1) : ℚ)

end

end A121907.P16412249038820548862

namespace A121907

/-- `A074323(2*n)/A074323(2*n+1)*A002605(n+1)` -/
def P16412249038820548862.Spec : Prop :=
  ∀ n, P16412249038820548862.a n = (A121907 n : ℚ)

end A121907

/-! ## A121907.P5748662150122072543

`floor(floor(A239171(n+1)/2)/2)`
-/

namespace A121907.P5748662150122072543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌊(A239171 (n + 1) : ℚ) / 2⌋ : ℚ) / 2⌋

end

end A121907.P5748662150122072543

namespace A121907

/-- `floor(floor(A239171(n+1)/2)/2)` -/
def P5748662150122072543.Spec : Prop :=
  ∀ n, P5748662150122072543.a n = A121907 n

end A121907

/-! ## A121907.P14674476695756752891

`∑{#}[n, (-1)^(n-#)*C(n, #)*A133161(#+1)]`
-/

namespace A121907.P14674476695756752891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A133161 (k + 1) : ℚ)

end

end A121907.P14674476695756752891

namespace A121907

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A133161(#+1)]` -/
def P14674476695756752891.Spec : Prop :=
  ∀ n, P14674476695756752891.a n = (A121907 n : ℚ)

end A121907

/-!
# A121908: S-D transform of Catalan numbers A000108.

The programs for A121908, the canonical program `A121908.P7684301951415796777` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121908 has offset 0).

The definition of A121908 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A121908.P7684301951415796777

`∑{#}[n, A051159(C(n+1, 2)+#)*A000108(#)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A121908

/-- `∑{#}[n, A051159(C(n+1, 2)+#)*A000108(#)]` -/
def P7684301951415796777.Spec : Prop :=
  ∀ n, P7684301951415796777.a n = A121908 n

theorem P7684301951415796777.correct : P7684301951415796777.Spec := by
  intro n
  simp only [A121908]

end A121908

/-! ## A121908.P4421742742063239353

`A002330(A108289(n))-floor(n/(n%2+1))`
-/

namespace A121908.P4421742742063239353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002330 (A108289 n).toNat - ⌊(n : ℚ) / ((n % 2 + 1 : ℕ) : ℚ)⌋

end

end A121908.P4421742742063239353

namespace A121908

/-- `A002330(A108289(n))-floor(n/(n%2+1))` -/
def P4421742742063239353.Spec : Prop :=
  ∀ n, P4421742742063239353.a n = A121908 n

end A121908

/-! ## A121908.P12688999747067049113

`A033151(A000085(n))+A015442(n)`
-/

namespace A121908.P12688999747067049113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033151 (A000085 n).toNat + A015442 n

end

end A121908.P12688999747067049113

namespace A121908

/-- `A033151(A000085(n))+A015442(n)` -/
def P12688999747067049113.Spec : Prop :=
  ∀ n, P12688999747067049113.a n = A121908 n

end A121908

/-!
# A121909: S-D transform of factorial numbers A000142.

The programs for A121909, there is no canonical definition to state claims against.
-/

/-! ## A121909.P6358302148657244194

`A008766(A005418(n+1))`
-/

namespace A121909.P6358302148657244194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008766 (A005418 (n + 1)).toNat

end

end A121909.P6358302148657244194

/-! ## A121909.P15363989783924608257

`A129832(A352816(n))`
-/

namespace A121909.P15363989783924608257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129832 (A352816 n).toNat

end

end A121909.P15363989783924608257

/-!
# A121910: a(n) = 3*a(n-1)*a(n-2)*a(n-3)*a(n-4) - a(n-5), with a(1)=a(2)=a(3)=a(4)=a(5)=1.

The programs for A121910, the canonical program `A121910.P1619398035755532751` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121910 has offset 1).

The definition of A121910 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)*a(n-2)*a(n-3)*a(n-4)-a(n-5)` (program `A121910.P1619398035755532751`, by `A121910.P1619398035755532751.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121910.P1619398035755532751

`3*a(n-1)*a(n-2)*a(n-3)*a(n-4)-a(n-5)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121910

/-- `3*a(n-1)*a(n-2)*a(n-3)*a(n-4)-a(n-5)` -/
def P1619398035755532751.Spec : Prop :=
  ∀ n, P1619398035755532751.a n = A121910 (n + 1)

theorem P1619398035755532751.correct : P1619398035755532751.Spec := by
  intro n
  simp only [A121910, Nat.add_sub_cancel]

end A121910

/-! ## A121910.P15962749460513012145

`A002378(a(n-1))-1` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=2`
-/

namespace A121910.P15962749460513012145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 1, 2] fun n a =>
  A002378 (a (n - 1)).toNat - 1

end

end A121910.P15962749460513012145

namespace A121910

/-- `A002378(a(n-1))-1` -/
def P15962749460513012145.Spec : Prop :=
  ∀ n, P15962749460513012145.a n = A121910 (n + 1)

end A121910

/-! ## A121910.P7929906129768466968

`A333487(n²+2)+A072880(n+1)`
-/

namespace A121910.P7929906129768466968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333487 (n ^ 2 + 2) + A072880 (n + 1)

end

end A121910.P7929906129768466968

namespace A121910

/-- `A333487(n²+2)+A072880(n+1)` -/
def P7929906129768466968.Spec : Prop :=
  ∀ n, P7929906129768466968.a n = A121910 (n + 1)

end A121910

/-! ## A121910.P5437130475076732087

`A072880(n+1)+A045701(A072881(n+1))`
-/

namespace A121910.P5437130475076732087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072880 (n + 1) + A045701 (A072881 (n + 1)).toNat

end

end A121910.P5437130475076732087

namespace A121910

/-- `A072880(n+1)+A045701(A072881(n+1))` -/
def P5437130475076732087.Spec : Prop :=
  ∀ n, P5437130475076732087.a n = A121910 (n + 1)

end A121910

/-!
# A121912: Numbers k such that 10^k == 10 (mod k).

The programs for A121912, there is no canonical definition to state claims against.
-/

/-! ## A121912.P12413184959398928042

`∪[A121014(1+n), Δ[A007504(n)]]`
-/

namespace A121912.P12413184959398928042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121014 (1 + n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A121912.P12413184959398928042

/-! ## A121912.P9497444910022144096

`∪[A000040(n+1), A121014(n+1)]`
-/

namespace A121912.P9497444910022144096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121014 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A121912.P9497444910022144096

/-! ## A121912.P4924370722459844524

`∪[A008578(n+1), A121014(n+1)]`
-/

namespace A121912.P4924370722459844524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121014 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A121912.P4924370722459844524

/-! ## A121912.P831468403315015306

`∪[A116974(n+1), A121014(n+1)]`
-/

namespace A121912.P831468403315015306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121014 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A121912.P831468403315015306

/-! ## A121912.P11265862521024369177

`∪[A324050(n+1), A121014(n+1)]`
-/

namespace A121912.P11265862521024369177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121014 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A121912.P11265862521024369177

/-! ## A121912.P6272282321948258764

`∪[A153519(n+1), A324050(n+1)]`
-/

namespace A121912.P6272282321948258764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A121912.P6272282321948258764

/-! ## A121912.P5781184646265481054

`∪[∑[A054541(n+1)], A121014(n+1)]`
-/

namespace A121912.P5781184646265481054
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121014 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A121912.P5781184646265481054

/-! ## A121912.P3928036944852158574

`∪[record[A051698(n)], A121014(n+1)]`
-/

namespace A121912.P3928036944852158574
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121014 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A121912.P3928036944852158574

/-!
# A121913: a(n) = 2^(n*(2*n+3)) = 2^A014106(n).

The programs for A121913, the canonical program `A121913.P13311321548365192136` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121913 has offset 0).

The definition of A121913 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n*(2*n+3))` (program `A121913.P13311321548365192136`, by `A121913.P13311321548365192136.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121913.P13311321548365192136

`2^(n*(2*n+3))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121913

/-- `2^(n*(2*n+3))` -/
def P13311321548365192136.Spec : Prop :=
  ∀ n, (P13311321548365192136.a n : ℤ) = A121913 n

theorem P13311321548365192136.correct : P13311321548365192136.Spec := by
  intro n
  simp only [A121913]

end A121913

/-! ## A121913.P18367648982423922190

`2^A014106(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A121913.P18367648982423922190
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A014106 n : ℤ)

end

end A121913.P18367648982423922190

namespace A121913

/-- `2^A014106(n)` -/
def P18367648982423922190.Spec : Prop :=
  ∀ n, P18367648982423922190.a n = (A121913 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P18367648982423922190.correct : P18367648982423922190.Spec := by
  intro n
  simp only [A121913, Nat.add_sub_cancel, A121913.P18367648982423922190.a, A121913.P13311321548365192136.a, A014106, A014106.P1375640882817375549.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A121913

/-! ## A121913.P864906356104751402

`∏[16*a(n-1)]` with `a(0)=1, a(1)=32`
-/

namespace A121913.P864906356104751402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 32] fun n f1 =>
  16 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A121913.P864906356104751402

namespace A121913

/-- `∏[16*a(n-1)]` -/
def P864906356104751402.Spec : Prop :=
  ∀ n, (P864906356104751402.a n : ℤ) = A121913 n

end A121913

/-! ## A121913.P14379020401679258824

`floor(2^(∑[a(n-1)+4]-1))` with `a(0)=1`
-/

namespace A121913.P14379020401679258824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1 : ℤ)⌋

end

end A121913.P14379020401679258824

namespace A121913

/-- `floor(2^(∑[a(n-1)+4]-1))` -/
def P14379020401679258824.Spec : Prop :=
  ∀ n, P14379020401679258824.a n = A121913 n

end A121913

/-! ## A121913.P1865894790491235383

`lcm(2, 4^(n+1)/2)^(n+1)/2`
-/

namespace A121913.P1865894790491235383
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (SequenceMachineLib.roundAway ((4 ^ (n + 1) : ℚ) / 2)) ^ (n + 1) : ℚ) / 2

end

end A121913.P1865894790491235383

namespace A121913

/-- `lcm(2, 4^(n+1)/2)^(n+1)/2` -/
def P1865894790491235383.Spec : Prop :=
  ∀ n, P1865894790491235383.a n = (A121913 n : ℚ)

end A121913

/-!
# A121914: Numbers m such that (partial sums of m times (m 1's)) + 1 is prime; or m such that Sum_{k=1..m} A053422(k) + 1 is prime.

The programs for A121914, there is no canonical definition to state claims against.
-/

/-! ## A121914.P18065695671593678078

`∑[∑[A035517(A346650(n))]]`
-/

namespace A121914.P18065695671593678078
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035517 (A346650 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121914.P18065695671593678078

/-!
# A121915: a(n) = floor((Pi+e)^(n*Pi)).

The programs for A121915, there is no canonical definition to state claims against.
-/

/-! ## A121915.P12235933519038133921

`A121918(n)-A057427(n)`
-/

namespace A121915.P12235933519038133921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121918 n - A057427 n

end

end A121915.P12235933519038133921

/-! ## A121915.P3133078454651682454

`A121918(n)-char[A051597(n)]`
-/

namespace A121915.P3133078454651682454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051597 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121918 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121915.P3133078454651682454

/-! ## A121915.P160514089691902066

`A121918(n)-char[A121878(n+1)]`
-/

namespace A121915.P160514089691902066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121878 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121918 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121915.P160514089691902066

/-! ## A121915.P11096086721183042473

`A055672(2*(n+1))+A121918(n)-1`
-/

namespace A121915.P11096086721183042473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055672 (2 * (n + 1)) + (A121918 n - 1)

end

end A121915.P11096086721183042473

/-! ## A121915.P681251381078332801

`A121918(n)-A121900(A121900(n))`
-/

namespace A121915.P681251381078332801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121918 n - A121900 (A121900 n).toNat

end

end A121915.P681251381078332801

/-!
# A121916: a(n) = floor((Pi+e)^(n*e)).

The programs for A121916, there is no canonical definition to state claims against.
-/

/-! ## A121916.P10864339249487719356

`floor((π+e)^(n*e))`
-/

namespace A121916.P10864339249487719356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.pi + Real.exp 1) ^ ((n : ℝ) * Real.exp 1)⌋

end

end A121916.P10864339249487719356

/-! ## A121916.P6000692744139688441

`A121917(n)-char[col(n)+1]`
-/

namespace A121916.P6000692744139688441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121917 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A121916.P6000692744139688441

/-! ## A121916.P14391967945277572325

`A121917(n)+A057428(n)`
-/

namespace A121916.P14391967945277572325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121917 n + A057428 n

end

end A121916.P14391967945277572325

/-! ## A121916.P12041195447511966238

`A121917(n)-char[A051597(n)]`
-/

namespace A121916.P12041195447511966238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051597 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121917 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121916.P12041195447511966238

/-! ## A121916.P4201524937982516481

`A121917(n)-char[A333884(n)]`
-/

namespace A121916.P4201524937982516481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333884 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121917 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121916.P4201524937982516481

/-!
# A121917: a(n) = ceiling((Pi+e)^(n*e)).

The programs for A121917, there is no canonical definition to state claims against.
-/

/-! ## A121917.P8592151531544921381

`ceil((π+e)^(n*e))`
-/

namespace A121917.P8592151531544921381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.pi + Real.exp 1) ^ ((n : ℝ) * Real.exp 1)⌉

end

end A121917.P8592151531544921381

/-! ## A121917.P11556152847461060536

`A121916(n)+A057427(n)`
-/

namespace A121917.P11556152847461060536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121916 n + A057427 n

end

end A121917.P11556152847461060536

/-! ## A121917.P1670124831781778080

`A121916(n)-A057428(n)`
-/

namespace A121917.P1670124831781778080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121916 n - A057428 n

end

end A121917.P1670124831781778080

/-! ## A121917.P6413358442661339506

`A121916(n)+char[A047996(n)]`
-/

namespace A121917.P6413358442661339506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047996 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121916 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121917.P6413358442661339506

/-! ## A121917.P6956464578447989015

`A121916(n)+char[A366262(n)]`
-/

namespace A121917.P6956464578447989015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366262 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121916 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121917.P6956464578447989015

/-!
# A121918: a(n) = ceiling((Pi+e)^(n*Pi)).

The programs for A121918, there is no canonical definition to state claims against.
-/

/-! ## A121918.P14119567635428086707

`A121915(n)+abs(A062157(n))`
-/

namespace A121918.P14119567635428086707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121915 n + |A062157 n|

end

end A121918.P14119567635428086707

/-! ## A121918.P1946609000142389599

`A121915(n)+log2(A040000(n))`
-/

namespace A121918.P1946609000142389599
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A121915 n : ℝ) + Real.logb 2 (A040000 n : ℝ)

end

end A121918.P1946609000142389599

/-! ## A121918.P3119839997901681299

`A121915(n)+char[A007318(n)]`
-/

namespace A121918.P3119839997901681299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121915 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121918.P3119839997901681299

/-! ## A121918.P2954455925143095303

`A121915(n)+1-A000007(n)`
-/

namespace A121918.P2954455925143095303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121915 n + (1 - A000007 n)

end

end A121918.P2954455925143095303

/-! ## A121918.P17841166302395041446

`A121915(n)-A062157(2*n)`
-/

namespace A121918.P17841166302395041446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121915 n - A062157 (2 * n)

end

end A121918.P17841166302395041446

/-!
# A121919: Least m such that partition number of m modulo m (=A093952(m)) is n.

The programs for A121919, there is no canonical definition to state claims against.
-/

/-! ## A121919.P15219445974284630144

`fo[A093952(n+1)]+1`
-/

namespace A121919.P15219445974284630144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093952 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A121919.P15219445974284630144

/-!
# A121920: a(n) = n-th integer from among those positive integers k where GCD(k,n) = prime power >1. a(1) = 1.

The programs for A121920, there is no canonical definition to state claims against.
-/

/-! ## A121920.P17593777526626677149

`A020639(n+1)*A031218(A077168(n))`
-/

namespace A121920.P17593777526626677149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) * A031218 (A077168 n).toNat

end

end A121920.P17593777526626677149

/-! ## A121920.P17365386061702954752

`A031218(n+1)*A135679(A077168(n))`
-/

namespace A121920.P17365386061702954752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031218 (n + 1) * A135679 (A077168 n).toNat

end

end A121920.P17365386061702954752

/-! ## A121920.P6922004405126832335

`(A081155(A081155(n))+n)*A020639(n+1)`
-/

namespace A121920.P6922004405126832335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A081155 (A081155 n).toNat + (n : ℤ)) * A020639 (n + 1)

end

end A121920.P6922004405126832335

/-! ## A121920.P14040984584898543958

`A285109(n+1)-A180026(A285109(n+1))`
-/

namespace A121920.P14040984584898543958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285109 (n + 1) - A180026 (A285109 (n + 1)).toNat

end

end A121920.P14040984584898543958

/-! ## A121920.P16710157506948358372

`A020639(n+1)*A034699(A002805(n+1))`
-/

namespace A121920.P16710157506948358372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) * A034699 (A002805 (n + 1)).toNat

end

end A121920.P16710157506948358372

/-!
# A121921: a(n) = A102897(n) - 1.

The programs for A121921, there is no canonical definition to state claims against.
-/

/-! ## A121921.P9793400708747645785

`A102897(n)-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A121921.P9793400708747645785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102897 n - 1

end

end A121921.P9793400708747645785

/-! ## A121921.P12975161388791240114

`2*A102896(n)-1`
-/

namespace A121921.P12975161388791240114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A102896 n - 1

end

end A121921.P12975161388791240114

/-! ## A121921.P15684909344268896533

`A402240(2^n)-1`
-/

namespace A121921.P15684909344268896533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402240 (2 ^ n) - 1

end

end A121921.P15684909344268896533

/-!
# A121923: a(n) = smallest odd m such that (m^n + (m+2)^n)/2 is prime.

The programs for A121923, there is no canonical definition to state claims against.
-/

/-! ## A121923.P17844068198591665448

`p?[A282698(3*n+4)+A282694(n)]`
-/

namespace A121923.P17844068198591665448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282698 (3 * n + 4) + A282694 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A121923.P17844068198591665448

/-!
# A121924: Number of splitting steps that one can take with a sequence of n 2's.

The programs for A121924, the canonical program `A121924.P18026522257178001485` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121924 has offset 1).

The definition of A121924 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A121924.P1407779709308549846

`∑[row(n)-col(n)]`
-/

namespace A121924.P1407779709308549846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P1407779709308549846

namespace A121924

/-- `∑[row(n)-col(n)]` -/
def P1407779709308549846.Spec : Prop :=
  ∀ n, P1407779709308549846.a n = A121924 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1407779709308549846.correct : P1407779709308549846.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121924] [A121924.P1407779709308549846.f1, A121924.P1407779709308549846.a, A121924.P18026522257178001485.f1, A121924.P18026522257178001485.a] [A025581, A025581.P16112744757063613497.a]

end A121924

/-! ## A121924.P17435243037789730755

`∑[T(n-1,k)+1]-n` with `a(0)=0, a(1)=2`
-/

namespace A121924.P17435243037789730755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  SequenceMachineLib.triUp f1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A121924.P17435243037789730755

namespace A121924

/-- `∑[T(n-1,k)+1]-n` -/
def P17435243037789730755.Spec : Prop :=
  ∀ n, P17435243037789730755.a n = A121924 (n + 1)

end A121924

/-! ## A121924.P5514124274740203421

`∑[∑[abs(T(n-1,k))]-col(n)]` with `a(0)=0, a(1)=1`
-/

namespace A121924.P5514124274740203421
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P5514124274740203421

namespace A121924

/-- `∑[∑[abs(T(n-1,k))]-col(n)]` -/
def P5514124274740203421.Spec : Prop :=
  ∀ n, P5514124274740203421.a n = A121924 (n + 1)

end A121924

/-! ## A121924.P10560563975997511350

`∑[(n²+col(n))%comp[∑[n]]]`
-/

namespace A121924.P10560563975997511350
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + SequenceMachineLib.triCol n) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P10560563975997511350

namespace A121924

/-- `∑[(n²+col(n))%comp[∑[n]]]` -/
def P10560563975997511350.Spec : Prop :=
  ∀ n, (P10560563975997511350.a n : ℤ) = A121924 (n + 1)

end A121924

/-! ## A121924.P3165744396309266761

`∑[C(2+row(n), 2)-(n+1)]`
-/

namespace A121924.P3165744396309266761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 + SequenceMachineLib.triRow n) 2 : ℤ) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P3165744396309266761

namespace A121924

/-- `∑[C(2+row(n), 2)-(n+1)]` -/
def P3165744396309266761.Spec : Prop :=
  ∀ n, P3165744396309266761.a n = A121924 (n + 1)

end A121924

/-! ## A121924.P11360945405687681247

`∑[C(2+row(n), 2)%(n+1)]`
-/

namespace A121924.P11360945405687681247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 + SequenceMachineLib.triRow n) 2 % (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P11360945405687681247

namespace A121924

/-- `∑[C(2+row(n), 2)%(n+1)]` -/
def P11360945405687681247.Spec : Prop :=
  ∀ n, (P11360945405687681247.a n : ℤ) = A121924 (n + 1)

end A121924

/-! ## A121924.P4069795473638372799

`a(n-1)-col(n)+row(n)` with `a(0)=0`
-/

namespace A121924.P4069795473638372799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) - (SequenceMachineLib.triCol n : ℤ) + (SequenceMachineLib.triRow n : ℤ)

end

end A121924.P4069795473638372799

namespace A121924

/-- `a(n-1)-col(n)+row(n)` -/
def P4069795473638372799.Spec : Prop :=
  ∀ n, P4069795473638372799.a n = A121924 (n + 1)

end A121924

/-! ## A121924.P7546358288131118613

`a(n-1)-(col(n)-row(n))` with `a(0)=0`
-/

namespace A121924.P7546358288131118613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) - ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ))

end

end A121924.P7546358288131118613

namespace A121924

/-- `a(n-1)-(col(n)-row(n))` -/
def P7546358288131118613.Spec : Prop :=
  ∀ n, P7546358288131118613.a n = A121924 (n + 1)

end A121924

/-! ## A121924.P9914221309451537587

`∑[C(comp[∑[n]]-n, 2)-(n+1)]`
-/

namespace A121924.P9914221309451537587
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P9914221309451537587

namespace A121924

/-- `∑[C(comp[∑[n]]-n, 2)-(n+1)]` -/
def P9914221309451537587.Spec : Prop :=
  ∀ n, P9914221309451537587.a n = A121924 (n + 1)

end A121924

/-! ## A121924.P18058360915394206674

`∑[C(comp[∑[n]]-n, 2)-1-n]`
-/

namespace A121924.P18058360915394206674
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - 1 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P18058360915394206674

namespace A121924

/-- `∑[C(comp[∑[n]]-n, 2)-1-n]` -/
def P18058360915394206674.Spec : Prop :=
  ∀ n, P18058360915394206674.a n = A121924 (n + 1)

end A121924

/-! ## A121924.P11092810893467068984

`∑[(row(n)*(col(n)+1))%(row(n)+1)]`
-/

namespace A121924.P11092810893467068984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n * (SequenceMachineLib.triCol n + 1) % (SequenceMachineLib.triRow n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P11092810893467068984

namespace A121924

/-- `∑[(row(n)*(col(n)+1))%(row(n)+1)]` -/
def P11092810893467068984.Spec : Prop :=
  ∀ n, (P11092810893467068984.a n : ℤ) = A121924 (n + 1)

end A121924

/-! ## A121924.P18026522257178001485

`∑[A025581(n)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A121924

/-- `∑[A025581(n)]` -/
def P18026522257178001485.Spec : Prop :=
  ∀ n, P18026522257178001485.a n = A121924 (n + 1)

theorem P18026522257178001485.correct : P18026522257178001485.Spec := by
  intro n
  simp only [A121924, Nat.add_sub_cancel]

end A121924

/-! ## A121924.P7109287907164758771

`∑[log2(A130321(n))]`
-/

namespace A121924.P7109287907164758771
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A130321 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P7109287907164758771

namespace A121924

/-- `∑[log2(A130321(n))]` -/
def P7109287907164758771.Spec : Prop :=
  ∀ n, P7109287907164758771.a n = (A121924 (n + 1) : ℝ)

end A121924

/-! ## A121924.P7098891921475397869

`∑[val(A036561(n), 2)]`
-/

namespace A121924.P7098891921475397869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A036561 n).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P7098891921475397869

namespace A121924

/-- `∑[val(A036561(n), 2)]` -/
def P7098891921475397869.Spec : Prop :=
  ∀ n, (P7098891921475397869.a n : ℤ) = A121924 (n + 1)

end A121924

/-! ## A121924.P17705015447206056157

`∑[abs(∑[A167407(n)])]`
-/

namespace A121924.P17705015447206056157
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167407 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f2 j|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P17705015447206056157

namespace A121924

/-- `∑[abs(∑[A167407(n)])]` -/
def P17705015447206056157.Spec : Prop :=
  ∀ n, P17705015447206056157.a n = A121924 (n + 1)

end A121924

/-! ## A121924.P1756513617177823845

`∑[sqrt(A095831(n+1))]`
-/

namespace A121924.P1756513617177823845
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A095831 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P1756513617177823845

namespace A121924

/-- `∑[sqrt(A095831(n+1))]` -/
def P1756513617177823845.Spec : Prop :=
  ∀ n, P1756513617177823845.a n = (A121924 (n + 1) : ℝ)

end A121924

/-! ## A121924.P13237392870369383994

`∑[log2(A262616(n))/2]`
-/

namespace A121924.P13237392870369383994
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A262616 n : ℝ) / 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P13237392870369383994

namespace A121924

/-- `∑[log2(A262616(n))/2]` -/
def P13237392870369383994.Spec : Prop :=
  ∀ n, P13237392870369383994.a n = (A121924 (n + 1) : ℝ)

end A121924

/-! ## A121924.P715951077121418687

`∑[∑[1-A155124(n)]]`
-/

namespace A121924.P715951077121418687
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A155124 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P715951077121418687

namespace A121924

/-- `∑[∑[1-A155124(n)]]` -/
def P715951077121418687.Spec : Prop :=
  ∀ n, P715951077121418687.a n = A121924 (n + 1)

end A121924

/-! ## A121924.P13459221816776102745

`∑[A004736(n+1)-1]`
-/

namespace A121924.P13459221816776102745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P13459221816776102745

namespace A121924

/-- `∑[A004736(n+1)-1]` -/
def P13459221816776102745.Spec : Prop :=
  ∀ n, P13459221816776102745.a n = A121924 (n + 1)

end A121924

/-! ## A121924.P17168775887691421546

`∑[A057554(2*(n+1))]`
-/

namespace A121924.P17168775887691421546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057554 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121924.P17168775887691421546

namespace A121924

/-- `∑[A057554(2*(n+1))]` -/
def P17168775887691421546.Spec : Prop :=
  ∀ n, P17168775887691421546.a n = A121924 (n + 1)

end A121924

/-!
# A121925: a(n) = floor(n*(Pi^e + e^Pi)).

The programs for A121925, the canonical program `A121925.P11732988073024696344` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121925 has offset 0).

The definition of A121925 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(π^e+e^π))` (program `A121925.P11732988073024696344`, by `A121925.P11732988073024696344.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121925.P11732988073024696344

`floor(n*(π^e+e^π))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121925

/-- `floor(n*(π^e+e^π))` -/
def P11732988073024696344.Spec : Prop :=
  ∀ n, P11732988073024696344.a n = A121925 n

theorem P11732988073024696344.correct : P11732988073024696344.Spec := by
  intro n
  simp only [A121925]

end A121925

/-! ## A121925.P12233356636363486368

`ceil(n*(e^π+π^e))-A001221(2^ceil(log2(n+1)))`
-/

namespace A121925.P12233356636363486368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) * (Real.exp 1 ^ Real.pi + Real.pi ^ (Real.exp 1))⌉ - A001221 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌈Real.logb 2 (n + 1 : ℝ)⌉ : ℤ))).toNat

end

end A121925.P12233356636363486368

namespace A121925

/-- `ceil(n*(e^π+π^e))-A001221(2^ceil(log2(n+1)))` -/
def P12233356636363486368.Spec : Prop :=
  ∀ n, P12233356636363486368.a n = A121925 n

end A121925

/-! ## A121925.P18261880152405265618

`A121929(n)+A057428(n)`
-/

namespace A121925.P18261880152405265618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121929 n + A057428 n

end

end A121925.P18261880152405265618

namespace A121925

/-- `A121929(n)+A057428(n)` -/
def P18261880152405265618.Spec : Prop :=
  ∀ n, P18261880152405265618.a n = A121925 n

end A121925

/-! ## A121925.P11045767786415723730

`A121929(n)-A057427(n)`
-/

namespace A121925.P11045767786415723730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121929 n - A057427 n

end

end A121925.P11045767786415723730

namespace A121925

/-- `A121929(n)-A057427(n)` -/
def P11045767786415723730.Spec : Prop :=
  ∀ n, P11045767786415723730.a n = A121925 n

end A121925

/-! ## A121925.P8732604045024092645

`A121929(n)-A019426(2*n)`
-/

namespace A121925.P8732604045024092645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121929 n - A019426 (2 * n)

end

end A121925.P8732604045024092645

namespace A121925

/-- `A121929(n)-A019426(2*n)` -/
def P8732604045024092645.Spec : Prop :=
  ∀ n, P8732604045024092645.a n = A121925 n

end A121925

/-! ## A121925.P18375026826446661205

`A121929(n)-char[A284120(n+1)]`
-/

namespace A121925.P18375026826446661205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284120 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121929 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121925.P18375026826446661205

namespace A121925

/-- `A121929(n)-char[A284120(n+1)]` -/
def P18375026826446661205.Spec : Prop :=
  ∀ n, P18375026826446661205.a n = A121925 n

end A121925

/-! ## A121925.P11291343821511688075

`A121929(n)-A019426(A005843(n))²`
-/

namespace A121925.P11291343821511688075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121929 n - A019426 (A005843 n).toNat ^ 2

end

end A121925.P11291343821511688075

namespace A121925

/-- `A121929(n)-A019426(A005843(n))²` -/
def P11291343821511688075.Spec : Prop :=
  ∀ n, P11291343821511688075.a n = A121925 n

end A121925

/-! ## A121925.P8880545643203630978

`A121854(n)+A121929(n)-A121855(n)`
-/

namespace A121925.P8880545643203630978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121854 n + (A121929 n - A121855 n)

end

end A121925.P8880545643203630978

namespace A121925

/-- `A121854(n)+A121929(n)-A121855(n)` -/
def P8880545643203630978.Spec : Prop :=
  ∀ n, P8880545643203630978.a n = A121925 n

end A121925

/-! ## A121925.P11316898897140811268

`A121856(n)+A121929(n)-A121857(n)`
-/

namespace A121925.P11316898897140811268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121856 n + (A121929 n - A121857 n)

end

end A121925.P11316898897140811268

namespace A121925

/-- `A121856(n)+A121929(n)-A121857(n)` -/
def P11316898897140811268.Spec : Prop :=
  ∀ n, P11316898897140811268.a n = A121925 n

end A121925

/-! ## A121925.P7484620665274922741

`A121901(n)+A121929(n)-A121899(n)`
-/

namespace A121925.P7484620665274922741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121901 n + (A121929 n - A121899 n)

end

end A121925.P7484620665274922741

namespace A121925

/-- `A121901(n)+A121929(n)-A121899(n)` -/
def P7484620665274922741.Spec : Prop :=
  ∀ n, P7484620665274922741.a n = A121925 n

end A121925

/-! ## A121925.P12832120021893039110

`A121929(n)+A121930(n)-A121928(n)`
-/

namespace A121925.P12832120021893039110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121929 n + (A121930 n - A121928 n)

end

end A121925.P12832120021893039110

namespace A121925

/-- `A121929(n)+A121930(n)-A121928(n)` -/
def P12832120021893039110.Spec : Prop :=
  ∀ n, P12832120021893039110.a n = A121925 n

end A121925

/-! ## A121925.P6983325197078694748

`ceil(n*(e^π+π^e))-char[A319225(2*n+1)]`
-/

namespace A121925.P6983325197078694748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319225 (2 * n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) * (Real.exp 1 ^ Real.pi + Real.pi ^ (Real.exp 1))⌉ - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121925.P6983325197078694748

namespace A121925

/-- `ceil(n*(e^π+π^e))-char[A319225(2*n+1)]` -/
def P6983325197078694748.Spec : Prop :=
  ∀ n, P6983325197078694748.a n = A121925 n

end A121925

/-! ## A121925.P9200773174379716498

`A153151(A121929(n))`
-/

namespace A121925.P9200773174379716498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153151 (A121929 n).toNat

end

end A121925.P9200773174379716498

namespace A121925

/-- `A153151(A121929(n))` -/
def P9200773174379716498.Spec : Prop :=
  ∀ n, P9200773174379716498.a n = A121925 n

end A121925

/-! ## A121925.P9261970239031958144

`A121929(n)-A057428(n²)²`
-/

namespace A121925.P9261970239031958144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121929 n - A057428 (n ^ 2) ^ 2

end

end A121925.P9261970239031958144

namespace A121925

/-- `A121929(n)-A057428(n²)²` -/
def P9261970239031958144.Spec : Prop :=
  ∀ n, P9261970239031958144.a n = A121925 n

end A121925

/-!
# A121926: a(n) = prime(n) + n!.

The programs for A121926, the canonical program `A121926.P13845054217251830092` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121926 has offset 1).

The definition of A121926 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+1)+(n+1)!` (program `A121926.P13845054217251830092`, by `A121926.P13845054217251830092.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121926.P13845054217251830092

`A000040(n+1)+(n+1)!`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A121926

/-- `A000040(n+1)+(n+1)!` -/
def P13845054217251830092.Spec : Prop :=
  ∀ n, P13845054217251830092.a n = A121926 (n + 1)

theorem P13845054217251830092.correct : P13845054217251830092.Spec := by
  intro n
  simp only [A121926, Nat.add_sub_cancel]

end A121926

/-! ## A121926.P17380352323606640502

`eq[1, ∑{e}[n, #]]+(n+1)!`
-/

namespace A121926.P17380352323606640502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + Nat.factorial (n + 1)

end

end A121926.P17380352323606640502

namespace A121926

/-- `eq[1, ∑{e}[n, #]]+(n+1)!` -/
def P17380352323606640502.Spec : Prop :=
  ∀ n, (P17380352323606640502.a n : ℤ) = A121926 (n + 1)

end A121926

/-! ## A121926.P9494764486656202196

`record[∑{p}[n+2, #]]+(n+1)!`
-/

namespace A121926.P9494764486656202196
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + Nat.factorial (n + 1)

end

end A121926.P9494764486656202196

namespace A121926

/-- `record[∑{p}[n+2, #]]+(n+1)!` -/
def P9494764486656202196.Spec : Prop :=
  ∀ n, (P9494764486656202196.a n : ℤ) = A121926 (n + 1)

end A121926

/-! ## A121926.P5451687534416724058

`eq[n+1, ∑{d}[n, #]]+(n+1)!`
-/

namespace A121926.P5451687534416724058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + Nat.factorial (n + 1)

end

end A121926.P5451687534416724058

namespace A121926

/-- `eq[n+1, ∑{d}[n, #]]+(n+1)!` -/
def P5451687534416724058.Spec : Prop :=
  ∀ n, (P5451687534416724058.a n : ℤ) = A121926 (n + 1)

end A121926

/-! ## A121926.P14493511322528911663

`(1+n)!+Δ[A007504(n)]`
-/

namespace A121926.P14493511322528911663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (1 + n) : ℤ) + (f1 (n + 1) - f1 n)

end

end A121926.P14493511322528911663

namespace A121926

/-- `(1+n)!+Δ[A007504(n)]` -/
def P14493511322528911663.Spec : Prop :=
  ∀ n, P14493511322528911663.a n = A121926 (n + 1)

end A121926

/-! ## A121926.P8842438214816896984

`A008578(n+2)+∏[n+1]`
-/

namespace A121926.P8842438214816896984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2) + ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A121926.P8842438214816896984

namespace A121926

/-- `A008578(n+2)+∏[n+1]` -/
def P8842438214816896984.Spec : Prop :=
  ∀ n, P8842438214816896984.a n = A121926 (n + 1)

end A121926

/-! ## A121926.P9220698306237514323

`record[A006530(n+2)]+(n+1)!`
-/

namespace A121926.P9220698306237514323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (Nat.factorial (n + 1) : ℤ)

end

end A121926.P9220698306237514323

namespace A121926

/-- `record[A006530(n+2)]+(n+1)!` -/
def P9220698306237514323.Spec : Prop :=
  ∀ n, P9220698306237514323.a n = A121926 (n + 1)

end A121926

/-! ## A121926.P10954379720331487534

`record[A020639(n+2)]+(n+1)!`
-/

namespace A121926.P10954379720331487534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (Nat.factorial (n + 1) : ℤ)

end

end A121926.P10954379720331487534

namespace A121926

/-- `record[A020639(n+2)]+(n+1)!` -/
def P10954379720331487534.Spec : Prop :=
  ∀ n, P10954379720331487534.a n = A121926 (n + 1)

end A121926

/-! ## A121926.P70036483993083466

`(n+1)!+record[A000010(n+1)+1]`
-/

namespace A121926.P70036483993083466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121926.P70036483993083466

namespace A121926

/-- `(n+1)!+record[A000010(n+1)+1]` -/
def P70036483993083466.Spec : Prop :=
  ∀ n, P70036483993083466.a n = A121926 (n + 1)

end A121926

/-! ## A121926.P6064970760425801893

`A000142(n+1)+A000040(n+1)`
-/

namespace A121926.P6064970760425801893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (n + 1) + A000040 (n + 1)

end

end A121926.P6064970760425801893

namespace A121926

/-- `A000142(n+1)+A000040(n+1)` -/
def P6064970760425801893.Spec : Prop :=
  ∀ n, P6064970760425801893.a n = A121926 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6064970760425801893.correct : P6064970760425801893.Spec := by
  intro n
  simp only [A121926, Nat.add_sub_cancel, A121926.P6064970760425801893.a, A121926.P13845054217251830092.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000142, A000142.P3272619076580183195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A121926

/-!
# A121928: a(n) = ceiling(n*(e^Pi - Pi^e)).

The programs for A121928, the canonical program `A121928.P6163887505123670755` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121928 has offset 0).

The definition of A121928 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil(n*(e^π-π^e))` (program `A121928.P12779351506216530742`, by `A121928.P12779351506216530742.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121928.P6163887505123670755

`ceil(n*(exp(π)-π^e))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121928

/-- `ceil(n*(exp(π)-π^e))` -/
def P6163887505123670755.Spec : Prop :=
  ∀ n, P6163887505123670755.a n = A121928 n

theorem P6163887505123670755.correct : P6163887505123670755.Spec := by
  intro n
  simp only [A121928]

end A121928

/-! ## A121928.P12779351506216530742

`ceil(n*(e^π-π^e))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A121928.P12779351506216530742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) * (Real.exp 1 ^ Real.pi - Real.pi ^ (Real.exp 1))⌉

end

end A121928.P12779351506216530742

namespace A121928

/-- `ceil(n*(e^π-π^e))` -/
def P12779351506216530742.Spec : Prop :=
  ∀ n, P12779351506216530742.a n = A121928 n

/-- Found by the tactic `unfold_simp`. -/
theorem P12779351506216530742.correct : P12779351506216530742.Spec := by
  intro n
  simp only [A121928, Nat.add_sub_cancel, A121928.P12779351506216530742.a, A121928.P6163887505123670755.a, SequenceMachineLib.memo_apply]
  try simp

end A121928

/-! ## A121928.P11754723630725298246

`(A121930(n)+1)%(n+1)`
-/

namespace A121928.P11754723630725298246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121930 n + 1) (n + 1 : ℤ)

end

end A121928.P11754723630725298246

namespace A121928

/-- `(A121930(n)+1)%(n+1)` -/
def P11754723630725298246.Spec : Prop :=
  ∀ n, P11754723630725298246.a n = A121928 n

end A121928

/-! ## A121928.P16419876513039220845

`A121930(n)+A057427(n)`
-/

namespace A121928.P16419876513039220845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121930 n + A057427 n

end

end A121928.P16419876513039220845

namespace A121928

/-- `A121930(n)+A057427(n)` -/
def P16419876513039220845.Spec : Prop :=
  ∀ n, P16419876513039220845.a n = A121928 n

end A121928

/-! ## A121928.P17760563219966008510

`A121930(n)-A057428(n)`
-/

namespace A121928.P17760563219966008510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121930 n - A057428 n

end

end A121928.P17760563219966008510

namespace A121928

/-- `A121930(n)-A057428(n)` -/
def P17760563219966008510.Spec : Prop :=
  ∀ n, P17760563219966008510.a n = A121928 n

end A121928

/-! ## A121928.P4832897106312314059

`A121930(n)+A001065(A020639(n+1))`
-/

namespace A121928.P4832897106312314059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121930 n + A001065 (A020639 (n + 1)).toNat

end

end A121928.P4832897106312314059

namespace A121928

/-- `A121930(n)+A001065(A020639(n+1))` -/
def P4832897106312314059.Spec : Prop :=
  ∀ n, P4832897106312314059.a n = A121928 n

end A121928

/-! ## A121928.P666726653402016679

`A121855(n)+A121930(n)-A121854(n)`
-/

namespace A121928.P666726653402016679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121855 n + (A121930 n - A121854 n)

end

end A121928.P666726653402016679

namespace A121928

/-- `A121855(n)+A121930(n)-A121854(n)` -/
def P666726653402016679.Spec : Prop :=
  ∀ n, P666726653402016679.a n = A121928 n

end A121928

/-! ## A121928.P7548749740674270144

`A121857(n)+A121930(n)-A121856(n)`
-/

namespace A121928.P7548749740674270144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121857 n + (A121930 n - A121856 n)

end

end A121928.P7548749740674270144

namespace A121928

/-- `A121857(n)+A121930(n)-A121856(n)` -/
def P7548749740674270144.Spec : Prop :=
  ∀ n, P7548749740674270144.a n = A121928 n

end A121928

/-! ## A121928.P1843973835538429136

`A121929(n)+A121930(n)-A121925(n)`
-/

namespace A121928.P1843973835538429136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121929 n + (A121930 n - A121925 n)

end

end A121928.P1843973835538429136

namespace A121928

/-- `A121929(n)+A121930(n)-A121925(n)` -/
def P1843973835538429136.Spec : Prop :=
  ∀ n, P1843973835538429136.a n = A121928 n

end A121928

/-! ## A121928.P4904293551983102472

`A121930(n)+1-A010051(A000096(n+1)+1)`
-/

namespace A121928.P4904293551983102472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121930 n + (1 - A010051 (A000096 (n + 1) + 1).toNat)

end

end A121928.P4904293551983102472

namespace A121928

/-- `A121930(n)+1-A010051(A000096(n+1)+1)` -/
def P4904293551983102472.Spec : Prop :=
  ∀ n, P4904293551983102472.a n = A121928 n

end A121928

/-! ## A121928.P4982502480353203690

`A121930(n)+1-A010051(A000096(n+2))`
-/

namespace A121928.P4982502480353203690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121930 n + (1 - A010051 (A000096 (n + 2)).toNat)

end

end A121928.P4982502480353203690

namespace A121928

/-- `A121930(n)+1-A010051(A000096(n+2))` -/
def P4982502480353203690.Spec : Prop :=
  ∀ n, P4982502480353203690.a n = A121928 n

end A121928

/-! ## A121928.P812185806030333107

`A302203(n)+n-A178832(n)`
-/

namespace A121928.P812185806030333107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302203 n + ((n : ℤ) - A178832 n)

end

end A121928.P812185806030333107

namespace A121928

/-- `A302203(n)+n-A178832(n)` -/
def P812185806030333107.Spec : Prop :=
  ∀ n, P812185806030333107.a n = A121928 n

end A121928

/-!
# A121929: a(n) = ceiling(n*(e^Pi + Pi^e)).

The programs for A121929, the canonical program `A121929.P14835949815795357527` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121929 has offset 0).

The definition of A121929 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil(n*(e^π+π^e))` (program `A121929.P14835949815795357527`, by `A121929.P14835949815795357527.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121929.P14835949815795357527

`ceil(n*(e^π+π^e))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121929

/-- `ceil(n*(e^π+π^e))` -/
def P14835949815795357527.Spec : Prop :=
  ∀ n, P14835949815795357527.a n = A121929 n

theorem P14835949815795357527.correct : P14835949815795357527.Spec := by
  intro n
  simp only [A121929]

end A121929

/-! ## A121929.P5762026291554421216

`A121925(n)+char[n-(-1)^n]`
-/

namespace A121929.P5762026291554421216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (-1) ^ n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121925 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121929.P5762026291554421216

namespace A121929

/-- `A121925(n)+char[n-(-1)^n]` -/
def P5762026291554421216.Spec : Prop :=
  ∀ n, P5762026291554421216.a n = A121929 n

end A121929

/-! ## A121929.P11355933460169016621

`∑{e}[A020639(n+1), A121925(n)+#]`
-/

namespace A121929.P11355933460169016621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, (A121925 n + (Nat.factorization (f1 n).natAbs p : ℤ))

end

end A121929.P11355933460169016621

namespace A121929

/-- `∑{e}[A020639(n+1), A121925(n)+#]` -/
def P11355933460169016621.Spec : Prop :=
  ∀ n, P11355933460169016621.a n = A121929 n

end A121929

/-! ## A121929.P17937444759603404109

`A121855(n)+A121925(n)-A121854(n)`
-/

namespace A121929.P17937444759603404109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121855 n + (A121925 n - A121854 n)

end

end A121929.P17937444759603404109

namespace A121929

/-- `A121855(n)+A121925(n)-A121854(n)` -/
def P17937444759603404109.Spec : Prop :=
  ∀ n, P17937444759603404109.a n = A121929 n

end A121929

/-! ## A121929.P10992303675517557092

`A121857(n)+A121925(n)-A121856(n)`
-/

namespace A121929.P10992303675517557092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121857 n + (A121925 n - A121856 n)

end

end A121929.P10992303675517557092

namespace A121929

/-- `A121857(n)+A121925(n)-A121856(n)` -/
def P10992303675517557092.Spec : Prop :=
  ∀ n, P10992303675517557092.a n = A121929 n

end A121929

/-! ## A121929.P532454020681413132

`A121928(n)+A121925(n)-A121930(n)`
-/

namespace A121929.P532454020681413132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121928 n + A121925 n - A121930 n

end

end A121929.P532454020681413132

namespace A121929

/-- `A121928(n)+A121925(n)-A121930(n)` -/
def P532454020681413132.Spec : Prop :=
  ∀ n, P532454020681413132.a n = A121929 n

end A121929

/-! ## A121929.P14939593824825785134

`A016789(A008590(2*n))-(A057354(6*n)+2)`
-/

namespace A121929.P14939593824825785134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 (A008590 (2 * n)).toNat - (A057354 (6 * n) + 2)

end

end A121929.P14939593824825785134

namespace A121929

/-- `A016789(A008590(2*n))-(A057354(6*n)+2)` -/
def P14939593824825785134.Spec : Prop :=
  ∀ n, P14939593824825785134.a n = A121929 n

end A121929

/-! ## A121929.P9534284561438512516

`A153152(A121925(n))`
-/

namespace A121929.P9534284561438512516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (A121925 n).toNat

end

end A121929.P9534284561438512516

namespace A121929

/-- `A153152(A121925(n))` -/
def P9534284561438512516.Spec : Prop :=
  ∀ n, P9534284561438512516.a n = A121929 n

end A121929

/-!
# A121930: a(n) = floor(n*(e^Pi - Pi^e)).

The programs for A121930, the canonical program `A121930.P11086668406027745670` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121930 has offset 0).

The definition of A121930 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*(e^π-π^e))` (program `A121930.P10942907542367929480`, by `A121930.P10942907542367929480.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121930.P11086668406027745670

`floor(n*(exp(π)-π^e))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121930

/-- `floor(n*(exp(π)-π^e))` -/
def P11086668406027745670.Spec : Prop :=
  ∀ n, P11086668406027745670.a n = A121930 n

theorem P11086668406027745670.correct : P11086668406027745670.Spec := by
  intro n
  simp only [A121930]

end A121930

/-! ## A121930.P10942907542367929480

`floor(n*(e^π-π^e))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A121930.P10942907542367929480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * (Real.exp 1 ^ Real.pi - Real.pi ^ (Real.exp 1))⌋

end

end A121930.P10942907542367929480

namespace A121930

/-- `floor(n*(e^π-π^e))` -/
def P10942907542367929480.Spec : Prop :=
  ∀ n, P10942907542367929480.a n = A121930 n

/-- Found by the tactic `unfold_simp`. -/
theorem P10942907542367929480.correct : P10942907542367929480.Spec := by
  intro n
  simp only [A121930, Nat.add_sub_cancel, A121930.P10942907542367929480.a, A121930.P11086668406027745670.a, SequenceMachineLib.memo_apply]
  try simp

end A121930

/-! ## A121930.P8869210162525633221

`fp[A127450(n+1)+1]`
-/

namespace A121930.P8869210162525633221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127450 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A121930.P8869210162525633221

namespace A121930

/-- `fp[A127450(n+1)+1]` -/
def P8869210162525633221.Spec : Prop :=
  ∀ n, (P8869210162525633221.a n : ℤ) = A121930 n

end A121930

/-! ## A121930.P1671654315433392786

`(ceil(n*(exp(π)-π^e))*A228949(n+2)-1)%(n+1)`
-/

namespace A121930.P1671654315433392786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (⌈(n : ℝ) * (Real.exp Real.pi - Real.pi ^ (Real.exp 1))⌉ * A228949 (n + 2) - 1) (n + 1 : ℤ)

end

end A121930.P1671654315433392786

namespace A121930

/-- `(ceil(n*(exp(π)-π^e))*A228949(n+2)-1)%(n+1)` -/
def P1671654315433392786.Spec : Prop :=
  ∀ n, P1671654315433392786.a n = A121930 n

end A121930

/-! ## A121930.P5360566758053364620

`A121928(n)+A057428(n)`
-/

namespace A121930.P5360566758053364620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121928 n + A057428 n

end

end A121930.P5360566758053364620

namespace A121930

/-- `A121928(n)+A057428(n)` -/
def P5360566758053364620.Spec : Prop :=
  ∀ n, P5360566758053364620.a n = A121930 n

end A121930

/-! ## A121930.P3887594237357237451

`A121928(n)-A057427(n)`
-/

namespace A121930.P3887594237357237451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121928 n - A057427 n

end

end A121930.P3887594237357237451

namespace A121930

/-- `A121928(n)-A057427(n)` -/
def P3887594237357237451.Spec : Prop :=
  ∀ n, P3887594237357237451.a n = A121930 n

end A121930

/-! ## A121930.P9716269453827007684

`A121928(A004277(n)-n)-1`
-/

namespace A121930.P9716269453827007684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121928 (A004277 n - (n : ℤ)).toNat - 1

end

end A121930.P9716269453827007684

namespace A121930

/-- `A121928(A004277(n)-n)-1` -/
def P9716269453827007684.Spec : Prop :=
  ∀ n, P9716269453827007684.a n = A121930 n

end A121930

/-! ## A121930.P10844981953450107198

`A121928(n)-A260738(A001316(n))`
-/

namespace A121930.P10844981953450107198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121928 n - A260738 (A001316 n).toNat

end

end A121930.P10844981953450107198

namespace A121930

/-- `A121928(n)-A260738(A001316(n))` -/
def P10844981953450107198.Spec : Prop :=
  ∀ n, P10844981953450107198.a n = A121930 n

end A121930

/-! ## A121930.P18004340001327191250

`A121854(n)+A121928(n)-A121855(n)`
-/

namespace A121930.P18004340001327191250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121854 n + (A121928 n - A121855 n)

end

end A121930.P18004340001327191250

namespace A121930

/-- `A121854(n)+A121928(n)-A121855(n)` -/
def P18004340001327191250.Spec : Prop :=
  ∀ n, P18004340001327191250.a n = A121930 n

end A121930

/-! ## A121930.P18393605073284804914

`A121856(n)+A121928(n)-A121857(n)`
-/

namespace A121930.P18393605073284804914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121856 n + (A121928 n - A121857 n)

end

end A121930.P18393605073284804914

namespace A121930

/-- `A121856(n)+A121928(n)-A121857(n)` -/
def P18393605073284804914.Spec : Prop :=
  ∀ n, P18393605073284804914.a n = A121930 n

end A121930

/-! ## A121930.P10994557350692429735

`A121901(n)+A121928(n)-A121899(n)`
-/

namespace A121930.P10994557350692429735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121901 n + (A121928 n - A121899 n)

end

end A121930.P10994557350692429735

namespace A121930

/-- `A121901(n)+A121928(n)-A121899(n)` -/
def P10994557350692429735.Spec : Prop :=
  ∀ n, P10994557350692429735.a n = A121930 n

end A121930

/-! ## A121930.P2640598818395743876

`A121925(n)+A121928(n)-A121929(n)`
-/

namespace A121930.P2640598818395743876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121925 n + (A121928 n - A121929 n)

end

end A121930.P2640598818395743876

namespace A121930

/-- `A121925(n)+A121928(n)-A121929(n)` -/
def P2640598818395743876.Spec : Prop :=
  ∀ n, P2640598818395743876.a n = A121930 n

end A121930

/-! ## A121930.P16991154502190968224

`A121928(n)-A057428(n²)²`
-/

namespace A121930.P16991154502190968224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121928 n - A057428 (n ^ 2) ^ 2

end

end A121930.P16991154502190968224

namespace A121930

/-- `A121928(n)-A057428(n²)²` -/
def P16991154502190968224.Spec : Prop :=
  ∀ n, P16991154502190968224.a n = A121930 n

end A121930

/-! ## A121930.P645865539951472839

`A032615(A121854(n²))-A032615(n)`
-/

namespace A121930.P645865539951472839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032615 (A121854 (n ^ 2)).toNat - A032615 n

end

end A121930.P645865539951472839

namespace A121930

/-- `A032615(A121854(n²))-A032615(n)` -/
def P645865539951472839.Spec : Prop :=
  ∀ n, P645865539951472839.a n = A121930 n

end A121930

/-!
# A121933: Number of labeled digraphs with n arcs for which every vertex has indegree at least one and outdegree at least one.

The programs for A121933, there is no canonical definition to state claims against.
-/

/-! ## A121933.P3325306789129128057

`A132990(a(n-1))` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2`
-/

namespace A121933.P3325306789129128057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 2] fun n a =>
  A132990 (a (n - 1)).toNat

end

end A121933.P3325306789129128057

/-! ## A121933.P7571343128993841965

`A054916(eq[n^(n%2), ∑{digits}[n, #]])`
-/

namespace A121933.P7571343128993841965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ (n % 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054916 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A121933.P7571343128993841965

/-!
# A121934: Smallest positive number m such that m == i (mod i+1) for all 1<=i<=n.

The programs for A121934, the canonical program `A121934.P13105352355279889485` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121934 has offset 1).

The definition of A121934 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 232 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A121934.P13105352355279889485

`∑[abs(Δ[lcm(n, a(n-1))])]` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121934

/-- `∑[abs(Δ[lcm(n, a(n-1))])]` -/
def P13105352355279889485.Spec : Prop :=
  ∀ n, P13105352355279889485.a n = A121934 (n + 1)

theorem P13105352355279889485.correct : P13105352355279889485.Spec := by
  intro n
  simp only [A121934, Nat.add_sub_cancel]

end A121934

/-! ## A121934.P15456164815254106485

`lcm(1+a(n-1), n+1)-1` with `a(0)=1`
-/

namespace A121934.P15456164815254106485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lcm (1 + a (n - 1)) (n + 1 : ℤ) : ℤ) - 1

end

end A121934.P15456164815254106485

namespace A121934

/-- `lcm(1+a(n-1), n+1)-1` -/
def P15456164815254106485.Spec : Prop :=
  ∀ n, P15456164815254106485.a n = A121934 (n + 1)

end A121934

/-! ## A121934.P12364251425749698175

`or(1, A070198(n))`
-/

namespace A121934.P12364251425749698175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A070198 n)

end

end A121934.P12364251425749698175

namespace A121934

/-- `or(1, A070198(n))` -/
def P12364251425749698175.Spec : Prop :=
  ∀ n, P12364251425749698175.a n = A121934 (n + 1)

end A121934

/-! ## A121934.P11929692818042093248

`or(1, ∑[A119944(n)])`
-/

namespace A121934.P11929692818042093248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119944 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A121934.P11929692818042093248

namespace A121934

/-- `or(1, ∑[A119944(n)])` -/
def P11929692818042093248.Spec : Prop :=
  ∀ n, P11929692818042093248.a n = A121934 (n + 1)

end A121934

/-! ## A121934.P11073759084990847545

`lcm(2, A003418(n+1))-1`
-/

namespace A121934.P11073759084990847545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A003418 (n + 1)) : ℤ) - 1

end

end A121934.P11073759084990847545

namespace A121934

/-- `lcm(2, A003418(n+1))-1` -/
def P11073759084990847545.Spec : Prop :=
  ∀ n, P11073759084990847545.a n = A121934 (n + 1)

end A121934

/-! ## A121934.P593330033148676129

`A070198(A028310(n))`
-/

namespace A121934.P593330033148676129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070198 (A028310 n).toNat

end

end A121934.P593330033148676129

namespace A121934

/-- `A070198(A028310(n))` -/
def P593330033148676129.Spec : Prop :=
  ∀ n, P593330033148676129.a n = A121934 (n + 1)

end A121934

/-! ## A121934.P16294951492586800650

`A070198(n)+A000007(n)`
-/

namespace A121934.P16294951492586800650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070198 n + A000007 n

end

end A121934.P16294951492586800650

namespace A121934

/-- `A070198(n)+A000007(n)` -/
def P16294951492586800650.Spec : Prop :=
  ∀ n, P16294951492586800650.a n = A121934 (n + 1)

end A121934

/-! ## A121934.P1236785968298062123

`A255047(n)+A059794(n+1)`
-/

namespace A121934.P1236785968298062123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 n + A059794 (n + 1)

end

end A121934.P1236785968298062123

namespace A121934

/-- `A255047(n)+A059794(n+1)` -/
def P1236785968298062123.Spec : Prop :=
  ∀ n, P1236785968298062123.a n = A121934 (n + 1)

end A121934

/-! ## A121934.P7326211218235755882

`A060401(n+1)-A065475(n+1)`
-/

namespace A121934.P7326211218235755882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060401 (n + 1) - A065475 (n + 1)

end

end A121934.P7326211218235755882

namespace A121934

/-- `A060401(n+1)-A065475(n+1)` -/
def P7326211218235755882.Spec : Prop :=
  ∀ n, P7326211218235755882.a n = A121934 (n + 1)

end A121934

/-! ## A121934.P819313540742916275

`A089263(2*n+1)+A003418(n+1)`
-/

namespace A121934.P819313540742916275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089263 (2 * n + 1) + A003418 (n + 1)

end

end A121934.P819313540742916275

namespace A121934

/-- `A089263(2*n+1)+A003418(n+1)` -/
def P819313540742916275.Spec : Prop :=
  ∀ n, P819313540742916275.a n = A121934 (n + 1)

end A121934

/-! ## A121934.P6890746293327404966

`A003418(n+1)-A001065(A008578(n+1))`
-/

namespace A121934.P6890746293327404966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 (n + 1) - A001065 (A008578 (n + 1)).toNat

end

end A121934.P6890746293327404966

namespace A121934

/-- `A003418(n+1)-A001065(A008578(n+1))` -/
def P6890746293327404966.Spec : Prop :=
  ∀ n, P6890746293327404966.a n = A121934 (n + 1)

end A121934

/-! ## A121934.P13816152809637430170

`A003418(n+1)-A069513(A000961(n+1))`
-/

namespace A121934.P13816152809637430170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 (n + 1) - A069513 (A000961 (n + 1)).toNat

end

end A121934.P13816152809637430170

namespace A121934

/-- `A003418(n+1)-A069513(A000961(n+1))` -/
def P13816152809637430170.Spec : Prop :=
  ∀ n, P13816152809637430170.a n = A121934 (n + 1)

end A121934

/-! ## A121934.P18184835494736557076

`A003418(n+1)-A069513(A031218(n+1))`
-/

namespace A121934.P18184835494736557076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 (n + 1) - A069513 (A031218 (n + 1)).toNat

end

end A121934.P18184835494736557076

namespace A121934

/-- `A003418(n+1)-A069513(A031218(n+1))` -/
def P18184835494736557076.Spec : Prop :=
  ∀ n, P18184835494736557076.a n = A121934 (n + 1)

end A121934

/-! ## A121934.P11497354840312764634

`A003418(n+1)-A069513(A034699(n+1))`
-/

namespace A121934.P11497354840312764634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 (n + 1) - A069513 (A034699 (n + 1)).toNat

end

end A121934.P11497354840312764634

namespace A121934

/-- `A003418(n+1)-A069513(A034699(n+1))` -/
def P11497354840312764634.Spec : Prop :=
  ∀ n, P11497354840312764634.a n = A121934 (n + 1)

end A121934

/-! ## A121934.P5224564761091579719

`A003418(n+1)+A000005(n+2)-A212356(n+2)`
-/

namespace A121934.P5224564761091579719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 (n + 1) + A000005 (n + 2) - A212356 (n + 2)

end

end A121934.P5224564761091579719

namespace A121934

/-- `A003418(n+1)+A000005(n+2)-A212356(n+2)` -/
def P5224564761091579719.Spec : Prop :=
  ∀ n, P5224564761091579719.a n = A121934 (n + 1)

end A121934

/-!
# A121936: Number of digraphs with labeled vertices and labeled arcs, with n arcs and with no vertex of indegree 0 or outdegree 0.

The programs for A121936, there is no canonical definition to state claims against.
-/

/-! ## A121936.P3804044627829206918

`A296068(C(∑[n]+2, 2)-comp[2*(n+2)])`
-/

namespace A121936.P3804044627829206918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296068 (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j + 2) 2 - SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A121936.P3804044627829206918

/-!
# A121937: a(n) = least m >= 2 such that (n mod m) > (n+2 mod m).

The programs for A121937, there is no canonical definition to state claims against.
-/

/-! ## A121937.P15752227788673789284

`A090369(C(3+n, 2))`
-/

namespace A121937.P15752227788673789284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090369 (Nat.choose (3 + n) 2)

end

end A121937.P15752227788673789284

/-! ## A121937.P7266605315766258317

`A292269((n+2)*(n+3))`
-/

namespace A121937.P7266605315766258317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292269 ((n + 2) * (n + 3))

end

end A121937.P7266605315766258317

/-! ## A121937.P11562719003201332873

`A350640(A212760(n+1))`
-/

namespace A121937.P11562719003201332873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350640 (A212760 (n + 1)).toNat

end

end A121937.P11562719003201332873

/-! ## A121937.P8466130567433456144

`A291364(A173089(n+2))`
-/

namespace A121937.P8466130567433456144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291364 (A173089 (n + 2)).toNat

end

end A121937.P8466130567433456144

/-! ## A121937.P4544069017392071548

`A007978(A303609(n+1))`
-/

namespace A121937.P4544069017392071548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007978 (A303609 (n + 1)).toNat

end

end A121937.P4544069017392071548

/-!
# A121938: Primes of the form (3^k + 5^k)/2^3 = A074606(k)/8.

The programs for A121938, there is no canonical definition to state claims against.
-/

/-! ## A121938.P1709772872812172362

`A079773(A122853(n+1))`
-/

namespace A121938.P1709772872812172362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079773 (A122853 (n + 1)).toNat

end

end A121938.P1709772872812172362

/-!
# A121939: Palindromic numbers that contain the sum of their digits as a substring.

The programs for A121939, there is no canonical definition to state claims against.
-/

/-! ## A121939.P6890732370119317863

`∩[A002113(n+1), A052018(n+2)]`
-/

namespace A121939.P6890732370119317863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052018 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121939.P6890732370119317863

/-! ## A121939.P14609952335102054409

`filter[A052018(n+2), A136522(#)]`
-/

namespace A121939.P14609952335102054409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052018 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A121939.P14609952335102054409

/-! ## A121939.P17831218986981103844

`filter[A385158(n+1), A136522(#)]`
-/

namespace A121939.P17831218986981103844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385158 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A121939.P17831218986981103844

/-! ## A121939.P1229260061228600441

`filter[A249515(n+2), A136522(#)]`
-/

namespace A121939.P1229260061228600441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249515 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A121939.P1229260061228600441

/-! ## A121939.P6833256072188862688

`∩[A002113(n+1), A385158(n+1)]`
-/

namespace A121939.P6833256072188862688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385158 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121939.P6833256072188862688

/-!
# A121940: Product of the first n primes of the form 6k+1.

The programs for A121940, there is no canonical definition to state claims against.
-/

/-! ## A121940.P17250682661408481239

`∏[p?[3*n+1]]`
-/

namespace A121940.P17250682661408481239
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A121940.P17250682661408481239

/-! ## A121940.P13916958125285591293

`∏[or(1, p?[3*n-2])]`
-/

namespace A121940.P13916958125285591293
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A121940.P13916958125285591293

/-! ## A121940.P7542127074802272225

`∏[A002476(1+n)]`
-/

namespace A121940.P7542127074802272225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002476 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A121940.P7542127074802272225

/-! ## A121940.P4583911594901034904

`∏[A272409(n+1)]`
-/

namespace A121940.P4583911594901034904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272409 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A121940.P4583911594901034904

/-! ## A121940.P16341266624648958734

`∏[A007645(2+n)]`
-/

namespace A121940.P16341266624648958734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007645 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A121940.P16341266624648958734

/-!
# A121941: Number of unlabeled connected simple graphs with n nodes of degree 4 or less.

The programs for A121941, there is no canonical definition to state claims against.
-/

/-! ## A121941.P14197278153190365680

`A056172(A362893(n)²)+1`
-/

namespace A121941.P14197278153190365680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056172 (A362893 n ^ 2).toNat + 1

end

end A121941.P14197278153190365680

/-! ## A121941.P10562047031491494168

`A338546(A004148(n))+A102605(n)`
-/

namespace A121941.P10562047031491494168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338546 (A004148 n).toNat + A102605 n

end

end A121941.P10562047031491494168

/-! ## A121941.P11593889512863413952

`A112689(A350589(n)+A122366(n))`
-/

namespace A121941.P11593889512863413952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112689 (A350589 n + A122366 n).toNat

end

end A121941.P11593889512863413952

/-! ## A121941.P5610324127309130351

`A338546(A004148(n))+A253638(n+1)`
-/

namespace A121941.P5610324127309130351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338546 (A004148 n).toNat + A253638 (n + 1)

end

end A121941.P5610324127309130351

/-!
# A121942: Number of digraphs of hydrogen bonded water clusters.

The programs for A121942, there is no canonical definition to state claims against.
-/

/-! ## A121942.P13879148805287850046

`A049780(A144729(n+1)-6)`
-/

namespace A121942.P13879148805287850046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049780 (A144729 (n + 1) - 6).toNat

end

end A121942.P13879148805287850046

/-!
# A121944: Composite number of the form 4n^2+1.

The programs for A121944, the canonical program `A121944.P9025614470463117859` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121944 has offset 1).

The definition of A121944 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A094550, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A121944.P9025614470463117859

`4*A094550(n+1)²+1`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A121944

/-- `4*A094550(n+1)²+1` -/
def P9025614470463117859.Spec : Prop :=
  ∀ n, P9025614470463117859.a n = A121944 (n + 1)

theorem P9025614470463117859.correct : P9025614470463117859.Spec := by
  intro n
  simp only [A121944, Nat.add_sub_cancel]

end A121944

/-! ## A121944.P14925397603327933820

`1+4*A229134(n+1)`
-/

namespace A121944.P14925397603327933820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 4 * A229134 (n + 1)

end

end A121944.P14925397603327933820

namespace A121944

/-- `1+4*A229134(n+1)` -/
def P14925397603327933820.Spec : Prop :=
  ∀ n, P14925397603327933820.a n = A121944 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14925397603327933820.correct : P14925397603327933820.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121944] [A121944.P14925397603327933820.a, A121944.P9025614470463117859.a] [A094550, A094550.P16825257905070422651.f1, A094550.P16825257905070422651.f2, A094550.P16825257905070422651.a, A229134, A229134.P724337788217162620.a, A256970, A256970.P4368926325931601549.a, A125256, A125256.P6594384695739058371.f1, A125256.P6594384695739058371.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A228564, A228564.P4195238143443137268.a]

end A121944

/-! ## A121944.P6989560558325969976

`(2*A094550(n+1))²+1`
-/

namespace A121944.P6989560558325969976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A094550 (n + 1)) ^ 2 + 1

end

end A121944.P6989560558325969976

namespace A121944

/-- `(2*A094550(n+1))²+1` -/
def P6989560558325969976.Spec : Prop :=
  ∀ n, P6989560558325969976.a n = A121944 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P6989560558325969976.correct : P6989560558325969976.Spec := by
  intro n
  simp only [A121944, Nat.add_sub_cancel, A121944.P6989560558325969976.a, A121944.P9025614470463117859.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A121944

/-! ## A121944.P13590085106832795709

`A053755(A094550(n+1))`
-/

namespace A121944.P13590085106832795709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053755 (A094550 (n + 1)).toNat

end

end A121944.P13590085106832795709

namespace A121944

/-- `A053755(A094550(n+1))` -/
def P13590085106832795709.Spec : Prop :=
  ∀ n, P13590085106832795709.a n = A121944 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13590085106832795709.correct : P13590085106832795709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121944] [A121944.P13590085106832795709.a, A121944.P9025614470463117859.a] [A053755, A053755.P11748163540145338459.a, A094550, A094550.P16825257905070422651.f1, A094550.P16825257905070422651.f2, A094550.P16825257905070422651.a, A256970, A256970.P4368926325931601549.a, A125256, A125256.P6594384695739058371.f1, A125256.P6594384695739058371.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A228564, A228564.P4195238143443137268.a]

end A121944

/-! ## A121944.P13014670239025665609

`∩[A050800(n+1), A053755(n)]`
-/

namespace A121944.P13014670239025665609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053755 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121944.P13014670239025665609

namespace A121944

/-- `∩[A050800(n+1), A053755(n)]` -/
def P13014670239025665609.Spec : Prop :=
  ∀ n, (P13014670239025665609.a n : ℤ) = A121944 (n + 1)

end A121944

/-! ## A121944.P5343419118733356664

`∩[A050800(n+1), A389957(n+1)]`
-/

namespace A121944.P5343419118733356664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389957 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121944.P5343419118733356664

namespace A121944

/-- `∩[A050800(n+1), A389957(n+1)]` -/
def P5343419118733356664.Spec : Prop :=
  ∀ n, (P5343419118733356664.a n : ℤ) = A121944 (n + 1)

end A121944

/-! ## A121944.P15677860537806581595

`∩[A050800(n+1), A146328(n+1)]`
-/

namespace A121944.P15677860537806581595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146328 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121944.P15677860537806581595

namespace A121944

/-- `∩[A050800(n+1), A146328(n+1)]` -/
def P15677860537806581595.Spec : Prop :=
  ∀ n, (P15677860537806581595.a n : ℤ) = A121944 (n + 1)

end A121944

/-! ## A121944.P15012331205310842263

`∩[(2*n)²+1, A134406(n+1)]`
-/

namespace A121944.P15012331205310842263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ 2 + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134406 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121944.P15012331205310842263

namespace A121944

/-- `∩[(2*n)²+1, A134406(n+1)]` -/
def P15012331205310842263.Spec : Prop :=
  ∀ n, (P15012331205310842263.a n : ℤ) = A121944 (n + 1)

end A121944

/-! ## A121944.P2671399864917803310

`∩[A134406(n+1), A053755(n)]`
-/

namespace A121944.P2671399864917803310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134406 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053755 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121944.P2671399864917803310

namespace A121944

/-- `∩[A134406(n+1), A053755(n)]` -/
def P2671399864917803310.Spec : Prop :=
  ∀ n, (P2671399864917803310.a n : ℤ) = A121944 (n + 1)

end A121944

/-! ## A121944.P16153838181477414460

`∩[A134406(n+1), A146328(n+1)]`
-/

namespace A121944.P16153838181477414460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134406 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146328 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121944.P16153838181477414460

namespace A121944

/-- `∩[A134406(n+1), A146328(n+1)]` -/
def P16153838181477414460.Spec : Prop :=
  ∀ n, (P16153838181477414460.a n : ℤ) = A121944 (n + 1)

end A121944

/-! ## A121944.P9882698650551289539

`∩[A134406(n+1), A389957(n+1)]`
-/

namespace A121944.P9882698650551289539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134406 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389957 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121944.P9882698650551289539

namespace A121944

/-- `∩[A134406(n+1), A389957(n+1)]` -/
def P9882698650551289539.Spec : Prop :=
  ∀ n, (P9882698650551289539.a n : ℤ) = A121944 (n + 1)

end A121944

/-! ## A121944.P16100477844512943435

`∩[A050800(n+1), A214345(n)]`
-/

namespace A121944.P16100477844512943435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214345 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121944.P16100477844512943435

namespace A121944

/-- `∩[A050800(n+1), A214345(n)]` -/
def P16100477844512943435.Spec : Prop :=
  ∀ n, (P16100477844512943435.a n : ℤ) = A121944 (n + 1)

end A121944

/-! ## A121944.P7692947473184397049

`∩[A134406(n+1), A214345(n)]`
-/

namespace A121944.P7692947473184397049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134406 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214345 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121944.P7692947473184397049

namespace A121944

/-- `∩[A134406(n+1), A214345(n)]` -/
def P7692947473184397049.Spec : Prop :=
  ∀ n, (P7692947473184397049.a n : ℤ) = A121944 (n + 1)

end A121944

/-! ## A121944.P8621989271697842602

`∩[A050800(n+1), A080335(n)]`
-/

namespace A121944.P8621989271697842602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080335 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121944.P8621989271697842602

namespace A121944

/-- `∩[A050800(n+1), A080335(n)]` -/
def P8621989271697842602.Spec : Prop :=
  ∀ n, (P8621989271697842602.a n : ℤ) = A121944 (n + 1)

end A121944

/-! ## A121944.P5566118216052037699

`∩[A134406(n+1), A080335(n)]`
-/

namespace A121944.P5566118216052037699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134406 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080335 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121944.P5566118216052037699

namespace A121944

/-- `∩[A134406(n+1), A080335(n)]` -/
def P5566118216052037699.Spec : Prop :=
  ∀ n, (P5566118216052037699.a n : ℤ) = A121944 (n + 1)

end A121944

/-! ## A121944.P2385067434773396855

`∩[A050800(n+1), A245906(n+1)]`
-/

namespace A121944.P2385067434773396855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245906 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121944.P2385067434773396855

namespace A121944

/-- `∩[A050800(n+1), A245906(n+1)]` -/
def P2385067434773396855.Spec : Prop :=
  ∀ n, (P2385067434773396855.a n : ℤ) = A121944 (n + 1)

end A121944

/-! ## A121944.P15504815128066975596

`∩[A050800(n+1), A286264(n+1)]`
-/

namespace A121944.P15504815128066975596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286264 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121944.P15504815128066975596

namespace A121944

/-- `∩[A050800(n+1), A286264(n+1)]` -/
def P15504815128066975596.Spec : Prop :=
  ∀ n, (P15504815128066975596.a n : ℤ) = A121944 (n + 1)

end A121944

/-! ## A121944.P15918882833352362858

`∩[A134406(n+1), A245906(n+1)]`
-/

namespace A121944.P15918882833352362858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134406 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245906 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121944.P15918882833352362858

namespace A121944

/-- `∩[A134406(n+1), A245906(n+1)]` -/
def P15918882833352362858.Spec : Prop :=
  ∀ n, (P15918882833352362858.a n : ℤ) = A121944 (n + 1)

end A121944

/-! ## A121944.P684545201518902856

`∩[A134406(n+1), A286264(n+1)]`
-/

namespace A121944.P684545201518902856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134406 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286264 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121944.P684545201518902856

namespace A121944

/-- `∩[A134406(n+1), A286264(n+1)]` -/
def P684545201518902856.Spec : Prop :=
  ∀ n, (P684545201518902856.a n : ℤ) = A121944 (n + 1)

end A121944

/-! ## A121944.P16459548249554969113

`A002522(2*A094550(n+1))`
-/

namespace A121944.P16459548249554969113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 (2 * A094550 (n + 1)).toNat

end

end A121944.P16459548249554969113

namespace A121944

/-- `A002522(2*A094550(n+1))` -/
def P16459548249554969113.Spec : Prop :=
  ∀ n, P16459548249554969113.a n = A121944 (n + 1)

end A121944

/-!
# A121945: a(n) is the sum of the first n factorials in decreasing powers from n to 1. a(n) = Sum_{k = 1..n} k!^(n-k+1).

The programs for A121945, the canonical program `A121945.P283086472135262416` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121945 has offset 1).

The definition of A121945 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A121945.anchor (n : ℕ) : (A121945 (n + 1) : ℚ) = ∑ k ∈ Finset.range (n + 1), (Nat.factorial (k + 1) : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ)` in `Proof.A121.A121945`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121945.P283086472135262416

`∑{#}[n, (#+1)!^(n+1-#)]`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121945

/-- `∑{#}[n, (#+1)!^(n+1-#)]` -/
def P283086472135262416.Spec : Prop :=
  ∀ n, P283086472135262416.a n = (A121945 (n + 1) : ℚ)

end A121945

/-! ## A121945.P17149515405281885436

`∑{#}[n, (#+1)!^(n+1-(#+1)+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A121945.P17149515405281885436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial (k + 1) : ℚ) ^ ((n + 1 : ℤ) - (k + 1 : ℤ) + 1 : ℤ)

end

end A121945.P17149515405281885436

namespace A121945

/-- `∑{#}[n, (#+1)!^(n+1-(#+1)+1)]` -/
def P17149515405281885436.Spec : Prop :=
  ∀ n, P17149515405281885436.a n = (A121945 (n + 1) : ℚ)

end A121945

/-! ## A121945.P17539581926463156191

`A056162(n+2)-2`
-/

namespace A121945.P17539581926463156191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056162 (n + 2) - 2

end

end A121945.P17539581926463156191

namespace A121945

/-- `A056162(n+2)-2` -/
def P17539581926463156191.Spec : Prop :=
  ∀ n, P17539581926463156191.a n = A121945 (n + 1)

end A121945

/-! ## A121945.P13301361778057275029

`record[Δ[A056162(A056926(n))]]`
-/

namespace A121945.P13301361778057275029
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056162 (A056926 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121945.P13301361778057275029

namespace A121945

/-- `record[Δ[A056162(A056926(n))]]` -/
def P13301361778057275029.Spec : Prop :=
  ∀ n, P13301361778057275029.a n = A121945 (n + 1)

end A121945

/-! ## A121945.P3549802890022121817

`record[Δ[A056162(A004736(n+1))]]`
-/

namespace A121945.P3549802890022121817
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056162 (A004736 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121945.P3549802890022121817

namespace A121945

/-- `record[Δ[A056162(A004736(n+1))]]` -/
def P3549802890022121817.Spec : Prop :=
  ∀ n, P3549802890022121817.a n = A121945 (n + 1)

end A121945

/-!
# A121946: Let r be the matrix {{1,1},{0,1}} and b={{1,0},{1,0}}. Let A be the semigroup generated by r and b. a(n) is the number of words of length n in A.

The programs for A121946, there is no canonical definition to state claims against.
-/

/-! ## A121946.P11319534951917130446

`∑[A034891(abs(1-n))]`
-/

namespace A121946.P11319534951917130446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034891 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121946.P11319534951917130446

/-! ## A121946.P2241005231963559543

`∑[∑[A000607(abs(1-n))]]+1`
-/

namespace A121946.P2241005231963559543
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000607 |1 - (n : ℤ)|.toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A121946.P2241005231963559543

/-! ## A121946.P14231935101196634833

`A034891(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A121946.P14231935101196634833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A034891 (n - 1) + a (n - 1)

end

end A121946.P14231935101196634833

/-! ## A121946.P572201861509558611

`∑[A034891(n)-A000607(n)]+1`
-/

namespace A121946.P572201861509558611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034891 n - A000607 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A121946.P572201861509558611

/-! ## A121946.P816677696864985168

`A024000(A034891(n))+∑[A034891(n)]`
-/

namespace A121946.P816677696864985168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034891 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (A034891 n).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121946.P816677696864985168

/-!
# A121948: Floor of n-th 3-almost prime / n.

The programs for A121948, the canonical program `A121948.P15508955238869912252` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121948 has offset 1).

The definition of A121948 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A014612, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A121948.P15508955238869912252

`floor(A014612(n+1)/(n+1))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A121948

/-- `floor(A014612(n+1)/(n+1))` -/
def P15508955238869912252.Spec : Prop :=
  ∀ n, P15508955238869912252.a n = A121948 (n + 1)

theorem P15508955238869912252.correct : P15508955238869912252.Spec := by
  intro n
  simp only [A121948, Nat.add_sub_cancel]

end A121948

/-!
# A121949: Number of isomeric aza-benzenoids with one nitrogen atom and n hexagons.

The programs for A121949, there is no canonical definition to state claims against.
-/

/-! ## A121949.P7193509529000207782

`A057354(A373930(n+1)+A000032(n))`
-/

namespace A121949.P7193509529000207782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057354 (A373930 (n + 1) + A000032 n).toNat

end

end A121949.P7193509529000207782

/-! ## A121949.P2376630064606736818

`A110656(A256583(n+1)+A256561(n+1))`
-/

namespace A121949.P2376630064606736818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (A256583 (n + 1) + A256561 (n + 1)).toNat

end

end A121949.P2376630064606736818

/-!
# A121950: Number of isomeric aza-benzenoids with two nitrogen atoms and n hexagons.

The programs for A121950, there is no canonical definition to state claims against.
-/

/-! ## A121950.P18329627928366188619

`A193416(A360730(n+1))-A018676(3*(n+1))`
-/

namespace A121950.P18329627928366188619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193416 (A360730 (n + 1)).toNat - A018676 (3 * (n + 1))

end

end A121950.P18329627928366188619

/-!
# A121953: a(n) = (n-2)*a(n-2) + a(n-3), with a(1)=0, a(2)=1, a(3)=1.

The programs for A121953, the canonical program `A121953.P10000235442565009127` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121953 has offset 1).

The definition of A121953 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n-1)*a(n-2)+a(n-3)` (program `A121953.P10000235442565009127`, by `A121953.P10000235442565009127.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121953.P10000235442565009127

`(n-1)*a(n-2)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121953

/-- `(n-1)*a(n-2)+a(n-3)` -/
def P10000235442565009127.Spec : Prop :=
  ∀ n, P10000235442565009127.a n = A121953 (n + 1)

theorem P10000235442565009127.correct : P10000235442565009127.Spec := by
  intro n
  simp only [A121953, Nat.add_sub_cancel]

end A121953

/-! ## A121953.P11671001809932566225

`a(n-3)-(1-n)*a(n-2)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A121953.P11671001809932566225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  a (n - 3) - (1 - (n : ℤ)) * a (n - 2)

end

end A121953.P11671001809932566225

namespace A121953

/-- `a(n-3)-(1-n)*a(n-2)` -/
def P11671001809932566225.Spec : Prop :=
  ∀ n, P11671001809932566225.a n = A121953 (n + 1)

end A121953

/-! ## A121953.P13085046281714381702

`a(n-3)+a(n-2)*A023443(n)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A121953.P13085046281714381702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  a (n - 3) + a (n - 2) * A023443 n

end

end A121953.P13085046281714381702

namespace A121953

/-- `a(n-3)+a(n-2)*A023443(n)` -/
def P13085046281714381702.Spec : Prop :=
  ∀ n, P13085046281714381702.a n = A121953 (n + 1)

end A121953

/-! ## A121953.P5109157030654905656

`A257639(∑[n!+1]+1)-1`
-/

namespace A121953.P5109157030654905656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257639 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - 1

end

end A121953.P5109157030654905656

namespace A121953

/-- `A257639(∑[n!+1]+1)-1` -/
def P5109157030654905656.Spec : Prop :=
  ∀ n, P5109157030654905656.a n = A121953 (n + 1)

end A121953

/-! ## A121953.P11989314584329745759

`A171367(A219324(n+1))-A075199(n+1)`
-/

namespace A121953.P11989314584329745759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171367 (A219324 (n + 1)).toNat - A075199 (n + 1)

end

end A121953.P11989314584329745759

namespace A121953

/-- `A171367(A219324(n+1))-A075199(n+1)` -/
def P11989314584329745759.Spec : Prop :=
  ∀ n, P11989314584329745759.a n = A121953 (n + 1)

end A121953

/-!
# A121955: Expansion of x^2*(9 + 8*x - 8*x^2)/((1+x-x^2)*(1-2*x-4*x^2)).

The programs for A121955, the canonical program `A121955.P14759033086868853432` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121955 has offset 1).

The definition of A121955 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((9x+8x^2-8x^3)/(1-x-7x^2-2x^3+4x^4))` (program `A121955.P14759033086868853432`, by `A121955.P14759033086868853432.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121955.P14759033086868853432

`ogf((9x+8x^2-8x^3)/(1-x-7x^2-2x^3+4x^4))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121955

/-- `ogf((9x+8x^2-8x^3)/(1-x-7x^2-2x^3+4x^4))` -/
def P14759033086868853432.Spec : Prop :=
  ∀ n, P14759033086868853432.a n = A121955 (n + 1)

theorem P14759033086868853432.correct : P14759033086868853432.Spec := by
  intro n
  simp only [A121955, Nat.add_sub_cancel]

end A121955

/-! ## A121955.P2824422519943043015

`a(n-1)+7*a(n-2)+2*a(n-3)-4*a(n-4)` with `a(0)=0, a(1)=9, a(2)=17, a(3)=72`
-/

namespace A121955.P2824422519943043015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 9, 17, 72] fun n a =>
  a (n - 1) + 7 * a (n - 2) + 2 * a (n - 3) - 4 * a (n - 4)

end

end A121955.P2824422519943043015

namespace A121955

/-- `a(n-1)+7*a(n-2)+2*a(n-3)-4*a(n-4)` -/
def P2824422519943043015.Spec : Prop :=
  ∀ n, P2824422519943043015.a n = A121955 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2824422519943043015.correct : P2824422519943043015.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121955, Nat.add_sub_cancel, A121955.P2824422519943043015.a, A121955.P14759033086868853432.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A121955

/-! ## A121955.P15372552067583207620

`((-1)^(n+1)*A000045(n+3)+2^(n+1)*(5*A000045(n+2)-4*A000045(n+1)))/3`
-/

namespace A121955.P15372552067583207620
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ (n + 1) * A000045 (n + 3) + (2 ^ (n + 1) : ℤ) * (5 * A000045 (n + 2) - 4 * A000045 (n + 1)) : ℚ) / 3

end

end A121955.P15372552067583207620

namespace A121955

/-- `((-1)^(n+1)*A000045(n+3)+2^(n+1)*(5*A000045(n+2)-4*A000045(n+1)))/3` -/
def P15372552067583207620.Spec : Prop :=
  ∀ n, P15372552067583207620.a n = (A121955 (n + 1) : ℚ)

end A121955

/-! ## A121955.P521547655800895411

`Δ[A094633(n)+∑[A093042(n)]]`
-/

namespace A121955.P521547655800895411
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093042 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094633 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A121955.P521547655800895411

namespace A121955

/-- `Δ[A094633(n)+∑[A093042(n)]]` -/
def P521547655800895411.Spec : Prop :=
  ∀ n, P521547655800895411.a n = A121955 (n + 1)

end A121955

/-! ## A121955.P6734394596217233083

`A093042(n+1)+Δ[A094633(n)]`
-/

namespace A121955.P6734394596217233083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094633 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093042 (n + 1) + (f1 (n + 1) - f1 n)

end

end A121955.P6734394596217233083

namespace A121955

/-- `A093042(n+1)+Δ[A094633(n)]` -/
def P6734394596217233083.Spec : Prop :=
  ∀ n, P6734394596217233083.a n = A121955 (n + 1)

end A121955

/-! ## A121955.P35876241953053909

`A093042(n+1)+A094633(n+1)-A094633(n)`
-/

namespace A121955.P35876241953053909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093042 (n + 1) + (A094633 (n + 1) - A094633 n)

end

end A121955.P35876241953053909

namespace A121955

/-- `A093042(n+1)+A094633(n+1)-A094633(n)` -/
def P35876241953053909.Spec : Prop :=
  ∀ n, P35876241953053909.a n = A121955 (n + 1)

end A121955

/-!
# A121956: a(n) = a(n-1) + (n-2)*a(n-2) + a(n-3) starting a(0)=0, a(1)=a(2)=1.

The programs for A121956, the canonical program `A121956.P14076684783713542451` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121956 has offset 0).

The definition of A121956 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+(n-2)*a(n-2)+a(n-3)` (program `A121956.P14076684783713542451`, by `A121956.P14076684783713542451.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121956.P14076684783713542451

`a(n-1)+(n-2)*a(n-2)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121956

/-- `a(n-1)+(n-2)*a(n-2)+a(n-3)` -/
def P14076684783713542451.Spec : Prop :=
  ∀ n, P14076684783713542451.a n = A121956 n

theorem P14076684783713542451.correct : P14076684783713542451.Spec := by
  intro n
  simp only [A121956]

end A121956

/-!
# A121957: Expansion of x^2*(43 -11*x -148*x^2 +23*x^3)/(1 -2*x -7*x^2 +7*x^3 +12*x^4 -2*x^5).

The programs for A121957, the canonical program `A121957.P358683693038549102` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121957 has offset 1).

The definition of A121957 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((43x-11x^2-148x^3+23x^4)/(1-2x-7x^2+7x^3+12x^4-2x^5))` (program `A121957.P358683693038549102`, by `A121957.P358683693038549102.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121957.P358683693038549102

`ogf((43x-11x^2-148x^3+23x^4)/(1-2x-7x^2+7x^3+12x^4-2x^5))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121957

/-- `ogf((43x-11x^2-148x^3+23x^4)/(1-2x-7x^2+7x^3+12x^4-2x^5))` -/
def P358683693038549102.Spec : Prop :=
  ∀ n, P358683693038549102.a n = A121957 (n + 1)

theorem P358683693038549102.correct : P358683693038549102.Spec := by
  intro n
  simp only [A121957, Nat.add_sub_cancel]

end A121957

/-!
# A121958: a(n) = a(n-2) + (n^2 - 3*n + 1)*a(n-1) with a(1)=0, a(2)=1, a(3)=1.

The programs for A121958, the canonical program `A121958.P13839248102942583514` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121958 has offset 1).

The definition of A121958 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-2)+((n+1)²-3*(n+1)+1)*a(n-1)` (program `A121958.P13839248102942583514`, by `A121958.P13839248102942583514.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121958.P13839248102942583514

`a(n-2)+((n+1)²-3*(n+1)+1)*a(n-1)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121958

/-- `a(n-2)+((n+1)²-3*(n+1)+1)*a(n-1)` -/
def P13839248102942583514.Spec : Prop :=
  ∀ n, P13839248102942583514.a n = A121958 (n + 1)

theorem P13839248102942583514.correct : P13839248102942583514.Spec := by
  intro n
  simp only [A121958, Nat.add_sub_cancel]

end A121958

/-! ## A121958.P5725211619403494164

`A045331(A303760(a(n-1)))` with `a(0)=0, a(1)=1, a(2)=1, a(3)=6`
-/

namespace A121958.P5725211619403494164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1, 6] fun n a =>
  A045331 (A303760 (a (n - 1)).toNat).toNat

end

end A121958.P5725211619403494164

namespace A121958

/-- `A045331(A303760(a(n-1)))` -/
def P5725211619403494164.Spec : Prop :=
  ∀ n, P5725211619403494164.a n = A121958 (n + 1)

end A121958

/-!
# A121959: a(n) = (n-3)*a(n-1) + a(n-4), with a(1)=0, a(2)=1, a(3)=2, a(4)=3.

The programs for A121959, the canonical program `A121959.P2665810980284333640` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121959 has offset 1).

The definition of A121959 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n-2)*a(n-1)+a(n-4)` (program `A121959.P2665810980284333640`, by `A121959.P2665810980284333640.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121959.P2665810980284333640

`(n-2)*a(n-1)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121959

/-- `(n-2)*a(n-1)+a(n-4)` -/
def P2665810980284333640.Spec : Prop :=
  ∀ n, P2665810980284333640.a n = A121959 (n + 1)

theorem P2665810980284333640.correct : P2665810980284333640.Spec := by
  intro n
  simp only [A121959, Nat.add_sub_cancel]

end A121959

/-! ## A121959.P11148368540318781739

`A091226(A020105(n)+n)`
-/

namespace A121959.P11148368540318781739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091226 (A020105 n + (n : ℤ)).toNat

end

end A121959.P11148368540318781739

namespace A121959

/-- `A091226(A020105(n)+n)` -/
def P11148368540318781739.Spec : Prop :=
  ∀ n, P11148368540318781739.a n = A121959 (n + 1)

end A121959

/-! ## A121959.P16233046742069997141

`A132270(A016777(2*(n-1)*a(n-1)-a(n-2)))` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A121959.P16233046742069997141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  A132270 (A016777 (2 * (((n : ℤ) - 1) * a (n - 1)) - a (n - 2)).toNat).toNat

end

end A121959.P16233046742069997141

namespace A121959

/-- `A132270(A016777(2*(n-1)*a(n-1)-a(n-2)))` -/
def P16233046742069997141.Spec : Prop :=
  ∀ n, P16233046742069997141.a n = A121959 (n + 1)

end A121959

/-! ## A121959.P2232528144718068166

`A008618(A339440(n)+A094023(2*(n+2)))`
-/

namespace A121959.P2232528144718068166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 (A339440 n + A094023 (2 * (n + 2))).toNat

end

end A121959.P2232528144718068166

namespace A121959

/-- `A008618(A339440(n)+A094023(2*(n+2)))` -/
def P2232528144718068166.Spec : Prop :=
  ∀ n, P2232528144718068166.a n = A121959 (n + 1)

end A121959

/-!
# A121960: Expansion of g.f. x*(1 +30*x +49*x^2 -71*x^3 -116*x^4)/((1+2*x)*(1-2*x^2) *(1-2*x-4*x^2)).

The programs for A121960, the canonical program `A121960.P15048382793454256013` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121960 has offset 1).

The definition of A121960 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+30x+49x^2-71x^3-116x^4)/(1-10x^2-8x^3+16x^4+16x^5))` (program `A121960.P15048382793454256013`, by `A121960.P15048382793454256013.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121960.P11350275140019188531

`10*a(n-2)+8*a(n-3)-16*a(n-4)-16*a(n-5)` with `a(0)=1, a(1)=30, a(2)=59, a(3)=237, a(4)=698`
-/

namespace A121960.P11350275140019188531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 30, 59, 237, 698] fun n a =>
  10 * a (n - 2) + 8 * a (n - 3) - 16 * a (n - 4) - 16 * a (n - 5)

end

end A121960.P11350275140019188531

namespace A121960

/-- `10*a(n-2)+8*a(n-3)-16*a(n-4)-16*a(n-5)` -/
def P11350275140019188531.Spec : Prop :=
  ∀ n, P11350275140019188531.a n = A121960 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11350275140019188531.correct : P11350275140019188531.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121960, Nat.add_sub_cancel, A121960.P11350275140019188531.a, A121960.P15048382793454256013.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A121960

/-! ## A121960.P15048382793454256013

`ogf((1+30x+49x^2-71x^3-116x^4)/(1-10x^2-8x^3+16x^4+16x^5))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121960

/-- `ogf((1+30x+49x^2-71x^3-116x^4)/(1-10x^2-8x^3+16x^4+16x^5))` -/
def P15048382793454256013.Spec : Prop :=
  ∀ n, P15048382793454256013.a n = A121960 (n + 1)

theorem P15048382793454256013.correct : P15048382793454256013.Spec := by
  intro n
  simp only [A121960, Nat.add_sub_cancel]

end A121960

/-!
# A121961: Expansion of g.f.: 1/( (1+2*x)*(1-2*x-4*x^2)*(1-2*x^2)^2 ).

The programs for A121961, the canonical program `A121961.P14393634825344399707` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121961 has offset 0).

The definition of A121961 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-12x^2-8x^3+36x^4+32x^5-32x^6-32x^7))` (program `A121961.P14393634825344399707`, by `A121961.P14393634825344399707.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121961.P14393634825344399707

`ogf(1/(1-12x^2-8x^3+36x^4+32x^5-32x^6-32x^7))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121961

/-- `ogf(1/(1-12x^2-8x^3+36x^4+32x^5-32x^6-32x^7))` -/
def P14393634825344399707.Spec : Prop :=
  ∀ n, P14393634825344399707.a n = A121961 n

theorem P14393634825344399707.correct : P14393634825344399707.Spec := by
  intro n
  simp only [A121961]

end A121961

/-! ## A121961.P13108549039998989477

`ceil(xor(1, n)/2)*A096667(A316980(n))`
-/

namespace A121961.P13108549039998989477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 n : ℚ) / 2⌉ * A096667 (A316980 n).toNat

end

end A121961.P13108549039998989477

namespace A121961

/-- `ceil(xor(1, n)/2)*A096667(A316980(n))` -/
def P13108549039998989477.Spec : Prop :=
  ∀ n, P13108549039998989477.a n = A121961 n

end A121961

/-!
# A121963: Expansion of x^2*(1 + 2*x + 7*x^2 - 3*x^3 + x^4)/(1 - 26*x^3 - x^6).

The programs for A121963, the canonical program `A121963.P18182417351959549706` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121963 has offset 1).

The definition of A121963 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x+2x^2+7x^3-3x^4+x^5)/(1-26x^3-x^6))` (program `A121963.P18182417351959549706`, by `A121963.P18182417351959549706.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121963.P795155847865887877

`26*a(n-3)+a(n-6)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=7, a(4)=23, a(5)=53`
-/

namespace A121963.P795155847865887877
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 7, 23, 53] fun n a =>
  26 * a (n - 3) + a (n - 6)

end

end A121963.P795155847865887877

namespace A121963

/-- `26*a(n-3)+a(n-6)` -/
def P795155847865887877.Spec : Prop :=
  ∀ n, (P795155847865887877.a n : ℤ) = A121963 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P795155847865887877.correct : P795155847865887877.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121963, Nat.add_sub_cancel, A121963.P795155847865887877.a, A121963.P18182417351959549706.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A121963

/-! ## A121963.P18182417351959549706

`ogf((x+2x^2+7x^3-3x^4+x^5)/(1-26x^3-x^6))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121963

/-- `ogf((x+2x^2+7x^3-3x^4+x^5)/(1-26x^3-x^6))` -/
def P18182417351959549706.Spec : Prop :=
  ∀ n, P18182417351959549706.a n = A121963 (n + 1)

theorem P18182417351959549706.correct : P18182417351959549706.Spec := by
  intro n
  simp only [A121963, Nat.add_sub_cancel]

end A121963

/-! ## A121963.P14935950400550249707

`A080405(Δ[∏[A155940(n+1)]])`
-/

namespace A121963.P14935950400550249707
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155940 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080405 (f1 (n + 1) - f1 n).toNat

end

end A121963.P14935950400550249707

namespace A121963

/-- `A080405(Δ[∏[A155940(n+1)]])` -/
def P14935950400550249707.Spec : Prop :=
  ∀ n, P14935950400550249707.a n = A121963 (n + 1)

end A121963

/-!
# A121966: a(n) = a(n-1) - (n-1)*a(n-2), with a(0) = 1, a(1) = 2.

The programs for A121966, the canonical program `A121966.P9033503086846636359` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121966 has offset 0).

The definition of A121966 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)-(n-1)*a(n-2)` (program `A121966.P9033503086846636359`, by `A121966.P9033503086846636359.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121966.P9033503086846636359

`a(n-1)-(n-1)*a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121966

/-- `a(n-1)-(n-1)*a(n-2)` -/
def P9033503086846636359.Spec : Prop :=
  ∀ n, P9033503086846636359.a n = A121966 n

theorem P9033503086846636359.correct : P9033503086846636359.Spec := by
  intro n
  simp only [A121966]

end A121966

/-! ## A121966.P7609910153266126361

`(1-n)*a(n-2)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A121966.P7609910153266126361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (1 - (n : ℤ)) * a (n - 2) + a (n - 1)

end

end A121966.P7609910153266126361

namespace A121966

/-- `(1-n)*a(n-2)+a(n-1)` -/
def P7609910153266126361.Spec : Prop :=
  ∀ n, P7609910153266126361.a n = A121966 n

end A121966

/-! ## A121966.P9668157990627776129

`a(n-1)+a(n-2)/(1-n)^-1` with `a(0)=1, a(1)=2`
-/

namespace A121966.P9668157990627776129
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + a (n - 2) / (1 - (n : ℤ) : ℚ) ^ (-1 : ℤ)

end

end A121966.P9668157990627776129

namespace A121966

/-- `a(n-1)+a(n-2)/(1-n)^-1` -/
def P9668157990627776129.Spec : Prop :=
  ∀ n, P9668157990627776129.a n = (A121966 n : ℚ)

end A121966

/-! ## A121966.P3314656450424977292

`a(n-1)-a(n-2)*A023443(n)` with `a(0)=1, a(1)=2`
-/

namespace A121966.P3314656450424977292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) - a (n - 2) * A023443 n

end

end A121966.P3314656450424977292

namespace A121966

/-- `a(n-1)-a(n-2)*A023443(n)` -/
def P3314656450424977292.Spec : Prop :=
  ∀ n, P3314656450424977292.a n = A121966 n

end A121966

/-!
# A121967: Binary expansion of root of cos x = x.

The programs for A121967, there is no canonical definition to state claims against.
-/

/-! ## A121967.P12001455196665986218

`ceil(atan(Δ[A182101(n)]))`
-/

namespace A121967.P12001455196665986218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182101 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (f1 (n + 1) - f1 n : ℝ)⌉

end

end A121967.P12001455196665986218

/-! ## A121967.P2362279166119592060

`A000045(Δ[A182101(n)]+1)`
-/

namespace A121967.P2362279166119592060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182101 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (f1 (n + 1) - f1 n + 1).toNat

end

end A121967.P2362279166119592060

/-! ## A121967.P16365930017183489749

`A003415(Δ[A182101(n)]+1)`
-/

namespace A121967.P16365930017183489749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182101 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (f1 (n + 1) - f1 n + 1).toNat

end

end A121967.P16365930017183489749

/-! ## A121967.P365052291140508963

`A000007(1-Δ[A182101(n)])`
-/

namespace A121967.P365052291140508963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182101 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (1 - (f1 (n + 1) - f1 n)).toNat

end

end A121967.P365052291140508963

/-! ## A121967.P7263702968729661316

`A000700(1-Δ[A182101(n)])`
-/

namespace A121967.P7263702968729661316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182101 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 (1 - (f1 (n + 1) - f1 n)).toNat

end

end A121967.P7263702968729661316

/-! ## A121967.P2371736514507568882

`A001221(Δ[A182101(n)]+2)`
-/

namespace A121967.P2371736514507568882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182101 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (f1 (n + 1) - f1 n + 2).toNat

end

end A121967.P2371736514507568882

/-! ## A121967.P8597316564711780967

`A001222(Δ[A182101(n)]+2)`
-/

namespace A121967.P8597316564711780967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182101 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (f1 (n + 1) - f1 n + 2).toNat

end

end A121967.P8597316564711780967

/-! ## A121967.P8234506379454025557

`A000161(2-Δ[A182101(n)])`
-/

namespace A121967.P8234506379454025557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182101 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000161 (2 - (f1 (n + 1) - f1 n)).toNat

end

end A121967.P8234506379454025557

/-! ## A121967.P2525096456828810372

`A003849(2-Δ[A182101(n)])`
-/

namespace A121967.P2525096456828810372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182101 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003849 (2 - (f1 (n + 1) - f1 n)).toNat

end

end A121967.P2525096456828810372

/-! ## A121967.P13591430484399483444

`A008683(Δ[A182101(n)]+5)`
-/

namespace A121967.P13591430484399483444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182101 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (f1 (n + 1) - f1 n + 5).toNat

end

end A121967.P13591430484399483444

/-!
# A121968: a(n) = 2*a(n-1) - a(n-2) + n + 1.

The programs for A121968, the canonical program `A121968.P10566213458025629875` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121968 has offset 1).

The definition of A121968 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)-a(n-2)+n+1` (program `A121968.P10566213458025629875`, by `A121968.P10566213458025629875.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121968.P9412481520797644349

`C(n+1, 3)+n²+1`
-/

namespace A121968.P9412481520797644349
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 3 + n ^ 2 + 1

end

end A121968.P9412481520797644349

namespace A121968

/-- `C(n+1, 3)+n²+1` -/
def P9412481520797644349.Spec : Prop :=
  ∀ n, (P9412481520797644349.a n : ℤ) = A121968 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9412481520797644349.correct : P9412481520797644349.Spec := by
  sequence_tactic Tactics.keepers_merged [A121968] [A121968.P9412481520797644349.a, A121968.P10566213458025629875.a] []

end A121968

/-! ## A121968.P832052993882320602

`ogf((1-2x+4x^2-2x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A121968.P832052993882320602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 4, -2] [1, -4, 6, -4, 1] n

end

end A121968.P832052993882320602

namespace A121968

/-- `ogf((1-2x+4x^2-2x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P832052993882320602.Spec : Prop :=
  ∀ n, P832052993882320602.a n = A121968 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P832052993882320602.correct : P832052993882320602.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121968, Nat.add_sub_cancel, A121968.P832052993882320602.a, A121968.P10566213458025629875.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A121968

/-! ## A121968.P10566213458025629875

`2*a(n-1)-a(n-2)+n+1` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121968

/-- `2*a(n-1)-a(n-2)+n+1` -/
def P10566213458025629875.Spec : Prop :=
  ∀ n, P10566213458025629875.a n = A121968 (n + 1)

theorem P10566213458025629875.correct : P10566213458025629875.Spec := by
  intro n
  simp only [A121968, Nat.add_sub_cancel]

end A121968

/-! ## A121968.P5743958760896333543

`∑[abs(∑[1+n]-2)]`
-/

namespace A121968.P5743958760896333543
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 2|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121968.P5743958760896333543

namespace A121968

/-- `∑[abs(∑[1+n]-2)]` -/
def P5743958760896333543.Spec : Prop :=
  ∀ n, P5743958760896333543.a n = A121968 (n + 1)

end A121968

/-! ## A121968.P18193314224149061738

`C(n+3, 3)-2*n`
-/

namespace A121968.P18193314224149061738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 3) 3 : ℤ) - (2 * n : ℤ)

end

end A121968.P18193314224149061738

namespace A121968

/-- `C(n+3, 3)-2*n` -/
def P18193314224149061738.Spec : Prop :=
  ∀ n, P18193314224149061738.a n = A121968 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P18193314224149061738.correct : P18193314224149061738.Spec := by
  sequence_tactic Tactics.offset_window_closers [A121968] [A121968.P18193314224149061738.a, A121968.P10566213458025629875.a] []

end A121968

/-! ## A121968.P13789277170140560457

`∑[C(n, 2)]+n²+1`
-/

namespace A121968.P13789277170140560457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 + 1)

end

end A121968.P13789277170140560457

namespace A121968

/-- `∑[C(n, 2)]+n²+1` -/
def P13789277170140560457.Spec : Prop :=
  ∀ n, (P13789277170140560457.a n : ℤ) = A121968 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13789277170140560457.correct : P13789277170140560457.Spec := by
  sequence_tactic Tactics.keepers_merged [A121968] [A121968.P13789277170140560457.f1, A121968.P13789277170140560457.a, A121968.P10566213458025629875.a] []

end A121968

/-! ## A121968.P3645226820462510285

`∑[n²]-(C(n, 3)-1)`
-/

namespace A121968.P3645226820462510285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((Nat.choose n 3 : ℤ) - 1)

end

end A121968.P3645226820462510285

namespace A121968

/-- `∑[n²]-(C(n, 3)-1)` -/
def P3645226820462510285.Spec : Prop :=
  ∀ n, P3645226820462510285.a n = A121968 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3645226820462510285.correct : P3645226820462510285.Spec := by
  sequence_tactic Tactics.keepers_merged [A121968] [A121968.P3645226820462510285.f1, A121968.P3645226820462510285.a, A121968.P10566213458025629875.a] []

end A121968

/-! ## A121968.P11134366817350496542

`∑[∑[n]]+C(n, 2)+1`
-/

namespace A121968.P11134366817350496542
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose n 2 + 1

end

end A121968.P11134366817350496542

namespace A121968

/-- `∑[∑[n]]+C(n, 2)+1` -/
def P11134366817350496542.Spec : Prop :=
  ∀ n, (P11134366817350496542.a n : ℤ) = A121968 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11134366817350496542.correct : P11134366817350496542.Spec := by
  sequence_tactic Tactics.keepers_merged [A121968] [A121968.P11134366817350496542.f2, A121968.P11134366817350496542.f1, A121968.P11134366817350496542.a, A121968.P10566213458025629875.a] []

end A121968

/-! ## A121968.P10618949281801919978

`abs(C(n+3, 3)-n)-n`
-/

namespace A121968.P10618949281801919978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.choose (n + 3) 3 : ℤ) - (n : ℤ)| - (n : ℤ)

end

end A121968.P10618949281801919978

namespace A121968

/-- `abs(C(n+3, 3)-n)-n` -/
def P10618949281801919978.Spec : Prop :=
  ∀ n, P10618949281801919978.a n = A121968 (n + 1)

end A121968

/-! ## A121968.P18115465448854275977

`∑[a(n-1)+n+1]` with `a(0)=1, a(1)=1`
-/

namespace A121968.P18115465448854275977
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) + (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121968.P18115465448854275977

namespace A121968

/-- `∑[a(n-1)+n+1]` -/
def P18115465448854275977.Spec : Prop :=
  ∀ n, (P18115465448854275977.a n : ℤ) = A121968 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P18115465448854275977.correct : P18115465448854275977.Spec := by
  sequence_tactic Tactics.keepers_merged [A121968] [A121968.P18115465448854275977.f1, A121968.P18115465448854275977.a, A121968.P10566213458025629875.a] []

end A121968

/-! ## A121968.P5396208015583392215

`∑[∑[n+1]]-lcm(2, 2*n)`
-/

namespace A121968.P5396208015583392215
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.lcm 2 (2 * n) : ℤ)

end

end A121968.P5396208015583392215

namespace A121968

/-- `∑[∑[n+1]]-lcm(2, 2*n)` -/
def P5396208015583392215.Spec : Prop :=
  ∀ n, P5396208015583392215.a n = A121968 (n + 1)

end A121968

/-! ## A121968.P710932809437860501

`2-∑[a(n-1)-1-n]` with `a(0)=1`
-/

namespace A121968.P710932809437860501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - 1 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121968.P710932809437860501

namespace A121968

/-- `2-∑[a(n-1)-1-n]` -/
def P710932809437860501.Spec : Prop :=
  ∀ n, P710932809437860501.a n = A121968 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P710932809437860501.correct : P710932809437860501.Spec := by
  sequence_tactic Tactics.keepers_merged [A121968] [A121968.P710932809437860501.f1, A121968.P710932809437860501.a, A121968.P10566213458025629875.a] []

end A121968

/-! ## A121968.P3669661477433867266

`-(Δ[-C(n+3, 4)]+2*n)`
-/

namespace A121968.P3669661477433867266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Nat.choose (n + 3) 4 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f1 (n + 1) - f1 n + (2 * n : ℤ))

end

end A121968.P3669661477433867266

namespace A121968

/-- `-(Δ[-C(n+3, 4)]+2*n)` -/
def P3669661477433867266.Spec : Prop :=
  ∀ n, P3669661477433867266.a n = A121968 (n + 1)

end A121968

/-! ## A121968.P9602943481462675978

`∑[∑[n+1]]-record[and(n, n+1)]`
-/

namespace A121968.P9602943481462675978
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n) : ℤ)

end

end A121968.P9602943481462675978

namespace A121968

/-- `∑[∑[n+1]]-record[and(n, n+1)]` -/
def P9602943481462675978.Spec : Prop :=
  ∀ n, P9602943481462675978.a n = A121968 (n + 1)

end A121968

/-! ## A121968.P10458812649923474383

`a(n-2)+(n+1)²-4` with `a(0)=1, a(1)=2`
-/

namespace A121968.P10458812649923474383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + (((n + 1) ^ 2 : ℤ) - 4)

end

end A121968.P10458812649923474383

namespace A121968

/-- `a(n-2)+(n+1)²-4` -/
def P10458812649923474383.Spec : Prop :=
  ∀ n, P10458812649923474383.a n = A121968 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10458812649923474383.correct : P10458812649923474383.Spec := by
  sequence_tactic Tactics.keepers_merged [A121968] [A121968.P10458812649923474383.a, A121968.P10566213458025629875.a] []

end A121968

/-! ## A121968.P5184084408665531191

`∑[∑[n+1]-gcd(2, 2*n)]+2`
-/

namespace A121968.P5184084408665531191
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (Nat.gcd 2 (2 * n) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A121968.P5184084408665531191

namespace A121968

/-- `∑[∑[n+1]-gcd(2, 2*n)]+2` -/
def P5184084408665531191.Spec : Prop :=
  ∀ n, P5184084408665531191.a n = A121968 (n + 1)

end A121968

/-! ## A121968.P8157113226209344496

`∑[∑[n+1]]-xor(1, 2*n+1)`
-/

namespace A121968.P8157113226209344496
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.xor 1 (2 * n + 1) : ℤ)

end

end A121968.P8157113226209344496

namespace A121968

/-- `∑[∑[n+1]]-xor(1, 2*n+1)` -/
def P8157113226209344496.Spec : Prop :=
  ∀ n, P8157113226209344496.a n = A121968 (n + 1)

end A121968

/-! ## A121968.P15945507341789218915

`∑[∑[n-1]]+lcm(n, n+1)+2`
-/

namespace A121968.P15945507341789218915
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (Nat.lcm n (n + 1) + 2 : ℤ)

end

end A121968.P15945507341789218915

namespace A121968

/-- `∑[∑[n-1]]+lcm(n, n+1)+2` -/
def P15945507341789218915.Spec : Prop :=
  ∀ n, P15945507341789218915.a n = A121968 (n + 1)

end A121968

/-! ## A121968.P12636215745972503291

`∑[2*n]-(n-1-∑[C(n, 2)])`
-/

namespace A121968.P12636215745972503291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n : ℤ) - 1 - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ))

end

end A121968.P12636215745972503291

namespace A121968

/-- `∑[2*n]-(n-1-∑[C(n, 2)])` -/
def P12636215745972503291.Spec : Prop :=
  ∀ n, P12636215745972503291.a n = A121968 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12636215745972503291.correct : P12636215745972503291.Spec := by
  sequence_tactic Tactics.offset_window_closers [A121968] [A121968.P12636215745972503291.f1, A121968.P12636215745972503291.f2, A121968.P12636215745972503291.a, A121968.P10566213458025629875.a] []

end A121968

/-! ## A121968.P1948037607006403672

`floor(a(n-1)+C(n+2, 2))-2` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A121968.P1948037607006403672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (Nat.choose (n + 2) 2 : ℤ) - 2

end

end A121968.P1948037607006403672

namespace A121968

/-- `floor(a(n-1)+C(n+2, 2))-2` -/
def P1948037607006403672.Spec : Prop :=
  ∀ n, P1948037607006403672.a n = A121968 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1948037607006403672.correct : P1948037607006403672.Spec := by
  sequence_tactic Tactics.keepers_merged [A121968] [A121968.P1948037607006403672.a, A121968.P10566213458025629875.a] []

end A121968

/-!
# A121971: a(n) is the smallest number such that pi(n) divides n a record-breaking prime number of times.

The programs for A121971, there is no canonical definition to state claims against.
-/

/-! ## A121971.P1143970546798462292

`A038625(A000040(n+1))`
-/

namespace A121971.P1143970546798462292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038625 (A000040 (n + 1)).toNat

end

end A121971.P1143970546798462292

/-! ## A121971.P10552290690779478084

`A038625(eq[1, ∑{e}[n, #]])`
-/

namespace A121971.P10552290690779478084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038625 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A121971.P10552290690779478084

/-! ## A121971.P8034223482448982465

`A087241(A037168(n+1))`
-/

namespace A121971.P8034223482448982465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087241 (A037168 (n + 1)).toNat

end

end A121971.P8034223482448982465

/-!
# A121976: Increasing sequence of odd primes such that abundancy(a(1)*...*a(n)) < 2, where abundancy(k) = A000203(k)/k. Generates "near perfect numbers".

The programs for A121976, there is no canonical definition to state claims against.
-/

/-! ## A121976.P2816287632876712249

`A248714(A365574(n))`
-/

namespace A121976.P2816287632876712249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248714 (A365574 n).toNat

end

end A121976.P2816287632876712249

/-!
# A121978: Numbers k such that (2*k^2)^8 + 1 is prime.

The programs for A121978, there is no canonical definition to state claims against.
-/

/-! ## A121978.P13760904232643600288

`record[A056926(A006314(n+4)/2)]`
-/

namespace A121978.P13760904232643600288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (SequenceMachineLib.roundAway ((A006314 (n + 4) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121978.P13760904232643600288

/-! ## A121978.P10618677276885904770

`eq[1, A194003(2*n²)]`
-/

namespace A121978.P10618677276885904770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194003 (2 * n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A121978.P10618677276885904770

/-! ## A121978.P4453459716211650673

`lt[(1-A194003(2*n*n))², 1]`
-/

namespace A121978.P4453459716211650673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A194003 (2 * n * n)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A121978.P4453459716211650673

/-! ## A121978.P11189934736841899329

`lt[A194003(∑[a(n-1)+4]), 2]+1` with `a(0)=2`
-/

namespace A121978.P11189934736841899329
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f2 =>
  f2 (n - 1) + 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194003 (∑ j ∈ Finset.range (n + 1), f2 j)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n + 1

end

end A121978.P11189934736841899329

/-! ## A121978.P2579722888582983645

`lt[A194003(A001105(n+1)), 2]+1`
-/

namespace A121978.P2579722888582983645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194003 (A001105 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A121978.P2579722888582983645

/-!
# A121979: Numbers k such that (2*k^2)^4 + 1 is prime.

The programs for A121979, there is no canonical definition to state claims against.
-/

/-! ## A121979.P17608826557979500259

`eq[1, A193929(2*n²)]`
-/

namespace A121979.P17608826557979500259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193929 (2 * n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A121979.P17608826557979500259

/-! ## A121979.P5566942280803280799

`eq[2, A193562(2*n²)]`
-/

namespace A121979.P5566942280803280799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193562 (2 * n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A121979.P5566942280803280799

/-! ## A121979.P17140018090794575120

`lt[A193562(2*(n+1)²), 4]+1`
-/

namespace A121979.P17140018090794575120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193562 (2 * (n + 1) ^ 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A121979.P17140018090794575120

/-!
# A121980: Positive integers z, without duplication, in x^3+y^3=z^2.

The programs for A121980, there is no canonical definition to state claims against.
-/

/-! ## A121980.P16170881783708306053

`∪[A038597(n+1), A217248(n+2)]`
-/

namespace A121980.P16170881783708306053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217248 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A121980.P16170881783708306053

/-! ## A121980.P13807762037126406117

`sqrt(∩[A045980(n+2), n²])`
-/

namespace A121980.P13807762037126406117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045980 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n : ℝ)

end

end A121980.P13807762037126406117

/-! ## A121980.P4184404885224906993

`record[A056926(A045980(n+2))]`
-/

namespace A121980.P4184404885224906993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A045980 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121980.P4184404885224906993

/-! ## A121980.P4122528274143256054

`eq[A101979(n+1), A151553(A164652(n))]`
-/

namespace A121980.P4122528274143256054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101979 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151553 (A164652 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A121980.P4122528274143256054

/-!
# A121982: Numbers k such that k^2 + 15 is prime.

The programs for A121982, there is no canonical definition to state claims against.
-/

/-! ## A121982.P418112547836005179

`sqrt(A243450(1+n)-15)`
-/

namespace A121982.P418112547836005179
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A243450 (1 + n) - 15 : ℝ)

end

end A121982.P418112547836005179

/-! ## A121982.P8372939681025939978

`sqrt(p?[n²+15]-15)`
-/

namespace A121982.P8372939681025939978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 15

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 15 : ℝ)

end

end A121982.P8372939681025939978

/-! ## A121982.P10831494420623021070

`sqrt(∩[A086303(n+1), n²])`
-/

namespace A121982.P10831494420623021070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086303 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n : ℝ)

end

end A121982.P10831494420623021070

/-! ## A121982.P1976083450543722810

`eq[1, A001222(n²+15)]`
-/

namespace A121982.P1976083450543722810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n ^ 2 + 15)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A121982.P1976083450543722810

/-! ## A121982.P16657846705944522947

`eq[2, A000005(n²+15)]`
-/

namespace A121982.P16657846705944522947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n ^ 2 + 15)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A121982.P16657846705944522947

/-!
# A121984: a(n) = number of solutions to the Diophantine equation x+y^2+z^3=n^4 with positive x,y,z all distinct.

The programs for A121984, there is no canonical definition to state claims against.
-/

/-! ## A121984.P13837916260415993881

`∑[n*A282429(3*n+1)]-2*n`
-/

namespace A121984.P13837916260415993881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A282429 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (2 * n : ℤ)

end

end A121984.P13837916260415993881

/-!
# A121985: Denominator of PolyLog(-n, 1/n).

The programs for A121985, there is no canonical definition to state claims against.
-/

/-! ## A121985.P14125238685938848951

`gcd(n²²², A229561(2*(n+1)))`
-/

namespace A121985.P14125238685938848951
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (((n ^ 2) ^ 2) ^ 2 : ℤ) (A229561 (2 * (n + 1)))

end

end A121985.P14125238685938848951

/-!
# A121986: Expansion of x*(-1+2*x-3*x^3+x^4)/((x^3+x^2+x-1) * (x-1)^2).

The programs for A121986, the canonical program `A121986.P15969950501105509836` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121986 has offset 1).

The definition of A121986 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x+3x^3-x^4)/(1-3x+2x^2+x^4-x^5))` (program `A121986.P15969950501105509836`, by `A121986.P15969950501105509836.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121986.P15969950501105509836

`ogf((1-2x+3x^3-x^4)/(1-3x+2x^2+x^4-x^5))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121986

/-- `ogf((1-2x+3x^3-x^4)/(1-3x+2x^2+x^4-x^5))` -/
def P15969950501105509836.Spec : Prop :=
  ∀ n, P15969950501105509836.a n = A121986 (n + 1)

theorem P15969950501105509836.correct : P15969950501105509836.Spec := by
  intro n
  simp only [A121986, Nat.add_sub_cancel]

end A121986

/-! ## A121986.P11662521751701745419

`3*a(n-1)-2*a(n-2)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=4, a(4)=8`
-/

namespace A121986.P11662521751701745419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 4, 8] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) - a (n - 4) + a (n - 5)

end

end A121986.P11662521751701745419

namespace A121986

/-- `3*a(n-1)-2*a(n-2)-a(n-4)+a(n-5)` -/
def P11662521751701745419.Spec : Prop :=
  ∀ n, P11662521751701745419.a n = A121986 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11662521751701745419.correct : P11662521751701745419.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121986, Nat.add_sub_cancel, A121986.P11662521751701745419.a, A121986.P15969950501105509836.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A121986

/-! ## A121986.P11994737426817513731

`1-(a(n-4)-a(n-1)-a(n-1))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=4`
-/

namespace A121986.P11994737426817513731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 4] fun n a =>
  1 - (a (n - 4) - a (n - 1) - a (n - 1))

end

end A121986.P11994737426817513731

namespace A121986

/-- `1-(a(n-4)-a(n-1)-a(n-1))` -/
def P11994737426817513731.Spec : Prop :=
  ∀ n, P11994737426817513731.a n = A121986 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11994737426817513731.correct : P11994737426817513731.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121986, Nat.add_sub_cancel, A121986.P11994737426817513731.a, A121986.P15969950501105509836.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A121986

/-! ## A121986.P7130198022655041997

`A000213(n)+∑[A192804(n)-1]`
-/

namespace A121986.P7130198022655041997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192804 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121986.P7130198022655041997

namespace A121986

/-- `A000213(n)+∑[A192804(n)-1]` -/
def P7130198022655041997.Spec : Prop :=
  ∀ n, P7130198022655041997.a n = A121986 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7130198022655041997.correct : P7130198022655041997.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121986] [A121986.P7130198022655041997.f1, A121986.P7130198022655041997.a, A121986.P15969950501105509836.a] [A000213, A000213.P15684087444544399495.a, A192804, A192804.P8468806043529360004.a]

end A121986

/-! ## A121986.P4790991237370408172

`2*a(n-1)-a(n-4)+1` with `a(0)=1, a(1)=1, a(2)=1, a(3)=4`
-/

namespace A121986.P4790991237370408172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 4] fun n a =>
  2 * a (n - 1) - a (n - 4) + 1

end

end A121986.P4790991237370408172

namespace A121986

/-- `2*a(n-1)-a(n-4)+1` -/
def P4790991237370408172.Spec : Prop :=
  ∀ n, P4790991237370408172.a n = A121986 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4790991237370408172.correct : P4790991237370408172.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121986, Nat.add_sub_cancel, A121986.P4790991237370408172.a, A121986.P15969950501105509836.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A121986

/-! ## A121986.P4519044811136098030

`A145027(n+1)-A325473(n+1)`
-/

namespace A121986.P4519044811136098030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145027 (n + 1) - A325473 (n + 1)

end

end A121986.P4519044811136098030

namespace A121986

/-- `A145027(n+1)-A325473(n+1)` -/
def P4519044811136098030.Spec : Prop :=
  ∀ n, P4519044811136098030.a n = A121986 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4519044811136098030.correct : P4519044811136098030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121986] [A121986.P4519044811136098030.a, A121986.P15969950501105509836.a] [A145027, A145027.P14368156603503912894.a, A325473, A325473.P7376271496463965132.a]

end A121986

/-! ## A121986.P364511343398723697

`A196787(n+2)-2*A000073(n)`
-/

namespace A121986.P364511343398723697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196787 (n + 2) - 2 * A000073 n

end

end A121986.P364511343398723697

namespace A121986

/-- `A196787(n+2)-2*A000073(n)` -/
def P364511343398723697.Spec : Prop :=
  ∀ n, P364511343398723697.a n = A121986 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P364511343398723697.correct : P364511343398723697.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121986] [A121986.P364511343398723697.a, A121986.P15969950501105509836.a] [A000073, A000073.P7141908421961241923.a, A196787, A196787.P4180462883691837538.a]

end A121986

/-! ## A121986.P10333641582623916638

`∑[A248098(n+1)]-record[A001590(n)]`
-/

namespace A121986.P10333641582623916638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

end

end A121986.P10333641582623916638

namespace A121986

/-- `∑[A248098(n+1)]-record[A001590(n)]` -/
def P10333641582623916638.Spec : Prop :=
  ∀ n, P10333641582623916638.a n = A121986 (n + 1)

end A121986

/-! ## A121986.P11903972612474741503

`∑[A214899(n)-A192804(n)]-A000073(n)`
-/

namespace A121986.P11903972612474741503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214899 n - A192804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000073 n

end

end A121986.P11903972612474741503

namespace A121986

/-- `∑[A214899(n)-A192804(n)]-A000073(n)` -/
def P11903972612474741503.Spec : Prop :=
  ∀ n, P11903972612474741503.a n = A121986 (n + 1)

end A121986

/-! ## A121986.P3809511672666922235

`A081172(n)+A007800(n+1)%A078042(n)`
-/

namespace A121986.P3809511672666922235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081172 n + Int.tmod (A007800 (n + 1)) (A078042 n)

end

end A121986.P3809511672666922235

namespace A121986

/-- `A081172(n)+A007800(n+1)%A078042(n)` -/
def P3809511672666922235.Spec : Prop :=
  ∀ n, P3809511672666922235.a n = A121986 (n + 1)

end A121986

/-! ## A121986.P544762760695231229

`floor((A280308(n)-n)/2)`
-/

namespace A121986.P544762760695231229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A280308 n - (n : ℤ) : ℚ) / 2⌋

end

end A121986.P544762760695231229

namespace A121986

/-- `floor((A280308(n)-n)/2)` -/
def P544762760695231229.Spec : Prop :=
  ∀ n, P544762760695231229.a n = A121986 (n + 1)

end A121986

/-! ## A121986.P5004928812746479095

`ceil(A280308(n)/2-A008619(n))`
-/

namespace A121986.P5004928812746479095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A280308 n : ℚ) / 2 - (A008619 n : ℚ)⌉

end

end A121986.P5004928812746479095

namespace A121986

/-- `ceil(A280308(n)/2-A008619(n))` -/
def P5004928812746479095.Spec : Prop :=
  ∀ n, P5004928812746479095.a n = A121986 (n + 1)

end A121986

/-!
# A121987: a(n + 4) = (n + 2)*(a(n + 3) - a(n) + 1) for n > 3, a(0) = a(1) = a(2) = a(3) = 1.

The programs for A121987, there is no canonical definition to state claims against.
-/

/-! ## A121987.P9979239511904205428

`A117922(A056864(n)!)`
-/

namespace A121987.P9979239511904205428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117922 (Nat.factorial (A056864 n).toNat)

end

end A121987.P9979239511904205428

/-! ## A121987.P8766897387660502242

`A266193(A297204(n)+A053252(n))`
-/

namespace A121987.P8766897387660502242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266193 (A297204 n + A053252 n).toNat

end

end A121987.P8766897387660502242

/-! ## A121987.P12994170797782987561

`A051661(C(n, 4))`
-/

namespace A121987.P12994170797782987561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051661 (Nat.choose n 4)

end

end A121987.P12994170797782987561

/-! ## A121987.P2547799916575967884

`A110475(n!)!`
-/

namespace A121987.P2547799916575967884
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A110475 (Nat.factorial n)).toNat

end

end A121987.P2547799916575967884

/-!
# A121988: Number of vertices of the n-th multiplihedron.

The programs for A121988, there is no canonical definition to state claims against.
-/

/-! ## A121988.P5892720915076940710

`A127631(1+∑[n])`
-/

namespace A121988.P5892720915076940710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127631 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A121988.P5892720915076940710

/-! ## A121988.P15412231279139455669

`record[A127631(1+n)]`
-/

namespace A121988.P15412231279139455669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127631 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121988.P15412231279139455669

/-! ## A121988.P15764319595688108201

`record[A127631(n)-C(2, n²)]`
-/

namespace A121988.P15764319595688108201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127631 n - (Nat.choose 2 (n ^ 2) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121988.P15764319595688108201

/-! ## A121988.P17381574643139474656

`record[A127631(n)-A000007(n)]`
-/

namespace A121988.P17381574643139474656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127631 n - A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121988.P17381574643139474656

/-! ## A121988.P4611464748303445629

`record[A127631(n)-A079978(n)]`
-/

namespace A121988.P4611464748303445629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127631 n - A079978 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121988.P4611464748303445629

/-!
# A121989: a(n) = (n - 1)*(a(n - 2) - a(n - 3) + 1), a(0) = a(1) = a(2) = 1.

The programs for A121989, the canonical program `A121989.P11373955910142847503` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121989 has offset 0).

The definition of A121989 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n-1)*(a(n-2)-a(n-3)+1)` (program `A121989.P11373955910142847503`, by `A121989.P11373955910142847503.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121989.P11373955910142847503

`(n-1)*(a(n-2)-a(n-3)+1)` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121989

/-- `(n-1)*(a(n-2)-a(n-3)+1)` -/
def P11373955910142847503.Spec : Prop :=
  ∀ n, P11373955910142847503.a n = A121989 n

theorem P11373955910142847503.correct : P11373955910142847503.Spec := by
  intro n
  simp only [A121989]

end A121989

/-! ## A121989.P11359803198444648737

`(1-(a(n-3)-a(n-2)))*A023443(n)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2`
-/

namespace A121989.P11359803198444648737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2] fun n a =>
  (1 - (a (n - 3) - a (n - 2))) * A023443 n

end

end A121989.P11359803198444648737

namespace A121989

/-- `(1-(a(n-3)-a(n-2)))*A023443(n)` -/
def P11359803198444648737.Spec : Prop :=
  ∀ n, P11359803198444648737.a n = A121989 n

end A121989

/-!
# A121990: Expansion of g.f. x*(1+9*x+2*x^2)/((1-x)*(1-3*x+x^2)).

The programs for A121990, the canonical program `A121990.P15410883855078638926` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121990 has offset 1).

The definition of A121990 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+9x+2x^2)/(1-4x+4x^2-x^3))` (program `A121990.P15410883855078638926`, by `A121990.P15410883855078638926.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121990.P15410883855078638926

`ogf((1+9x+2x^2)/(1-4x+4x^2-x^3))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121990

/-- `ogf((1+9x+2x^2)/(1-4x+4x^2-x^3))` -/
def P15410883855078638926.Spec : Prop :=
  ∀ n, P15410883855078638926.a n = A121990 (n + 1)

theorem P15410883855078638926.correct : P15410883855078638926.Spec := by
  intro n
  simp only [A121990, Nat.add_sub_cancel]

end A121990

/-! ## A121990.P16624221705181389385

`3*a(n-1)-a(n-2)+12` with `a(0)=1, a(1)=13`
-/

namespace A121990.P16624221705181389385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13] fun n a =>
  3 * a (n - 1) - a (n - 2) + 12

end

end A121990.P16624221705181389385

namespace A121990

/-- `3*a(n-1)-a(n-2)+12` -/
def P16624221705181389385.Spec : Prop :=
  ∀ n, P16624221705181389385.a n = A121990 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16624221705181389385.correct : P16624221705181389385.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121990, Nat.add_sub_cancel, A121990.P16624221705181389385.a, A121990.P15410883855078638926.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A121990

/-! ## A121990.P6433577989448603230

`∑[ogf((1+9x+2x^2)/(1-3x+x^2))]`
-/

namespace A121990.P6433577989448603230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 9, 2] [1, -3, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121990.P6433577989448603230

namespace A121990

/-- `∑[ogf((1+9x+2x^2)/(1-3x+x^2))]` -/
def P6433577989448603230.Spec : Prop :=
  ∀ n, P6433577989448603230.a n = A121990 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P6433577989448603230.correct : P6433577989448603230.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121990, Nat.add_sub_cancel, A121990.P6433577989448603230.f1, A121990.P6433577989448603230.a, A121990.P15410883855078638926.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 9, 2] [1, -4, 4, -1] [1] [1, -4, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 9, 2] [1, -3, 1] [1] [1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A121990

/-! ## A121990.P9961070622612348037

`A001519(n)+12*A027941(n)`
-/

namespace A121990.P9961070622612348037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 n + 12 * A027941 n

end

end A121990.P9961070622612348037

namespace A121990

/-- `A001519(n)+12*A027941(n)` -/
def P9961070622612348037.Spec : Prop :=
  ∀ n, P9961070622612348037.a n = A121990 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9961070622612348037.correct : P9961070622612348037.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121990] [A121990.P9961070622612348037.a, A121990.P15410883855078638926.a] [A001519, A001519.P3024448327137573148.a, A027941, A027941.P8226647174057246379.a, A000045, A000045.P11838749114346432762.a]

end A121990

/-! ## A121990.P7088946775261111864

`A001519(n)+∑[A022346(2*n)]`
-/

namespace A121990.P7088946775261111864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121990.P7088946775261111864

namespace A121990

/-- `A001519(n)+∑[A022346(2*n)]` -/
def P7088946775261111864.Spec : Prop :=
  ∀ n, P7088946775261111864.a n = A121990 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7088946775261111864.correct : P7088946775261111864.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121990] [A121990.P7088946775261111864.f1, A121990.P7088946775261111864.a, A121990.P15410883855078638926.a] [A001519, A001519.P3024448327137573148.a, A022346, A022346.P3506680417996539901.a, A000045, A000045.P11838749114346432762.a]

end A121990

/-! ## A121990.P8023071150846590284

`A212804(2*n)+∑[A022346(2*n)]`
-/

namespace A121990.P8023071150846590284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (2 * n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121990.P8023071150846590284

namespace A121990

/-- `A212804(2*n)+∑[A022346(2*n)]` -/
def P8023071150846590284.Spec : Prop :=
  ∀ n, P8023071150846590284.a n = A121990 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P8023071150846590284.correct : P8023071150846590284.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A121990] [A121990.P8023071150846590284.f1, A121990.P8023071150846590284.a, A121990.P15410883855078638926.a] [A022346, A022346.P3506680417996539901.a, A212804, A212804.P11720252403142705008.a, A000045, A000045.P11838749114346432762.a]

end A121990

/-! ## A121990.P1243184185101790420

`A001519(n)+12*A000071(2*n+1)`
-/

namespace A121990.P1243184185101790420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 n + 12 * A000071 (2 * n + 1)

end

end A121990.P1243184185101790420

namespace A121990

/-- `A001519(n)+12*A000071(2*n+1)` -/
def P1243184185101790420.Spec : Prop :=
  ∀ n, P1243184185101790420.a n = A121990 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1243184185101790420.correct : P1243184185101790420.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121990] [A121990.P1243184185101790420.a, A121990.P15410883855078638926.a] [A000071, A000071.P17543778731970887199.a, A001519, A001519.P3024448327137573148.a, A000045, A000045.P11838749114346432762.a]

end A121990

/-! ## A121990.P11009979812879110449

`A001360(n)+A001360(n)-A001906(n+1)`
-/

namespace A121990.P11009979812879110449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001360 n + (A001360 n - A001906 (n + 1))

end

end A121990.P11009979812879110449

namespace A121990

/-- `A001360(n)+A001360(n)-A001906(n+1)` -/
def P11009979812879110449.Spec : Prop :=
  ∀ n, P11009979812879110449.a n = A121990 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P11009979812879110449.correct : P11009979812879110449.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121990, Nat.add_sub_cancel, A121990.P11009979812879110449.a, A121990.P15410883855078638926.a, A001360, A001360.P6996103815826809280.a, A001906, A001906.P15149022156944616941.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 9, 2] [1, -4, 4, -1] [1] [1, -4, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A121990

/-! ## A121990.P5386363694515665780

`A122678(n+1)+A232584(n+1)-A122367(n+1)`
-/

namespace A121990.P5386363694515665780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122678 (n + 1) + (A232584 (n + 1) - A122367 (n + 1))

end

end A121990.P5386363694515665780

namespace A121990

/-- `A122678(n+1)+A232584(n+1)-A122367(n+1)` -/
def P5386363694515665780.Spec : Prop :=
  ∀ n, P5386363694515665780.a n = A121990 (n + 1)

end A121990

/-!
# A121991: a(n) = 3*a(n-1) - a(n-2) - a(n-3) + 12.

The programs for A121991, the canonical program `A121991.P535128383186515267` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121991 has offset 0).

The definition of A121991 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)-a(n-2)-a(n-3)+12` (program `A121991.P535128383186515267`, by `A121991.P535128383186515267.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121991.P15882486087379967399

`ogf((x+9x^2+2x^3)/(1-4x+4x^2-x^4))`
-/

namespace A121991.P15882486087379967399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 9, 2] [1, -4, 4, 0, -1] n

end

end A121991.P15882486087379967399

namespace A121991

/-- `ogf((x+9x^2+2x^3)/(1-4x+4x^2-x^4))` -/
def P15882486087379967399.Spec : Prop :=
  ∀ n, P15882486087379967399.a n = A121991 n

/-- Found by the tactic `generating_function`. -/
theorem P15882486087379967399.correct : P15882486087379967399.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121991, Nat.add_sub_cancel, A121991.P15882486087379967399.a, A121991.P535128383186515267.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A121991

/-! ## A121991.P535128383186515267

`3*a(n-1)-a(n-2)-a(n-3)+12` with `a(0)=0, a(1)=1, a(2)=13`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121991

/-- `3*a(n-1)-a(n-2)-a(n-3)+12` -/
def P535128383186515267.Spec : Prop :=
  ∀ n, P535128383186515267.a n = A121991 n

theorem P535128383186515267.correct : P535128383186515267.Spec := by
  intro n
  simp only [A121991]

end A121991

/-! ## A121991.P12654466853967717787

`∑[A086377(a(n-1)+4)]` with `a(0)=0, a(1)=1, a(2)=12`
-/

namespace A121991.P12654466853967717787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 12] fun n f1 =>
  A086377 (f1 (n - 1) + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121991.P12654466853967717787

namespace A121991

/-- `∑[A086377(a(n-1)+4)]` -/
def P12654466853967717787.Spec : Prop :=
  ∀ n, P12654466853967717787.a n = A121991 n

end A121991

/-!
# A121993: Numbers k that yield a smaller number a(k) under the "Look and Say" function A045918.

The programs for A121993, there is no canonical definition to state claims against.
-/

/-! ## A121993.P1410110535747242813

`lt[A045918(n), n]`
-/

namespace A121993.P1410110535747242813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045918 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A121993.P1410110535747242813

/-! ## A121993.P13741106455402264183

`A014181(A242474(n+3))`
-/

namespace A121993.P13741106455402264183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014181 (A242474 (n + 3)).toNat

end

end A121993.P13741106455402264183

/-! ## A121993.P4175229944522235102

`filter[A127957(n+1), A202022(#)]`
-/

namespace A121993.P4175229944522235102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127957 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202022 (f1 j).toNat = 1) n)

end

end A121993.P4175229944522235102

/-! ## A121993.P9951344916815598923

`filter[A114304(n+2), A202022(#)]`
-/

namespace A121993.P9951344916815598923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114304 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202022 (f1 j).toNat = 1) n)

end

end A121993.P9951344916815598923

/-! ## A121993.P12626881617696949743

`filter[A114306(n+2), A202022(#)]`
-/

namespace A121993.P12626881617696949743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114306 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202022 (f1 j).toNat = 1) n)

end

end A121993.P12626881617696949743

/-!
# A121996: Sums of two squares mod 100.

The programs for A121996, there is no canonical definition to state claims against.
-/

/-! ## A121996.P5462116942653733547

`record[A004773(n)%A019320(n+1)]`
-/

namespace A121996.P5462116942653733547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004773 n) (A019320 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121996.P5462116942653733547

/-! ## A121996.P16375882334844510258

`lt[A038189(n), A355028(A142150(n))]`
-/

namespace A121996.P16375882334844510258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038189 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355028 (A142150 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A121996.P16375882334844510258

/-! ## A121996.P7725590536377918531

`lt[A262352(A086334(n)), A270825(n)]`
-/

namespace A121996.P7725590536377918531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262352 (A086334 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270825 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A121996.P7725590536377918531

/-! ## A121996.P3821927608287787167

`lt[A055747(A029579(n)), A287716(n+1)]`
-/

namespace A121996.P3821927608287787167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055747 (A029579 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287716 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A121996.P3821927608287787167

/-! ## A121996.P14365350490629075759

`lt[A265667(n), A338745(A075884(n+1))]`
-/

namespace A121996.P14365350490629075759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265667 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338745 (A075884 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A121996.P14365350490629075759

/-!
# A121997: Count up to n, n times.

The programs for A121997, the canonical program `A121997.P11622556115852216074` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121997 has offset 1).

The definition of A121997 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A121997.P9203495051702794319

`1+A237451(1+n)`
-/

namespace A121997.P9203495051702794319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A237451 (1 + n)

end

end A121997.P9203495051702794319

namespace A121997

/-- `1+A237451(1+n)` -/
def P9203495051702794319.Spec : Prop :=
  ∀ n, P9203495051702794319.a n = A121997 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9203495051702794319.correct : P9203495051702794319.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121997] [A121997.P9203495051702794319.a, A121997.P11622556115852216074.f1, A121997.P11622556115852216074.f2, A121997.P11622556115852216074.a] [A237451, A237451.P16140604882529204996.a, A271668, A271668.P273675855261280975.a, A049780, A049780.P6572951159774474429.a, A094728, A094728.P15119429803493593113.a]

end A121997

/-! ## A121997.P16413433619076259546

`col(eq[0, A067310(n)])+1`
-/

namespace A121997.P16413433619076259546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067310 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + 1

end

end A121997.P16413433619076259546

namespace A121997

/-- `col(eq[0, A067310(n)])+1` -/
def P16413433619076259546.Spec : Prop :=
  ∀ n, (P16413433619076259546.a n : ℤ) = A121997 (n + 1)

end A121997

/-! ## A121997.P707470894938642377

`col(lt[A047998(n), 1]+1)`
-/

namespace A121997.P707470894938642377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047998 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1)

end

end A121997.P707470894938642377

namespace A121997

/-- `col(lt[A047998(n), 1]+1)` -/
def P707470894938642377.Spec : Prop :=
  ∀ n, (P707470894938642377.a n : ℤ) = A121997 (n + 1)

end A121997

/-! ## A121997.P11622556115852216074

`col(lt[n, A271668(n)])+1`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A121997

/-- `col(lt[n, A271668(n)])+1` -/
def P11622556115852216074.Spec : Prop :=
  ∀ n, (P11622556115852216074.a n : ℤ) = A121997 (n + 1)

theorem P11622556115852216074.correct : P11622556115852216074.Spec := by
  intro n
  simp only [A121997, Nat.add_sub_cancel]

end A121997

/-! ## A121997.P8159689398507167792

`row(A361172(n+1)-1)+1`
-/

namespace A121997.P8159689398507167792
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A361172 (n + 1) - 1).toNat + 1

end

end A121997.P8159689398507167792

namespace A121997

/-- `row(A361172(n+1)-1)+1` -/
def P8159689398507167792.Spec : Prop :=
  ∀ n, (P8159689398507167792.a n : ℤ) = A121997 (n + 1)

end A121997

/-! ## A121997.P17130619527233498932

`A005496(A237451(1+n))`
-/

namespace A121997.P17130619527233498932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005496 (A237451 (1 + n)).toNat

end

end A121997.P17130619527233498932

namespace A121997

/-- `A005496(A237451(1+n))` -/
def P17130619527233498932.Spec : Prop :=
  ∀ n, P17130619527233498932.a n = A121997 (n + 1)

end A121997

/-! ## A121997.P7150129875717853285

`A002024(A361172(1+n))`
-/

namespace A121997.P7150129875717853285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A361172 (1 + n)).toNat

end

end A121997.P7150129875717853285

namespace A121997

/-- `A002024(A361172(1+n))` -/
def P7150129875717853285.Spec : Prop :=
  ∀ n, P7150129875717853285.a n = A121997 (n + 1)

end A121997

/-! ## A121997.P1879285237974209696

`A128227(eq[0, A047998(n)])`
-/

namespace A121997.P1879285237974209696
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128227 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A121997.P1879285237974209696

namespace A121997

/-- `A128227(eq[0, A047998(n)])` -/
def P1879285237974209696.Spec : Prop :=
  ∀ n, P1879285237974209696.a n = A121997 (n + 1)

end A121997

/-! ## A121997.P15379316584800880909

`A141539(eq[0, A047998(n)])`
-/

namespace A121997.P15379316584800880909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141539 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A121997.P15379316584800880909

namespace A121997

/-- `A141539(eq[0, A047998(n)])` -/
def P15379316584800880909.Spec : Prop :=
  ∀ n, P15379316584800880909.a n = A121997 (n + 1)

end A121997

/-! ## A121997.P10842998875867258112

`A193738(eq[0, A047998(n)])`
-/

namespace A121997.P10842998875867258112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193738 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A121997.P10842998875867258112

namespace A121997

/-- `A193738(eq[0, A047998(n)])` -/
def P10842998875867258112.Spec : Prop :=
  ∀ n, P10842998875867258112.a n = A121997 (n + 1)

end A121997

/-! ## A121997.P12655028364291396600

`A292477(eq[0, A047998(n)])`
-/

namespace A121997.P12655028364291396600
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292477 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A121997.P12655028364291396600

namespace A121997

/-- `A292477(eq[0, A047998(n)])` -/
def P12655028364291396600.Spec : Prop :=
  ∀ n, P12655028364291396600.a n = A121997 (n + 1)

end A121997

/-! ## A121997.P16796706077554556268

`A337835(2*A361172(n+1))`
-/

namespace A121997.P16796706077554556268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337835 (2 * A361172 (n + 1)).toNat

end

end A121997.P16796706077554556268

namespace A121997

/-- `A337835(2*A361172(n+1))` -/
def P16796706077554556268.Spec : Prop :=
  ∀ n, P16796706077554556268.a n = A121997 (n + 1)

end A121997

/-! ## A121997.P6129470229883732875

`A002260(eq[0, A047998(n)]+1)`
-/

namespace A121997.P6129470229883732875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A121997.P6129470229883732875

namespace A121997

/-- `A002260(eq[0, A047998(n)]+1)` -/
def P6129470229883732875.Spec : Prop :=
  ∀ n, P6129470229883732875.a n = A121997 (n + 1)

end A121997

/-! ## A121997.P12767718901499130534

`A064866(n+1)-A074279(n+1)*A237452(n+1)`
-/

namespace A121997.P12767718901499130534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064866 (n + 1) - A074279 (n + 1) * A237452 (n + 1)

end

end A121997.P12767718901499130534

namespace A121997

/-- `A064866(n+1)-A074279(n+1)*A237452(n+1)` -/
def P12767718901499130534.Spec : Prop :=
  ∀ n, P12767718901499130534.a n = A121997 (n + 1)

end A121997

/-!
# A121998: Table, n-th row gives numbers between 1 and n that have a common factor with n.

The programs for A121998, the canonical program `A121998.P10241062648816022235` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121998 has offset 2).

The definition of A121998 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3915 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A121998.P18211610034378586232

`col(eq[0, A054521(n+1)])+1`
-/

namespace A121998.P18211610034378586232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054521 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + 1

end

end A121998.P18211610034378586232

namespace A121998

/-- `col(eq[0, A054521(n+1)])+1` -/
def P18211610034378586232.Spec : Prop :=
  ∀ n, (P18211610034378586232.a n : ℤ) = A121998 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18211610034378586232.correct : P18211610034378586232.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121998] [A121998.P18211610034378586232.f1, A121998.P18211610034378586232.f2, A121998.P18211610034378586232.a, A121998.P10241062648816022235.f1, A121998.P10241062648816022235.f2, A121998.P10241062648816022235.a] [A002260, A002260.P9170571874073898642.a, A054521, A054521.P4283920493715643574.a, A050873, A050873.P9265691843747829377.a, A063524, A063524.P5631347671191003537.a, A000007, A000007.P6599383543502402472.a]

end A121998

/-! ## A121998.P3063697242836110754

`col(lt[1, A050873(n+1)])+1`
-/

namespace A121998.P3063697242836110754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050873 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) + 1

end

end A121998.P3063697242836110754

namespace A121998

/-- `col(lt[1, A050873(n+1)])+1` -/
def P3063697242836110754.Spec : Prop :=
  ∀ n, (P3063697242836110754.a n : ℤ) = A121998 (n + 2)

end A121998

/-! ## A121998.P6855758719706491825

`col(lt[A054531(n+1)², n+1])+1`
-/

namespace A121998.P6855758719706491825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054531 (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n) + 1

end

end A121998.P6855758719706491825

namespace A121998

/-- `col(lt[A054531(n+1)², n+1])+1` -/
def P6855758719706491825.Spec : Prop :=
  ∀ n, (P6855758719706491825.a n : ℤ) = A121998 (n + 2)

end A121998

/-! ## A121998.P10241062648816022235

`A002260(eq[0, A054521(n+1)]+1)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A121998

/-- `A002260(eq[0, A054521(n+1)]+1)` -/
def P10241062648816022235.Spec : Prop :=
  ∀ n, P10241062648816022235.a n = A121998 (n + 2)

theorem P10241062648816022235.correct : P10241062648816022235.Spec := by
  intro n
  simp only [A121998, Nat.add_sub_cancel]

end A121998

/-! ## A121998.P14908332732990966104

`A002262(lt[A277227(n+1)², n]-1)+1`
-/

namespace A121998.P14908332732990966104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277227 (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n - 1) + 1

end

end A121998.P14908332732990966104

namespace A121998

/-- `A002262(lt[A277227(n+1)², n]-1)+1` -/
def P14908332732990966104.Spec : Prop :=
  ∀ n, P14908332732990966104.a n = A121998 (n + 2)

end A121998

/-! ## A121998.P5574471669907164186

`A002262(lt[1, A389101(n)])`
-/

namespace A121998.P5574471669907164186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389101 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A121998.P5574471669907164186

namespace A121998

/-- `A002262(lt[1, A389101(n)])` -/
def P5574471669907164186.Spec : Prop :=
  ∀ n, P5574471669907164186.a n = A121998 (n + 2)

end A121998

/-! ## A121998.P10593113359104917652

`A002260(A169582(n+1))`
-/

namespace A121998.P10593113359104917652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A169582 (n + 1)).toNat

end

end A121998.P10593113359104917652

namespace A121998

/-- `A002260(A169582(n+1))` -/
def P10593113359104917652.Spec : Prop :=
  ∀ n, P10593113359104917652.a n = A121998 (n + 2)

end A121998

/-! ## A121998.P5997448316750569586

`A135223(A169582(n+1)%A045765(n+1))`
-/

namespace A121998.P5997448316750569586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135223 (Int.tmod (A169582 (n + 1)) (A045765 (n + 1))).toNat

end

end A121998.P5997448316750569586

namespace A121998

/-- `A135223(A169582(n+1)%A045765(n+1))` -/
def P5997448316750569586.Spec : Prop :=
  ∀ n, P5997448316750569586.a n = A121998 (n + 2)

end A121998

