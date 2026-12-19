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
import Seq.B000.C015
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
import Seq.B000.C033
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C046
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B007.C000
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
# A220101: Number of ordered set partitions of {1,...,n} into n-1 blocks avoiding the pattern 123.

The programs for A220101, the canonical program `A220101.P16898529889765258976` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220101 has offset 1).

The definition of A220101 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051666, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A220101.P16898529889765258976

`A051666(C(2*n+1, 2)+n)/2`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A220101

/-- `A051666(C(2*n+1, 2)+n)/2` -/
def P16898529889765258976.Spec : Prop :=
  ∀ n, P16898529889765258976.a n = (A220101 (n + 1) : ℚ)

end A220101

/-! ## A220101.P15180469816630575503

`n*Δ[∑{#}[n, C(n, #)²]/(n+1)]`
-/

namespace A220101.P15180469816630575503
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f2 n + 1), Nat.choose n k ^ 2 : ℕ) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (f1 (n + 1) - f1 n)

end

end A220101.P15180469816630575503

namespace A220101

/-- `n*Δ[∑{#}[n, C(n, #)²]/(n+1)]` -/
def P15180469816630575503.Spec : Prop :=
  ∀ n, P15180469816630575503.a n = (A220101 (n + 1) : ℚ)

end A220101

/-! ## A220101.P14327554702293611781

`Δ[(4-6/(n+1))*a(n-1)]*n` with `a(0)=1`
-/

namespace A220101.P14327554702293611781
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (4 - 6 / (n + 1 : ℚ)) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (n : ℚ)

end

end A220101.P14327554702293611781

namespace A220101

/-- `Δ[(4-6/(n+1))*a(n-1)]*n` -/
def P14327554702293611781.Spec : Prop :=
  ∀ n, P14327554702293611781.a n = (A220101 (n + 1) : ℚ)

end A220101

/-! ## A220101.P13755942363765172959

`n*A000245(n)`
-/

namespace A220101.P13755942363765172959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000245 n

end

end A220101.P13755942363765172959

namespace A220101

/-- `n*A000245(n)` -/
def P13755942363765172959.Spec : Prop :=
  ∀ n, P13755942363765172959.a n = A220101 (n + 1)

end A220101

/-! ## A220101.P18238226027709574906

`n*A071724(n)`
-/

namespace A220101.P18238226027709574906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A071724 n

end

end A220101.P18238226027709574906

namespace A220101

/-- `n*A071724(n)` -/
def P18238226027709574906.Spec : Prop :=
  ∀ n, P18238226027709574906.a n = A220101 (n + 1)

end A220101

/-! ## A220101.P16098402421186291888

`n*Δ[A000108(n)]`
-/

namespace A220101.P16098402421186291888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n)

end

end A220101.P16098402421186291888

namespace A220101

/-- `n*Δ[A000108(n)]` -/
def P16098402421186291888.Spec : Prop :=
  ∀ n, P16098402421186291888.a n = A220101 (n + 1)

end A220101

/-! ## A220101.P788121883340565261

`n*Δ[A120304(n)]`
-/

namespace A220101.P788121883340565261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120304 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n)

end

end A220101.P788121883340565261

namespace A220101

/-- `n*Δ[A120304(n)]` -/
def P788121883340565261.Spec : Prop :=
  ∀ n, P788121883340565261.a n = A220101 (n + 1)

end A220101

/-! ## A220101.P14573126507263898647

`n*Δ[A141351(n)]`
-/

namespace A220101.P14573126507263898647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n)

end

end A220101.P14573126507263898647

namespace A220101

/-- `n*Δ[A141351(n)]` -/
def P14573126507263898647.Spec : Prop :=
  ∀ n, P14573126507263898647.a n = A220101 (n + 1)

end A220101

/-! ## A220101.P12506541915274678352

`n*Δ[A141364(n)]`
-/

namespace A220101.P12506541915274678352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141364 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n)

end

end A220101.P12506541915274678352

namespace A220101

/-- `n*Δ[A141364(n)]` -/
def P12506541915274678352.Spec : Prop :=
  ∀ n, P12506541915274678352.a n = A220101 (n + 1)

end A220101

/-! ## A220101.P15275229200851250221

`n/2*A071721(n)`
-/

namespace A220101.P15275229200851250221
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A071721 n : ℚ)

end

end A220101.P15275229200851250221

namespace A220101

/-- `n/2*A071721(n)` -/
def P15275229200851250221.Spec : Prop :=
  ∀ n, P15275229200851250221.a n = (A220101 (n + 1) : ℚ)

end A220101

/-! ## A220101.P13213512929140986922

`n*Δ[abs(A168491(n))]`
-/

namespace A220101.P13213512929140986922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A168491 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n)

end

end A220101.P13213512929140986922

namespace A220101

/-- `n*Δ[abs(A168491(n))]` -/
def P13213512929140986922.Spec : Prop :=
  ∀ n, P13213512929140986922.a n = A220101 (n + 1)

end A220101

/-! ## A220101.P12343488193539001361

`n*Δ[Δ[A155587(n)]]`
-/

namespace A220101.P12343488193539001361
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155587 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n)

end

end A220101.P12343488193539001361

namespace A220101

/-- `n*Δ[Δ[A155587(n)]]` -/
def P12343488193539001361.Spec : Prop :=
  ∀ n, P12343488193539001361.a n = A220101 (n + 1)

end A220101

/-! ## A220101.P15700703532989869959

`n*record[Δ[A208355(n)]]`
-/

namespace A220101.P15700703532989869959
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220101.P15700703532989869959

namespace A220101

/-- `n*record[Δ[A208355(n)]]` -/
def P15700703532989869959.Spec : Prop :=
  ∀ n, P15700703532989869959.a n = A220101 (n + 1)

end A220101

/-! ## A220101.P13009933333845919292

`n*Δ[record[A329696(n)]]`
-/

namespace A220101.P13009933333845919292
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329696 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n)

end

end A220101.P13009933333845919292

namespace A220101

/-- `n*Δ[record[A329696(n)]]` -/
def P13009933333845919292.Spec : Prop :=
  ∀ n, P13009933333845919292.a n = A220101 (n + 1)

end A220101

/-! ## A220101.P2972358297631772724

`n²/2*A007054(n)`
-/

namespace A220101.P2972358297631772724
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / 2 * (A007054 n : ℚ)

end

end A220101.P2972358297631772724

namespace A220101

/-- `n²/2*A007054(n)` -/
def P2972358297631772724.Spec : Prop :=
  ∀ n, P2972358297631772724.a n = (A220101 (n + 1) : ℚ)

end A220101

/-! ## A220101.P5623181315663197365

`n*Δ[A120588(n+1)]`
-/

namespace A220101.P5623181315663197365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n)

end

end A220101.P5623181315663197365

namespace A220101

/-- `n*Δ[A120588(n+1)]` -/
def P5623181315663197365.Spec : Prop :=
  ∀ n, P5623181315663197365.a n = A220101 (n + 1)

end A220101

/-! ## A220101.P6455605100339101163

`n*(Δ[A246604(n)]+1)`
-/

namespace A220101.P6455605100339101163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246604 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n + 1)

end

end A220101.P6455605100339101163

namespace A220101

/-- `n*(Δ[A246604(n)]+1)` -/
def P6455605100339101163.Spec : Prop :=
  ∀ n, P6455605100339101163.a n = A220101 (n + 1)

end A220101

/-! ## A220101.P6049983297145315966

`n*Δ[A028303(2*n)]`
-/

namespace A220101.P6049983297145315966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028303 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n)

end

end A220101.P6049983297145315966

namespace A220101

/-- `n*Δ[A028303(2*n)]` -/
def P6049983297145315966.Spec : Prop :=
  ∀ n, P6049983297145315966.a n = A220101 (n + 1)

end A220101

/-! ## A220101.P16190770049006224726

`n*Δ[A028304(2*n)]`
-/

namespace A220101.P16190770049006224726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028304 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n)

end

end A220101.P16190770049006224726

namespace A220101

/-- `n*Δ[A028304(2*n)]` -/
def P16190770049006224726.Spec : Prop :=
  ∀ n, P16190770049006224726.a n = A220101 (n + 1)

end A220101

/-! ## A220101.P11135664792178259

`n*Δ[A057977(2*n)]`
-/

namespace A220101.P11135664792178259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057977 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n)

end

end A220101.P11135664792178259

namespace A220101

/-- `n*Δ[A057977(2*n)]` -/
def P11135664792178259.Spec : Prop :=
  ∀ n, P11135664792178259.a n = A220101 (n + 1)

end A220101

/-!
# A220103: Triangular numbers that are also Jacobsthal numbers (A001045).

The programs for A220103, there is no canonical definition to state claims against.
-/

/-! ## A220103.P7916070301379342556

`C(round(∏[log2(n+2)]), 2)`
-/

namespace A220103.P7916070301379342556
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (n + 2 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway (∏ j ∈ Finset.range (n + 1), f1 j)).toNat 2

end

end A220103.P7916070301379342556

/-!
# A220104: k appears k*(k+1) times.

The programs for A220104, the canonical program `A220104.P13357652405321892040` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220104 has offset 1).

The definition of A220104 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220104.P9991467124786339839

`fp[∑[∑[2*n]]]`
-/

namespace A220104.P9991467124786339839
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A220104.P9991467124786339839

namespace A220104

/-- `fp[∑[∑[2*n]]]` -/
def P9991467124786339839.Spec : Prop :=
  ∀ n, (P9991467124786339839.a n : ℤ) = A220104 (n + 1)

end A220104

/-! ## A220104.P6936724601944895305

`∑[char[2*C(n, 3)]]`
-/

namespace A220104.P6936724601944895305
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose n 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220104.P6936724601944895305

namespace A220104

/-- `∑[char[2*C(n, 3)]]` -/
def P6936724601944895305.Spec : Prop :=
  ∀ n, (P6936724601944895305.a n : ℤ) = A220104 (n + 1)

end A220104

/-! ## A220104.P7962671430191045595

`∑[char[∑[∑[2*n]]]]`
-/

namespace A220104.P7962671430191045595
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220104.P7962671430191045595

namespace A220104

/-- `∑[char[∑[∑[2*n]]]]` -/
def P7962671430191045595.Spec : Prop :=
  ∀ n, (P7962671430191045595.a n : ℤ) = A220104 (n + 1)

end A220104

/-! ## A220104.P11118509766960080092

`fp[2*C(n, 3)]-2`
-/

namespace A220104.P11118509766960080092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose n 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ) - 2

end

end A220104.P11118509766960080092

namespace A220104

/-- `fp[2*C(n, 3)]-2` -/
def P11118509766960080092.Spec : Prop :=
  ∀ n, P11118509766960080092.a n = A220104 (n + 1)

end A220104

/-! ## A220104.P5220955828436914987

`fp[∑[n²-n]]-1`
-/

namespace A220104.P5220955828436914987
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - 1

end

end A220104.P5220955828436914987

namespace A220104

/-- `fp[∑[n²-n]]-1` -/
def P5220955828436914987.Spec : Prop :=
  ∀ n, P5220955828436914987.a n = A220104 (n + 1)

end A220104

/-! ## A220104.P3556174314828897536

`∑[char[∑[n²-n]]]%61`
-/

namespace A220104.P3556174314828897536
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % 61

end

end A220104.P3556174314828897536

namespace A220104

/-- `∑[char[∑[n²-n]]]%61` -/
def P3556174314828897536.Spec : Prop :=
  ∀ n, (P3556174314828897536.a n : ℤ) = A220104 (n + 1)

end A220104

/-! ## A220104.P2037933065218456869

`and(∑[char[∑[n²+n]]], -1)`
-/

namespace A220104.P2037933065218456869
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (-1)

end

end A220104.P2037933065218456869

namespace A220104

/-- `and(∑[char[∑[n²+n]]], -1)` -/
def P2037933065218456869.Spec : Prop :=
  ∀ n, P2037933065218456869.a n = A220104 (n + 1)

end A220104

/-! ## A220104.P791752356899256934

`log2(∏[char[2*C(n, 3)]+1])`
-/

namespace A220104.P791752356899256934
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose n 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)

end

end A220104.P791752356899256934

namespace A220104

/-- `log2(∏[char[2*C(n, 3)]+1])` -/
def P791752356899256934.Spec : Prop :=
  ∀ n, P791752356899256934.a n = (A220104 (n + 1) : ℝ)

end A220104

/-! ## A220104.P16192238033756359098

`∑[char[∑[∑[a(n-1)+2]]]]` with `a(0)=0`
-/

namespace A220104.P16192238033756359098
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f4 =>
  f4 (n - 1) + 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220104.P16192238033756359098

namespace A220104

/-- `∑[char[∑[∑[a(n-1)+2]]]]` -/
def P16192238033756359098.Spec : Prop :=
  ∀ n, (P16192238033756359098.a n : ℤ) = A220104 (n + 1)

end A220104

/-! ## A220104.P7630513918330287345

`comp[∑[lcm(n, n+1)]+n]-n`
-/

namespace A220104.P7630513918330287345
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)

end

end A220104.P7630513918330287345

namespace A220104

/-- `comp[∑[lcm(n, n+1)]+n]-n` -/
def P7630513918330287345.Spec : Prop :=
  ∀ n, P7630513918330287345.a n = A220104 (n + 1)

end A220104

/-! ## A220104.P3733387399941321975

`char[2*C(n, 3)]+a(n-1)` with `a(0)=1`
-/

namespace A220104.P3733387399941321975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose n 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (if ∃ j, f1 j = n then 1 else 0) + a (n - 1)

end

end A220104.P3733387399941321975

namespace A220104

/-- `char[2*C(n, 3)]+a(n-1)` -/
def P3733387399941321975.Spec : Prop :=
  ∀ n, (P3733387399941321975.a n : ℤ) = A220104 (n + 1)

end A220104

/-! ## A220104.P3260758038563204693

`comp[∑[or(1, ∑[2*n])]-1]-n`
-/

namespace A220104.P3260758038563204693
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A220104.P3260758038563204693

namespace A220104

/-- `comp[∑[or(1, ∑[2*n])]-1]-n` -/
def P3260758038563204693.Spec : Prop :=
  ∀ n, P3260758038563204693.a n = A220104 (n + 1)

end A220104

/-! ## A220104.P13584181423559761447

`A360010(∑[char[2*n]])`
-/

namespace A220104.P13584181423559761447
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360010 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220104.P13584181423559761447

namespace A220104

/-- `A360010(∑[char[2*n]])` -/
def P13584181423559761447.Spec : Prop :=
  ∀ n, P13584181423559761447.a n = A220104 (n + 1)

end A220104

/-! ## A220104.P1908153694069073919

`lt[1, A116608(n+1)]-n`
-/

namespace A220104.P1908153694069073919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116608 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - (n : ℤ)

end

end A220104.P1908153694069073919

namespace A220104

/-- `lt[1, A116608(n+1)]-n` -/
def P1908153694069073919.Spec : Prop :=
  ∀ n, P1908153694069073919.a n = A220104 (n + 1)

end A220104

/-! ## A220104.P8549672621360377996

`comp[∑[∑[A004277(n)]]-1]-n`
-/

namespace A220104.P8549672621360377996
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A220104.P8549672621360377996

namespace A220104

/-- `comp[∑[∑[A004277(n)]]-1]-n` -/
def P8549672621360377996.Spec : Prop :=
  ∀ n, P8549672621360377996.a n = A220104 (n + 1)

end A220104

/-! ## A220104.P362429638652659551

`∑[char[∑[A005563(n)+2+n]]]+1`
-/

namespace A220104.P362429638652659551
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n + 2 + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A220104.P362429638652659551

namespace A220104

/-- `∑[char[∑[A005563(n)+2+n]]]+1` -/
def P362429638652659551.Spec : Prop :=
  ∀ n, (P362429638652659551.a n : ℤ) = A220104 (n + 1)

end A220104

/-! ## A220104.P8104010488539455401

`∑[char[∑[A000027((n+1)²+1+n)]]]+1`
-/

namespace A220104.P8104010488539455401
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 ((n + 1) ^ 2 + 1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A220104.P8104010488539455401

namespace A220104

/-- `∑[char[∑[A000027((n+1)²+1+n)]]]+1` -/
def P8104010488539455401.Spec : Prop :=
  ∀ n, (P8104010488539455401.a n : ℤ) = A220104 (n + 1)

end A220104

/-! ## A220104.P13357652405321892040

`A056556(A004526(n))+1`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A220104

/-- `A056556(A004526(n))+1` -/
def P13357652405321892040.Spec : Prop :=
  ∀ n, P13357652405321892040.a n = A220104 (n + 1)

theorem P13357652405321892040.correct : P13357652405321892040.Spec := by
  intro n
  simp only [A220104, Nat.add_sub_cancel]

end A220104

/-! ## A220104.P5122034677155723896

`A123578(A123579(A004526(n)+1))`
-/

namespace A220104.P5122034677155723896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123578 (A123579 (A004526 n + 1).toNat).toNat

end

end A220104.P5122034677155723896

namespace A220104

/-- `A123578(A123579(A004526(n)+1))` -/
def P5122034677155723896.Spec : Prop :=
  ∀ n, P5122034677155723896.a n = A220104 (n + 1)

end A220104

/-! ## A220104.P18199220074038865018

`A003056(A255767(n+1)/A116608(n+1))`
-/

namespace A220104.P18199220074038865018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (SequenceMachineLib.roundAway ((A255767 (n + 1) : ℚ) / (A116608 (n + 1) : ℚ))).toNat

end

end A220104.P18199220074038865018

namespace A220104

/-- `A003056(A255767(n+1)/A116608(n+1))` -/
def P18199220074038865018.Spec : Prop :=
  ∀ n, P18199220074038865018.a n = A220104 (n + 1)

end A220104

/-!
# A220105: 2^(n-1) mod n^2.

The programs for A220105, the canonical program `A220105.P855441196975184170` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220105 has offset 1).

The definition of A220105 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2^n)%(n+1)²` (program `A220105.P855441196975184170`, by `A220105.P855441196975184170.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A220105.P855441196975184170

`(2^n)%(n+1)²`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220105

/-- `(2^n)%(n+1)²` -/
def P855441196975184170.Spec : Prop :=
  ∀ n, (P855441196975184170.a n : ℤ) = A220105 (n + 1)

theorem P855441196975184170.correct : P855441196975184170.Spec := by
  intro n
  simp only [A220105, Nat.add_sub_cancel]

end A220105

/-! ## A220105.P14853022759119597165

`abs((1-A000051(n))%(n+1)²)`
-/

namespace A220105.P14853022759119597165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (1 - A000051 n) ((n + 1) ^ 2 : ℤ)|

end

end A220105.P14853022759119597165

namespace A220105

/-- `abs((1-A000051(n))%(n+1)²)` -/
def P14853022759119597165.Spec : Prop :=
  ∀ n, P14853022759119597165.a n = A220105 (n + 1)

end A220105

/-! ## A220105.P10608135313239321789

`abs(Δ[2*a(n-1)]%(n+1)²)` with `a(0)=2, a(1)=2, a(2)=-4`
-/

namespace A220105.P10608135313239321789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2, -4] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (f1 (n + 1) - f1 n) ((n + 1) ^ 2 : ℤ)|

end

end A220105.P10608135313239321789

namespace A220105

/-- `abs(Δ[2*a(n-1)]%(n+1)²)` -/
def P10608135313239321789.Spec : Prop :=
  ∀ n, P10608135313239321789.a n = A220105 (n + 1)

end A220105

/-!
# A220106: Number of nX1 arrays of the minimum or maximum value of corresponding elements and their horizontal and vertical neighbors in a random 0..3 nX1 array.

The programs for A220106, there is no canonical definition to state claims against.
-/

/-! ## A220106.P10483752928751706390

`A220109(∑[n]+1)`
-/

namespace A220106.P10483752928751706390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220109 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220106.P10483752928751706390

/-! ## A220106.P9365991278268971066

`record[A010054(n)*A220109(n+1)]`
-/

namespace A220106.P9365991278268971066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A220109 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220106.P9365991278268971066

/-! ## A220106.P1941750885501192814

`record[A176263(n)*A220109(n+1)]`
-/

namespace A220106.P1941750885501192814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176263 n * A220109 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220106.P1941750885501192814

/-!
# A220107: Number of nX2 arrays of the minimum or maximum value of corresponding elements and their horizontal and vertical neighbors in a random 0..3 nX2 array.

The programs for A220107, there is no canonical definition to state claims against.
-/

/-! ## A220107.P6740920066492710368

`A220109(∑[n+1]+2)`
-/

namespace A220107.P6740920066492710368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220109 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A220107.P6740920066492710368

/-! ## A220107.P8142355993561414786

`record[A010054(n)*A220109(n+2)]`
-/

namespace A220107.P8142355993561414786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A220109 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220107.P8142355993561414786

/-! ## A220107.P3224721914257199827

`record[gcd(A220109(n+3), A262795(n+1))]`
-/

namespace A220107.P3224721914257199827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A220109 (n + 3)) (A262795 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220107.P3224721914257199827

/-!
# A220108: Number of nX3 arrays of the minimum or maximum value of corresponding elements and their horizontal and vertical neighbors in a random 0..3 nX3 array.

The programs for A220108, there is no canonical definition to state claims against.
-/

/-! ## A220108.P2172365832187313473

`A220109(∑[n+2]+4)`
-/

namespace A220108.P2172365832187313473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220109 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220108.P2172365832187313473

/-!
# A220109: T(n,k)=Number of nXk arrays of the minimum or maximum value of corresponding elements and their horizontal and vertical neighbors in a random 0..3 nXk array.

The programs for A220109, there is no canonical definition to state claims against.
-/

/-! ## A220109.P12637413024179926501

`A347186(C(ceil(3*n/2), n)+val(n+1, 2)+1)`
-/

namespace A220109.P12637413024179926501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347186 (Nat.choose ⌈3 * ((n : ℚ) / 2)⌉.toNat n + (SequenceMachineLib.valuation (n + 1) 2 + 1))

end

end A220109.P12637413024179926501

/-!
# A220111: Main diagonal of array T(k,n) = n-th number in which the number of distinct base 10 digits is k.

The programs for A220111, there is no canonical definition to state claims against.
-/

/-! ## A220111.P10375783750556002001

`A245092(A038378(n+1)+n)`
-/

namespace A220111.P10375783750556002001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (A038378 (n + 1) + (n : ℤ)).toNat

end

end A220111.P10375783750556002001

/-!
# A220112: E.g.f. A(x) satisfies A(A(x)) = (1/4)*log(1/(1-4*x)).

The programs for A220112, there is no canonical definition to state claims against.
-/

/-! ## A220112.P15383679732439701402

`A069611(a(n-1))+3` with `a(0)=1, a(1)=2`
-/

namespace A220112.P15383679732439701402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A069611 (a (n - 1)).toNat + 3

end

end A220112.P15383679732439701402

/-!
# A220113: E.g.f. A(x)=sum{n>0, a(n)x^(2*n-1)/(2*n-1)!} satisfies A(A(x))=sin(2*x)/2.

The programs for A220113, there is no canonical definition to state claims against.
-/

/-! ## A220113.P7682353447264126369

`2^n*A098932(n+1)`
-/

namespace A220113.P7682353447264126369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A098932 (n + 1)

end

end A220113.P7682353447264126369

/-! ## A220113.P7258684548859119892

`A098932(n+1)*A000079(n)`
-/

namespace A220113.P7258684548859119892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098932 (n + 1) * A000079 n

end

end A220113.P7258684548859119892

/-! ## A220113.P17647062483014023047

`A098932(n+1)*A130321(A000217(n))`
-/

namespace A220113.P17647062483014023047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098932 (n + 1) * A130321 (A000217 n).toNat

end

end A220113.P17647062483014023047

/-! ## A220113.P3822181292944857554

`A098932(n+1)*A199335(A000096(n))`
-/

namespace A220113.P3822181292944857554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098932 (n + 1) * A199335 (A000096 n).toNat

end

end A220113.P3822181292944857554

/-! ## A220113.P209793058688966397

`A098932(n+1)*A317004(A000124(n))`
-/

namespace A220113.P209793058688966397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098932 (n + 1) * A317004 (A000124 n).toNat

end

end A220113.P209793058688966397

/-!
# A220114: Largest k >= 0 such that k = n - x - y where n = x*y, x > 0, y > 0, or -1 if no such k exists.

The programs for A220114, there is no canonical definition to state claims against.
-/

/-! ## A220114.P9957428551320485147

`n+1-A063655(n+1)`
-/

namespace A220114.P9957428551320485147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A063655 (n + 1)

end

end A220114.P9957428551320485147

/-! ## A220114.P10974153335715927229

`A385454(1+n)-1`
-/

namespace A220114.P10974153335715927229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385454 (1 + n) - 1

end

end A220114.P10974153335715927229

/-! ## A220114.P15487715578959372865

`1-A063655(1+n)+n`
-/

namespace A220114.P15487715578959372865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A063655 (1 + n) + (n : ℤ)

end

end A220114.P15487715578959372865

/-! ## A220114.P763959011912385907

`n-(A387830(n+1)+1)`
-/

namespace A220114.P763959011912385907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A387830 (n + 1) + 1)

end

end A220114.P763959011912385907

/-! ## A220114.P16594999944214068559

`1-A262767(n+1)/2+n`
-/

namespace A220114.P16594999944214068559
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - (A262767 (n + 1) : ℚ) / 2 + (n : ℚ)

end

end A220114.P16594999944214068559

/-! ## A220114.P7379481661375235521

`2*n+3-A163520(n+1)`
-/

namespace A220114.P7379481661375235521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 3 : ℤ) - A163520 (n + 1)

end

end A220114.P7379481661375235521

/-! ## A220114.P11111765157841725045

`1-(A063655(Δ[n²]-n)-n)`
-/

namespace A220114.P11111765157841725045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A063655 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat - (n : ℤ))

end

end A220114.P11111765157841725045

/-! ## A220114.P16385744728348710913

`A023443(A385454(n+1))`
-/

namespace A220114.P16385744728348710913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A385454 (n + 1)).toNat

end

end A220114.P16385744728348710913

/-! ## A220114.P10377386975655040286

`A024000(A063655(n+1))+n`
-/

namespace A220114.P10377386975655040286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (A063655 (n + 1)).toNat + (n : ℤ)

end

end A220114.P10377386975655040286

/-! ## A220114.P4298981561753221658

`A023443(n)-A387830(n+1)`
-/

namespace A220114.P4298981561753221658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 n - A387830 (n + 1)

end

end A220114.P4298981561753221658

/-! ## A220114.P1132681516719243498

`A075255(n+1)-A092510(n+1)`
-/

namespace A220114.P1132681516719243498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075255 (n + 1) - A092510 (n + 1)

end

end A220114.P1132681516719243498

/-! ## A220114.P17652995184550814580

`-(A063655(n+1)+A001478(n+1))`
-/

namespace A220114.P17652995184550814580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A063655 (n + 1) + A001478 (n + 1))

end

end A220114.P17652995184550814580

/-! ## A220114.P7048337937359754600

`A101322(n+1)-2*A033676(n+1)`
-/

namespace A220114.P7048337937359754600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101322 (n + 1) - 2 * A033676 (n + 1)

end

end A220114.P7048337937359754600

/-! ## A220114.P8275810243603584450

`A001489(A063655(n+1))+A000027(n+1)`
-/

namespace A220114.P8275810243603584450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (A063655 (n + 1)).toNat + A000027 (n + 1)

end

end A220114.P8275810243603584450

/-! ## A220114.P7081669083785787812

`n-A078898(A262767(n+1)-2)`
-/

namespace A220114.P7081669083785787812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A078898 (A262767 (n + 1) - 2).toNat

end

end A220114.P7081669083785787812

/-! ## A220114.P3963796686349608827

`n+1-A004526(A262767(n+1))`
-/

namespace A220114.P3963796686349608827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A004526 (A262767 (n + 1)).toNat

end

end A220114.P3963796686349608827

/-! ## A220114.P10816799978634505226

`A092510(A053024(n+1))-A092510(n+1)`
-/

namespace A220114.P10816799978634505226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092510 (A053024 (n + 1)).toNat - A092510 (n + 1)

end

end A220114.P10816799978634505226

/-!
# A220115: a(n) = A000120(n) - A007895(n), the number of 1's in binary expansion of n minus the number of terms in Zeckendorf representation of n.

The programs for A220115, the canonical program `A220115.P11390568708152913507` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220115 has offset 0).

The definition of A220115 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007895, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A220115.P11390568708152913507

`A000120(n)-A007895(n)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A220115

/-- `A000120(n)-A007895(n)` -/
def P11390568708152913507.Spec : Prop :=
  ∀ n, P11390568708152913507.a n = A220115 n

theorem P11390568708152913507.correct : P11390568708152913507.Spec := by
  intro n
  simp only [A220115]

end A220115

/-! ## A220115.P15228898528176596351

`A219641(n)-A011371(n)`
-/

namespace A220115.P15228898528176596351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219641 n - A011371 n

end

end A220115.P15228898528176596351

namespace A220115

/-- `A219641(n)-A011371(n)` -/
def P15228898528176596351.Spec : Prop :=
  ∀ n, P15228898528176596351.a n = A220115 n

/-- Found by the tactic `unfold_references`. -/
theorem P15228898528176596351.correct : P15228898528176596351.Spec := by
  intro n
  simp only [A220115, Nat.add_sub_cancel, A220115.P15228898528176596351.a, A220115.P11390568708152913507.a, A000120, A000120.P2816527436160941581.a, A007895, A007895.P12215982180762358004.a, A011371, A011371.P12398255777927387864.a, A219641, A219641.P1602393212941527080.a, A003714, A003714.P565032106299634425.a, A005187, A005187.P3874015513960485494.a, A003849, A003849.P15070805603138295355.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A220115

/-! ## A220115.P18118761453140524585

`A000120(n)-dr(A014417(n))`
-/

namespace A220115.P18118761453140524585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - (SequenceMachineLib.digitalRoot (A014417 n) : ℤ)

end

end A220115.P18118761453140524585

namespace A220115

/-- `A000120(n)-dr(A014417(n))` -/
def P18118761453140524585.Spec : Prop :=
  ∀ n, P18118761453140524585.a n = A220115 n

end A220115

/-! ## A220115.P15780301606965498803

`∑[A088705(n)]-A007895(n)`
-/

namespace A220115.P15780301606965498803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088705 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A007895 n

end

end A220115.P15780301606965498803

namespace A220115

/-- `∑[A088705(n)]-A007895(n)` -/
def P15780301606965498803.Spec : Prop :=
  ∀ n, P15780301606965498803.a n = A220115 n

end A220115

/-! ## A220115.P17998449219201172944

`A000120(n)+A219641(n)-n`
-/

namespace A220115.P17998449219201172944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n + (A219641 n - (n : ℤ))

end

end A220115.P17998449219201172944

namespace A220115

/-- `A000120(n)+A219641(n)-n` -/
def P17998449219201172944.Spec : Prop :=
  ∀ n, P17998449219201172944.a n = A220115 n

/-- Found by the tactic `unfold_references`. -/
theorem P17998449219201172944.correct : P17998449219201172944.Spec := by
  intro n
  simp only [A220115, Nat.add_sub_cancel, A220115.P17998449219201172944.a, A220115.P11390568708152913507.a, A000120, A000120.P2816527436160941581.a, A007895, A007895.P12215982180762358004.a, A219641, A219641.P1602393212941527080.a, A003714, A003714.P565032106299634425.a, A005187, A005187.P3874015513960485494.a, A003849, A003849.P15070805603138295355.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A220115

/-! ## A220115.P11407765475403637420

`A219641(n)+n-A005187(n)`
-/

namespace A220115.P11407765475403637420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219641 n + ((n : ℤ) - A005187 n)

end

end A220115.P11407765475403637420

namespace A220115

/-- `A219641(n)+n-A005187(n)` -/
def P11407765475403637420.Spec : Prop :=
  ∀ n, P11407765475403637420.a n = A220115 n

/-- Found by the tactic `unfold_references`. -/
theorem P11407765475403637420.correct : P11407765475403637420.Spec := by
  intro n
  simp only [A220115, Nat.add_sub_cancel, A220115.P11407765475403637420.a, A220115.P11390568708152913507.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, A007895, A007895.P12215982180762358004.a, A219641, A219641.P1602393212941527080.a, A003714, A003714.P565032106299634425.a, A003849, A003849.P15070805603138295355.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A220115

/-! ## A220115.P10193879352909370405

`A063787(n+1)-A143299(n+1)`
-/

namespace A220115.P10193879352909370405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063787 (n + 1) - A143299 (n + 1)

end

end A220115.P10193879352909370405

namespace A220115

/-- `A063787(n+1)-A143299(n+1)` -/
def P10193879352909370405.Spec : Prop :=
  ∀ n, P10193879352909370405.a n = A220115 n

/-- Found by the tactic `unfold_references`. -/
theorem P10193879352909370405.correct : P10193879352909370405.Spec := by
  intro n
  simp only [A220115, Nat.add_sub_cancel, A220115.P10193879352909370405.a, A220115.P11390568708152913507.a, A000120, A000120.P2816527436160941581.a, A007895, A007895.P12215982180762358004.a, A063787, A063787.P13236937262237871159.a, A143299, A143299.P12178535065792994724.a, A003714, A003714.P565032106299634425.a, A005187, A005187.P3874015513960485494.a, A003849, A003849.P15070805603138295355.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A220115

/-! ## A220115.P3461089399459649908

`A288625(n+1)-(A005187(n)+2)`
-/

namespace A220115.P3461089399459649908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288625 (n + 1) - (A005187 n + 2)

end

end A220115.P3461089399459649908

namespace A220115

/-- `A288625(n+1)-(A005187(n)+2)` -/
def P3461089399459649908.Spec : Prop :=
  ∀ n, P3461089399459649908.a n = A220115 n

/-- Found by the tactic `unfold_references`. -/
theorem P3461089399459649908.correct : P3461089399459649908.Spec := by
  intro n
  simp only [A220115, Nat.add_sub_cancel, A220115.P3461089399459649908.a, A220115.P11390568708152913507.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, A007895, A007895.P12215982180762358004.a, A288625, A288625.P5745602300368746224.a, A003714, A003714.P565032106299634425.a, A143299, A143299.P12178535065792994724.a, A003849, A003849.P15070805603138295355.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A220115

/-! ## A220115.P3092527846277743225

`A000005(A001316(n))-(A007895(n)+1)`
-/

namespace A220115.P3092527846277743225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A001316 n).toNat - (A007895 n + 1)

end

end A220115.P3092527846277743225

namespace A220115

/-- `A000005(A001316(n))-(A007895(n)+1)` -/
def P3092527846277743225.Spec : Prop :=
  ∀ n, P3092527846277743225.a n = A220115 n

end A220115

/-! ## A220115.P12638629079614700993

`A000120(n)-(A213911(n)+A003849(n))`
-/

namespace A220115.P12638629079614700993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - (A213911 n + A003849 n)

end

end A220115.P12638629079614700993

namespace A220115

/-- `A000120(n)-(A213911(n)+A003849(n))` -/
def P12638629079614700993.Spec : Prop :=
  ∀ n, P12638629079614700993.a n = A220115 n

/-- Found by the tactic `unfold_references`. -/
theorem P12638629079614700993.correct : P12638629079614700993.Spec := by
  intro n
  simp only [A220115, Nat.add_sub_cancel, A220115.P12638629079614700993.a, A220115.P11390568708152913507.a, A000120, A000120.P2816527436160941581.a, A003849, A003849.P15070805603138295355.a, A007895, A007895.P12215982180762358004.a, A213911, A213911.P10704289243874186372.a, A003714, A003714.P565032106299634425.a, A005187, A005187.P3874015513960485494.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A220115

/-! ## A220115.P1258959781526589906

`A000120(n)+A213911(n)-A104324(n)`
-/

namespace A220115.P1258959781526589906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n + (A213911 n - A104324 n)

end

end A220115.P1258959781526589906

namespace A220115

/-- `A000120(n)+A213911(n)-A104324(n)` -/
def P1258959781526589906.Spec : Prop :=
  ∀ n, P1258959781526589906.a n = A220115 n

/-- Found by the tactic `unfold_references`. -/
theorem P1258959781526589906.correct : P1258959781526589906.Spec := by
  intro n
  simp only [A220115, Nat.add_sub_cancel, A220115.P1258959781526589906.a, A220115.P11390568708152913507.a, A000120, A000120.P2816527436160941581.a, A007895, A007895.P12215982180762358004.a, A104324, A104324.P1859779613873930843.a, A213911, A213911.P10704289243874186372.a, A003714, A003714.P565032106299634425.a, A003849, A003849.P15070805603138295355.a, A005187, A005187.P3874015513960485494.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A220115

/-! ## A220115.P12840637621793424995

`A219637(n+1)-(A022342(n+1)+A011371(n))`
-/

namespace A220115.P12840637621793424995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219637 (n + 1) - (A022342 (n + 1) + A011371 n)

end

end A220115.P12840637621793424995

namespace A220115

/-- `A219637(n+1)-(A022342(n+1)+A011371(n))` -/
def P12840637621793424995.Spec : Prop :=
  ∀ n, P12840637621793424995.a n = A220115 n

end A220115

/-! ## A220115.P17471048635561328101

`A265745(A197911(n))-A007895(n)`
-/

namespace A220115.P17471048635561328101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265745 (A197911 n).toNat - A007895 n

end

end A220115.P17471048635561328101

namespace A220115

/-- `A265745(A197911(n))-A007895(n)` -/
def P17471048635561328101.Spec : Prop :=
  ∀ n, P17471048635561328101.a n = A220115 n

end A220115

/-! ## A220115.P1527683757843495943

`A000120(n)-dr(record[A130310(n)])`
-/

namespace A220115.P1527683757843495943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - (SequenceMachineLib.digitalRoot (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) : ℤ)

end

end A220115.P1527683757843495943

namespace A220115

/-- `A000120(n)-dr(record[A130310(n)])` -/
def P1527683757843495943.Spec : Prop :=
  ∀ n, P1527683757843495943.a n = A220115 n

end A220115

/-! ## A220115.P13070415632663397604

`A007895(A048680(n))-A007895(n)`
-/

namespace A220115.P13070415632663397604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (A048680 n).toNat - A007895 n

end

end A220115.P13070415632663397604

namespace A220115

/-- `A007895(A048680(n))-A007895(n)` -/
def P13070415632663397604.Spec : Prop :=
  ∀ n, P13070415632663397604.a n = A220115 n

end A220115

/-! ## A220115.P12264501808909016881

`A000120(n)-A000120(A048679(n))`
-/

namespace A220115.P12264501808909016881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - A000120 (A048679 n).toNat

end

end A220115.P12264501808909016881

namespace A220115

/-- `A000120(n)-A000120(A048679(n))` -/
def P12264501808909016881.Spec : Prop :=
  ∀ n, P12264501808909016881.a n = A220115 n

end A220115

/-! ## A220115.P740149807314370420

`A000120(n)-A000120(record[xor(n, 2*n)/3])`
-/

namespace A220115.P740149807314370420
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor n (2 * n) : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - A000120 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))).toNat

end

end A220115.P740149807314370420

namespace A220115

/-- `A000120(n)-A000120(record[xor(n, 2*n)/3])` -/
def P740149807314370420.Spec : Prop :=
  ∀ n, P740149807314370420.a n = A220115 n

end A220115

/-! ## A220115.P8686952179220985783

`A000120(n)-A000120(A003714(n))`
-/

namespace A220115.P8686952179220985783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - A000120 (A003714 n).toNat

end

end A220115.P8686952179220985783

namespace A220115

/-- `A000120(n)-A000120(A003714(n))` -/
def P8686952179220985783.Spec : Prop :=
  ∀ n, P8686952179220985783.a n = A220115 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P8686952179220985783.correct : P8686952179220985783.Spec := by
  sequence_tactic Tactics.offset_window_closers [A220115] [A220115.P8686952179220985783.a, A220115.P11390568708152913507.a] []

end A220115

/-! ## A220115.P4796980930828805235

`A000120(n)-A000120(A022340(n)/2)`
-/

namespace A220115.P4796980930828805235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - A000120 (SequenceMachineLib.roundAway ((A022340 n : ℚ) / 2)).toNat

end

end A220115.P4796980930828805235

namespace A220115

/-- `A000120(n)-A000120(A022340(n)/2)` -/
def P4796980930828805235.Spec : Prop :=
  ∀ n, P4796980930828805235.a n = A220115 n

end A220115

/-! ## A220115.P15811401405270547953

`A000120(n)-A000120(eq[n, A184617(n)])`
-/

namespace A220115.P15811401405270547953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184617 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - A000120 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A220115.P15811401405270547953

namespace A220115

/-- `A000120(n)-A000120(eq[n, A184617(n)])` -/
def P15811401405270547953.Spec : Prop :=
  ∀ n, P15811401405270547953.a n = A220115 n

end A220115

/-!
# A220116: Numbers k such that the number of 1's in binary expansion of k equals the number of terms in Zeckendorf representation of k.

The programs for A220116, the canonical program `A220116.P3171378606926799839` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220116 has offset 1).

The definition of A220116 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1689 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220116.P4885106283030960526

`eq[0, A220115(n)]`
-/

namespace A220116.P4885106283030960526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220115 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A220116.P4885106283030960526

namespace A220116

/-- `eq[0, A220115(n)]` -/
def P4885106283030960526.Spec : Prop :=
  ∀ n, (P4885106283030960526.a n : ℤ) = A220116 (n + 1)

end A220116

/-! ## A220116.P5850056650189610620

`eq[a(and(n, n-1))+1, A007895(n)]` with `a(0)=0`
-/

namespace A220116.P5850056650189610620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A220116.P5850056650189610620

namespace A220116

/-- `eq[a(and(n, n-1))+1, A007895(n)]` -/
def P5850056650189610620.Spec : Prop :=
  ∀ n, (P5850056650189610620.a n : ℤ) = A220116 (n + 1)

end A220116

/-! ## A220116.P13819472096917908406

`eq[A000120(n), A007895(n)]`
-/

namespace A220116.P13819472096917908406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A220116.P13819472096917908406

namespace A220116

/-- `eq[A000120(n), A007895(n)]` -/
def P13819472096917908406.Spec : Prop :=
  ∀ n, (P13819472096917908406.a n : ℤ) = A220116 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13819472096917908406.correct : P13819472096917908406.Spec := by
  sequence_tactic Tactics.window7_closers_references [A220116] [A220116.P13819472096917908406.f1, A220116.P13819472096917908406.f2, A220116.P13819472096917908406.a, A220116.P3171378606926799839.f1, A220116.P3171378606926799839.f2, A220116.P3171378606926799839.a] [A000120, A000120.P2816527436160941581.a, A007895, A007895.P12215982180762358004.a, A063787, A063787.P13236937262237871159.a, A143299, A143299.P12178535065792994724.a, A003714, A003714.P565032106299634425.a, A005187, A005187.P3874015513960485494.a, A003849, A003849.P15070805603138295355.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a]

end A220116

/-! ## A220116.P17560283460923486919

`lt[abs(A220115(n)), A054977(n)]`
-/

namespace A220116.P17560283460923486919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A220115 n|

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A220116.P17560283460923486919

namespace A220116

/-- `lt[abs(A220115(n)), A054977(n)]` -/
def P17560283460923486919.Spec : Prop :=
  ∀ n, (P17560283460923486919.a n : ℤ) = A220116 (n + 1)

end A220116

/-! ## A220116.P15136622952307125914

`eq[dr(A014417(n)), A000120(n)]`
-/

namespace A220116.P15136622952307125914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A014417 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A220116.P15136622952307125914

namespace A220116

/-- `eq[dr(A014417(n)), A000120(n)]` -/
def P15136622952307125914.Spec : Prop :=
  ∀ n, (P15136622952307125914.a n : ℤ) = A220116 (n + 1)

end A220116

/-! ## A220116.P10026493907906876635

`eq[n, A219641(n)+A000120(n)]`
-/

namespace A220116.P10026493907906876635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219641 n + A000120 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A220116.P10026493907906876635

namespace A220116

/-- `eq[n, A219641(n)+A000120(n)]` -/
def P10026493907906876635.Spec : Prop :=
  ∀ n, (P10026493907906876635.a n : ℤ) = A220116 (n + 1)

end A220116

/-! ## A220116.P16343785483684818055

`eq[n, A005187(n)-A219641(n)]`
-/

namespace A220116.P16343785483684818055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 n - A219641 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A220116.P16343785483684818055

namespace A220116

/-- `eq[n, A005187(n)-A219641(n)]` -/
def P16343785483684818055.Spec : Prop :=
  ∀ n, (P16343785483684818055.a n : ℤ) = A220116 (n + 1)

end A220116

/-! ## A220116.P3171378606926799839

`eq[A063787(n+1), A143299(n+1)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A220116

/-- `eq[A063787(n+1), A143299(n+1)]` -/
def P3171378606926799839.Spec : Prop :=
  ∀ n, (P3171378606926799839.a n : ℤ) = A220116 (n + 1)

theorem P3171378606926799839.correct : P3171378606926799839.Spec := by
  intro n
  simp only [A220116, Nat.add_sub_cancel]

end A220116

/-! ## A220116.P10375954508905667458

`eq[2, A288625(n+1)-A005187(n)]`
-/

namespace A220116.P10375954508905667458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288625 (n + 1) - A005187 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A220116.P10375954508905667458

namespace A220116

/-- `eq[2, A288625(n+1)-A005187(n)]` -/
def P10375954508905667458.Spec : Prop :=
  ∀ n, (P10375954508905667458.a n : ℤ) = A220116 (n + 1)

end A220116

/-! ## A220116.P12239340667528801694

`eq[A007895(n)+1, A000005(A001316(n))]`
-/

namespace A220116.P12239340667528801694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A001316 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A220116.P12239340667528801694

namespace A220116

/-- `eq[A007895(n)+1, A000005(A001316(n))]` -/
def P12239340667528801694.Spec : Prop :=
  ∀ n, (P12239340667528801694.a n : ℤ) = A220116 (n + 1)

end A220116

/-! ## A220116.P15417236000650680447

`eq[A001316(n), A001316(A003714(n))]`
-/

namespace A220116.P15417236000650680447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A003714 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A220116.P15417236000650680447

namespace A220116

/-- `eq[A001316(n), A001316(A003714(n))]` -/
def P15417236000650680447.Spec : Prop :=
  ∀ n, (P15417236000650680447.a n : ℤ) = A220116 (n + 1)

end A220116

/-! ## A220116.P6985628242883092700

`eq[A001316(n), A001316(A022340(n))]`
-/

namespace A220116.P6985628242883092700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A022340 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A220116.P6985628242883092700

namespace A220116

/-- `eq[A001316(n), A001316(A022340(n))]` -/
def P6985628242883092700.Spec : Prop :=
  ∀ n, (P6985628242883092700.a n : ℤ) = A220116 (n + 1)

end A220116

/-! ## A220116.P11965777423593123198

`eq[A000120(n), A000120(A048679(n))]`
-/

namespace A220116.P11965777423593123198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A048679 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A220116.P11965777423593123198

namespace A220116

/-- `eq[A000120(n), A000120(A048679(n))]` -/
def P11965777423593123198.Spec : Prop :=
  ∀ n, (P11965777423593123198.a n : ℤ) = A220116 (n + 1)

end A220116

/-! ## A220116.P3002278094304758623

`eq[A007895(n), A007895(A048680(n))]`
-/

namespace A220116.P3002278094304758623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (A048680 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A220116.P3002278094304758623

namespace A220116

/-- `eq[A007895(n), A007895(A048680(n))]` -/
def P3002278094304758623.Spec : Prop :=
  ∀ n, (P3002278094304758623.a n : ℤ) = A220116 (n + 1)

end A220116

/-! ## A220116.P5779235535331500203

`eq[A000120(n), A000120(A003714(n))]`
-/

namespace A220116.P5779235535331500203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A003714 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A220116.P5779235535331500203

namespace A220116

/-- `eq[A000120(n), A000120(A003714(n))]` -/
def P5779235535331500203.Spec : Prop :=
  ∀ n, (P5779235535331500203.a n : ℤ) = A220116 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5779235535331500203.correct : P5779235535331500203.Spec := by
  sequence_tactic Tactics.window7_closers_references [A220116] [A220116.P5779235535331500203.f1, A220116.P5779235535331500203.f2, A220116.P5779235535331500203.a, A220116.P3171378606926799839.f1, A220116.P3171378606926799839.f2, A220116.P3171378606926799839.a] [A000120, A000120.P2816527436160941581.a, A003714, A003714.P565032106299634425.a, A063787, A063787.P13236937262237871159.a, A143299, A143299.P12178535065792994724.a, A003849, A003849.P15070805603138295355.a, A005187, A005187.P3874015513960485494.a, A007895, A007895.P12215982180762358004.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a]

end A220116

/-! ## A220116.P14427720576024133674

`eq[A000120(n), A000120(A022340(n))]`
-/

namespace A220116.P14427720576024133674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A022340 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A220116.P14427720576024133674

namespace A220116

/-- `eq[A000120(n), A000120(A022340(n))]` -/
def P14427720576024133674.Spec : Prop :=
  ∀ n, (P14427720576024133674.a n : ℤ) = A220116 (n + 1)

end A220116

/-!
# A220118: First occurrence of -n in A220115.

The programs for A220118, there is no canonical definition to state claims against.
-/

/-! ## A220118.P6638841336450632314

`and(A236383(2*(n+2)), A236399(A236413(n+1)))`
-/

namespace A220118.P6638841336450632314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A236383 (2 * (n + 2))) (A236399 (A236413 (n + 1)).toNat)

end

end A220118.P6638841336450632314

/-!
# A220121: Corresponding to the bases in A220120, the smallest primes such that there are two smaller that juxtaposed with it all 6 ways produces primes.

The programs for A220121, there is no canonical definition to state claims against.
-/

/-! ## A220121.P18308610885259872282

`A299791(A054864(n+1))`
-/

namespace A220121.P18308610885259872282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299791 (A054864 (n + 1)).toNat

end

end A220121.P18308610885259872282

/-!
# A220122: Number A(n,k) of tilings of a k X n rectangle using integer-sided rectangular tiles of area k; square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A220122, there is no canonical definition to state claims against.
-/

/-! ## A220122.P8663223454938675029

`A332288(A370030(n+1)+A098220(n+1))`
-/

namespace A220122.P8663223454938675029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332288 (A370030 (n + 1) + A098220 (n + 1)).toNat

end

end A220122.P8663223454938675029

/-! ## A220122.P16347365558461491859

`gcd(A053618(2*n+3), A317073(A371417(n+1)))`
-/

namespace A220122.P16347365558461491859
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A053618 (2 * n + 3)) (A317073 (A371417 (n + 1)).toNat)

end

end A220122.P16347365558461491859

/-! ## A220122.P2377514576920699449

`gcd(7*C(n, 2)+n, A003238(A219727(n)))`
-/

namespace A220122.P2377514576920699449
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (7 * Nat.choose n 2 + n : ℤ) (A003238 (A219727 n).toNat)

end

end A220122.P2377514576920699449

/-! ## A220122.P789162716909450376

`gcd(A008284(A229142(n)), A168036(n))`
-/

namespace A220122.P789162716909450376
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008284 (A229142 n).toNat) (A168036 n)

end

end A220122.P789162716909450376

/-! ## A220122.P10536297247019621304

`gcd(A151797(A139083(n+1)), A294775(n+1))`
-/

namespace A220122.P10536297247019621304
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A151797 (A139083 (n + 1)).toNat) (A294775 (n + 1))

end

end A220122.P10536297247019621304

/-!
# A220123: Number of tilings of a 4 X n rectangle using integer-sided rectangular tiles of area 4.

The programs for A220123, the canonical program `A220123.P10863010559685402126` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220123 has offset 0).

The definition of A220123 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220123.P6543239438895782523

`ogf((1-x^4)/(1-x-x^2-5x^4+x^5-x^6+x^8))`
-/

namespace A220123.P6543239438895782523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 0, -1] [1, -1, -1, 0, -5, 1, -1, 0, 1] n

end

end A220123.P6543239438895782523

namespace A220123

/-- `ogf((1-x^4)/(1-x-x^2-5x^4+x^5-x^6+x^8))` -/
def P6543239438895782523.Spec : Prop :=
  ∀ n, P6543239438895782523.a n = A220123 n

/-- Found by the tactic `generating_function`. -/
theorem P6543239438895782523.correct : P6543239438895782523.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220123, Nat.add_sub_cancel, A220123.P6543239438895782523.a, A220123.P10863010559685402126.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A220123

/-! ## A220123.P10863010559685402126

`a(n-1)+a(n-2)+5*a(n-4)-a(n-5)+a(n-6)-a(n-8)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=9, a(5)=16, a(6)=35, a(7)=65`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220123

/-- `a(n-1)+a(n-2)+5*a(n-4)-a(n-5)+a(n-6)-a(n-8)` -/
def P10863010559685402126.Spec : Prop :=
  ∀ n, P10863010559685402126.a n = A220123 n

theorem P10863010559685402126.correct : P10863010559685402126.Spec := by
  intro n
  simp only [A220123]

end A220123

/-! ## A220123.P6265361702874841784

`A220122(∑[n+5]+5)`
-/

namespace A220123.P6265361702874841784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220122 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A220123.P6265361702874841784

namespace A220123

/-- `A220122(∑[n+5]+5)` -/
def P6265361702874841784.Spec : Prop :=
  ∀ n, P6265361702874841784.a n = A220123 n

end A220123

/-! ## A220123.P10971589101091408366

`A262689(A241156(n+2))`
-/

namespace A220123.P10971589101091408366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262689 (A241156 (n + 2)).toNat

end

end A220123.P10971589101091408366

namespace A220123

/-- `A262689(A241156(n+2))` -/
def P10971589101091408366.Spec : Prop :=
  ∀ n, P10971589101091408366.a n = A220123 n

end A220123

/-!
# A220124: Number of tilings of a 6 X n rectangle using integer-sided rectangular tiles of area 6.

The programs for A220124, there is no canonical definition to state claims against.
-/

/-! ## A220124.P10998177450651285819

`A220122(C(n+7, 2)+n)`
-/

namespace A220124.P10998177450651285819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220122 (Nat.choose (n + 7) 2 + n)

end

end A220124.P10998177450651285819

/-!
# A220125: Number of tilings of an 8 X n rectangle using integer-sided rectangular tiles of area 8.

The programs for A220125, there is no canonical definition to state claims against.
-/

/-! ## A220125.P16935114646137035566

`A220122(A051936(n+9))`
-/

namespace A220125.P16935114646137035566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220122 (A051936 (n + 9)).toNat

end

end A220125.P16935114646137035566

/-!
# A220126: Number of tilings of a 9 X n rectangle using integer-sided rectangular tiles of area 9.

The programs for A220126, there is no canonical definition to state claims against.
-/

/-! ## A220126.P2666851928811136115

`A220122(A056000(n+6))`
-/

namespace A220126.P2666851928811136115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220122 (A056000 (n + 6)).toNat

end

end A220126.P2666851928811136115

/-! ## A220126.P7953567701468569082

`A343378(A288039(n+1))`
-/

namespace A220126.P7953567701468569082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343378 (A288039 (n + 1)).toNat

end

end A220126.P7953567701468569082

/-!
# A220127: Number of tilings of a 10 X n rectangle using integer-sided rectangular tiles of area 10.

The programs for A220127, there is no canonical definition to state claims against.
-/

/-! ## A220127.P11083786602661325491

`A220122(eq[10, A025581(n)])`
-/

namespace A220127.P11083786602661325491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220122 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A220127.P11083786602661325491

/-!
# A220128: 1 followed by period 6: (1, 3, 2, 3, 1, 4) repeated; offset 0.

The programs for A220128, the canonical program `A220128.P4288645572840967619` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220128 has offset 0).

The definition of A220128 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220128.P4288645572840967619

`ogf((1+2x+4x^2+4x^3+3x^4)/(1+x-x^3-x^4))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220128

/-- `ogf((1+2x+4x^2+4x^3+3x^4)/(1+x-x^3-x^4))` -/
def P4288645572840967619.Spec : Prop :=
  ∀ n, P4288645572840967619.a n = A220128 n

theorem P4288645572840967619.correct : P4288645572840967619.Spec := by
  intro n
  simp only [A220128]

end A220128

/-!
# A220129: 1 followed by period 12: (1, 5, 3, 9, 1, 7, 1, 9, 3, 5, 1, 11) repeated; offset 0.

The programs for A220129, the canonical program `A220129.P7165154117703752753` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220129 has offset 0).

The definition of A220129 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220129.P7165154117703752753

`ogf((1+2x+7x^2+9x^3+16x^4+11x^5+10x^6)/(1+x+x^2-x^4-x^5-x^6))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220129

/-- `ogf((1+2x+7x^2+9x^3+16x^4+11x^5+10x^6)/(1+x+x^2-x^4-x^5-x^6))` -/
def P7165154117703752753.Spec : Prop :=
  ∀ n, P7165154117703752753.a n = A220129 n

theorem P7165154117703752753.correct : P7165154117703752753.Spec := by
  intro n
  simp only [A220129]

end A220129

/-!
# A220130: Number of tilings of an n X 5 rectangle using integer-sided rectangular tiles of area n.

The programs for A220130, there is no canonical definition to state claims against.
-/

/-! ## A220130.P9932420149125941110

`A220122(∑[n+5]+15)`
-/

namespace A220130.P9932420149125941110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220122 (∑ j ∈ Finset.range (n + 1), f1 j + 15)

end

end A220130.P9932420149125941110

/-!
# A220131: Number of tilings of an n X 6 rectangle using integer-sided rectangular tiles of area n.

The programs for A220131, there is no canonical definition to state claims against.
-/

/-! ## A220131.P12160917618677325413

`A220122(eq[6, A002262(n)])`
-/

namespace A220131.P12160917618677325413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220122 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A220131.P12160917618677325413

/-!
# A220132: Number of tilings of an n X 7 rectangle using integer-sided rectangular tiles of area n.

The programs for A220132, there is no canonical definition to state claims against.
-/

/-! ## A220132.P8585407016432011131

`A220122(A167487(n+6))`
-/

namespace A220132.P8585407016432011131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220122 (A167487 (n + 6)).toNat

end

end A220132.P8585407016432011131

/-!
# A220133: Number of tilings of an n X 8 rectangle using integer-sided rectangular tiles of area n.

The programs for A220133, there is no canonical definition to state claims against.
-/

/-! ## A220133.P1299018010156480937

`A220122(eq[8, A002262(n)])`
-/

namespace A220133.P1299018010156480937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220122 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A220133.P1299018010156480937

/-!
# A220134: Number of tilings of an n X 9 rectangle using integer-sided rectangular tiles of area n.

The programs for A220134, there is no canonical definition to state claims against.
-/

/-! ## A220134.P16118605958259528006

`A220122(eq[9, A002262(n)])`
-/

namespace A220134.P16118605958259528006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220122 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A220134.P16118605958259528006

/-!
# A220135: Number of tilings of an n X 10 rectangle using integer-sided rectangular tiles of area n.

The programs for A220135, there is no canonical definition to state claims against.
-/

/-! ## A220135.P10689788923102889139

`A220122(eq[10, A002262(n)])`
-/

namespace A220135.P10689788923102889139
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220122 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A220135.P10689788923102889139

/-!
# A220136: Number of ways that a number n can be written as ddd...d where d is a digit in base b with 1 < b < n-1.

The programs for A220136, there is no canonical definition to state claims against.
-/

/-! ## A220136.P47768825787962589

`A005089(or(A000045(n), A300506(n+1)))`
-/

namespace A220136.P47768825787962589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005089 (Int.lor (A000045 n) (A300506 (n + 1))).toNat

end

end A220136.P47768825787962589

/-! ## A220136.P16161603826061188983

`and(A109699(n+2), A136735(3*(n+1)))`
-/

namespace A220136.P16161603826061188983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A109699 (n + 2)) (A136735 (3 * (n + 1)))

end

end A220136.P16161603826061188983

/-! ## A220136.P18151802152935334335

`A124766(A245559(n+1)*A340795(n+1))`
-/

namespace A220136.P18151802152935334335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124766 (A245559 (n + 1) * A340795 (n + 1)).toNat

end

end A220136.P18151802152935334335

/-! ## A220136.P4946758531632451573

`A333382(A199973(2*n+1)%A092311(n+1))`
-/

namespace A220136.P4946758531632451573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333382 (Int.tmod (A199973 (2 * n + 1)) (A092311 (n + 1))).toNat

end

end A220136.P4946758531632451573

/-! ## A220136.P10269345534554219590

`A352514(A352544(n)-A352493(n+3))`
-/

namespace A220136.P10269345534554219590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352514 (A352544 n - A352493 (n + 3)).toNat

end

end A220136.P10269345534554219590

/-!
# A220137: Numerator of the fraction of Fibonacci numbers divisible by n.

The programs for A220137, there is no canonical definition to state claims against.
-/

/-! ## A220137.P5864905412412455943

`A182816(gcd(A299169(n+2), A380393(3*(n+1))))`
-/

namespace A220137.P5864905412412455943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182816 (Int.gcd (A299169 (n + 2)) (A380393 (3 * (n + 1))))

end

end A220137.P5864905412412455943

/-!
# A220139: The highest value of the Collatz iteration (3x+1) starting at a(n-1) + 1, with a(1) = 1.

The programs for A220139, there is no canonical definition to state claims against.
-/

/-! ## A220139.P10630826481178808381

`record[A025586(∑[A290776(n)])]`
-/

namespace A220139.P10630826481178808381
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290776 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025586 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220139.P10630826481178808381

/-! ## A220139.P15359039955242195270

`A087251(A328314(1+a(n-1)))` with `a(0)=1`
-/

namespace A220139.P15359039955242195270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A087251 (A328314 (1 + a (n - 1)).toNat).toNat

end

end A220139.P15359039955242195270

/-! ## A220139.P18065286668680818978

`record[A025586(T(n-1,k-1)+1)]` with `a(0)=1`
-/

namespace A220139.P18065286668680818978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A025586 (SequenceMachineLib.triUpLeft f1 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220139.P18065286668680818978

/-!
# A220141: Prime numbers p that yield a new record for the least number k such that p*k + 1 and p*k - 1 are twin primes.

The programs for A220141, there is no canonical definition to state claims against.
-/

/-! ## A220141.P14430845935936717296

`A127518(A220143(n+2))`
-/

namespace A220141.P14430845935936717296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127518 (A220143 (n + 2)).toNat

end

end A220141.P14430845935936717296

/-! ## A220141.P17251916388848397058

`record[A006530(A071256(n+1)*A220143(n+1))]`
-/

namespace A220141.P17251916388848397058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A071256 (n + 1) * A220143 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220141.P17251916388848397058

/-! ## A220141.P14862666016443142518

`record[A006530(A220143(n+1)*A238849(n+1))]`
-/

namespace A220141.P14862666016443142518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A220143 (n + 1) * A238849 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220141.P14862666016443142518

/-!
# A220142: The values of k in A220141.

The programs for A220142, there is no canonical definition to state claims against.
-/

/-! ## A220142.P1314871479449278380

`record[A071407(n+1)]`
-/

namespace A220142.P1314871479449278380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071407 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220142.P1314871479449278380

/-! ## A220142.P5036160215063399273

`record[A071558(p?[2*n+1])]`
-/

namespace A220142.P5036160215063399273
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071558 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220142.P5036160215063399273

/-! ## A220142.P16542050653693624974

`A071558(A220141(1+n))`
-/

namespace A220142.P16542050653693624974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071558 (A220141 (1 + n)).toNat

end

end A220142.P16542050653693624974

/-! ## A220142.P8661427785755385557

`record[A071558(A000040(n+1))]`
-/

namespace A220142.P8661427785755385557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071558 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220142.P8661427785755385557

/-! ## A220142.P1606639481207353615

`record[A071558(A093074(n+1))]`
-/

namespace A220142.P1606639481207353615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071558 (A093074 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220142.P1606639481207353615

/-!
# A220143: Numbers n that yield a new record for k such that n*k+1 and n*k-1 are twin primes.

The programs for A220143, there is no canonical definition to state claims against.
-/

/-! ## A220143.P16322832044260206905

`A257771(A052383(n+1)+1)`
-/

namespace A220143.P16322832044260206905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257771 (A052383 (n + 1) + 1).toNat

end

end A220143.P16322832044260206905

/-! ## A220143.P11950808502473755107

`lt[A317492(n+1), A071558(n+1)]+1`
-/

namespace A220143.P11950808502473755107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071558 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A220143.P11950808502473755107

/-!
# A220144: The values of k in A220143.

The programs for A220144, there is no canonical definition to state claims against.
-/

/-! ## A220144.P4936591407992036423

`record[A071558(n+1)]`
-/

namespace A220144.P4936591407992036423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071558 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220144.P4936591407992036423

/-! ## A220144.P1820152363214139443

`record[A071256(n+1)/(n+1)]`
-/

namespace A220144.P1820152363214139443
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071256 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220144.P1820152363214139443

/-! ## A220144.P4616814787641814160

`A071558(A220143(n+1))`
-/

namespace A220144.P4616814787641814160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071558 (A220143 (n + 1)).toNat

end

end A220144.P4616814787641814160

/-! ## A220144.P3856625545069805917

`record[(6*A071256(n+1))%A016969(n)]`
-/

namespace A220144.P3856625545069805917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (6 * A071256 (n + 1)) (A016969 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220144.P3856625545069805917

/-! ## A220144.P6156467700688257847

`record[(11*A071256(n+1))%A017509(n)]`
-/

namespace A220144.P6156467700688257847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (11 * A071256 (n + 1)) (A017509 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220144.P6156467700688257847

/-!
# A220145: The Collatz (3x+1) iteration mod 2 with bits combined.

The programs for A220145, there is no canonical definition to state claims against.
-/

/-! ## A220145.P6613070126426951378

`A007088(A221468(n+1))`
-/

namespace A220145.P6613070126426951378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A221468 (n + 1)).toNat

end

end A220145.P6613070126426951378

/-!
# A220146: Number of n X n arrays of the minimum value of corresponding elements and their horizontal or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 n X n array.

The programs for A220146, there is no canonical definition to state claims against.
-/

/-! ## A220146.P3224651775911562262

`A220153(∑[4*n]+1)`
-/

namespace A220146.P3224651775911562262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220153 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220146.P3224651775911562262

/-! ## A220146.P2331997451999165085

`record[A220153(A330613(n+1))]`
-/

namespace A220146.P2331997451999165085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220153 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220146.P2331997451999165085

/-! ## A220146.P10416285981734438121

`record[A220153(A284254(n²+1))]`
-/

namespace A220146.P10416285981734438121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220153 (A284254 (n ^ 2 + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220146.P10416285981734438121

/-!
# A220147: Number of n X 2 arrays of the minimum value of corresponding elements and their horizontal or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 n X 2 array.

The programs for A220147, the canonical program `A220147.P10870564139224795462` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220147 has offset 1).

The definition of A220147 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220147.P8609842972264786225

`ogf((3-4x+x^2+2x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A220147.P8609842972264786225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -4, 1, 2] [1, -5, 10, -10, 5, -1] n

end

end A220147.P8609842972264786225

namespace A220147

/-- `ogf((3-4x+x^2+2x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P8609842972264786225.Spec : Prop :=
  ∀ n, P8609842972264786225.a n = A220147 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8609842972264786225.correct : P8609842972264786225.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220147, Nat.add_sub_cancel, A220147.P8609842972264786225.a, A220147.P10870564139224795462.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A220147

/-! ## A220147.P3356084490462085390

`1/12*(n+1)^4-1/6*(n+1)^3+29/12*(n+1)²+2/3*(n+1)`
-/

namespace A220147.P3356084490462085390
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 12 * ((n + 1) ^ 4 : ℚ) - (1 : ℚ) / 6 * ((n + 1) ^ 3 : ℚ) + (29 : ℚ) / 12 * ((n + 1) ^ 2 : ℚ) + (2 : ℚ) / 3 * (n + 1 : ℚ)

end

end A220147.P3356084490462085390

namespace A220147

/-- `1/12*(n+1)^4-1/6*(n+1)^3+29/12*(n+1)²+2/3*(n+1)` -/
def P3356084490462085390.Spec : Prop :=
  ∀ n, P3356084490462085390.a n = (A220147 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P3356084490462085390.correct : P3356084490462085390.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A220147, Nat.add_sub_cancel, A220147.P3356084490462085390.a, A220147.P10870564139224795462.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A220147, Nat.add_sub_cancel, A220147.P3356084490462085390.a, A220147.P10870564139224795462.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A220147

/-! ## A220147.P10870564139224795462

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=3, a(1)=11, a(2)=26, a(3)=52, a(4)=95`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220147

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P10870564139224795462.Spec : Prop :=
  ∀ n, P10870564139224795462.a n = A220147 (n + 1)

theorem P10870564139224795462.correct : P10870564139224795462.Spec := by
  intro n
  simp only [A220147, Nat.add_sub_cancel]

end A220147

/-! ## A220147.P10424479521488125609

`∑[∑[∑[a(n-1)+2]]]` with `a(0)=3, a(1)=2, a(2)=2`
-/

namespace A220147.P10424479521488125609
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [3, 2, 2] fun n f3 =>
  f3 (n - 1) + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220147.P10424479521488125609

namespace A220147

/-- `∑[∑[∑[a(n-1)+2]]]` -/
def P10424479521488125609.Spec : Prop :=
  ∀ n, (P10424479521488125609.a n : ℤ) = A220147 (n + 1)

end A220147

/-!
# A220148: Number of n X 3 arrays of the minimum value of corresponding elements and their horizontal or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 n X 3 array.

The programs for A220148, the canonical program `A220148.P1911456219640313020` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220148 has offset 1).

The definition of A220148 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220148.P1911456219640313020

`ogf((6-49x+197x^2-484x^3+815x^4-997x^5+934x^6-685x^7+389x^8-161x^9+42x^10-5x^11)/(1-12x+66x^2-220x^3+495x^4-792x^5+924x^6-792x^7+495x^8-220x^9+66x^10-12x^11+x^12))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220148

/-- `ogf((6-49x+197x^2-484x^3+815x^4-997x^5+934x^6-685x^7+389x^8-161x^9+42x^10-5x^11)/(1-12x+66x^2-220x^3+495x^4-792x^5+924x^6-792x^7+495x^8-220x^9+66x^10-12x^11+x^12))` -/
def P1911456219640313020.Spec : Prop :=
  ∀ n, P1911456219640313020.a n = A220148 (n + 1)

theorem P1911456219640313020.correct : P1911456219640313020.Spec := by
  intro n
  simp only [A220148, Nat.add_sub_cancel]

end A220148

/-! ## A220148.P9328020673710612697

`A220153(∑[n+3]+1)`
-/

namespace A220148.P9328020673710612697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220153 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220148.P9328020673710612697

namespace A220148

/-- `A220153(∑[n+3]+1)` -/
def P9328020673710612697.Spec : Prop :=
  ∀ n, P9328020673710612697.a n = A220148 (n + 1)

end A220148

/-!
# A220149: Number of nX4 arrays of the minimum value of corresponding elements and their horizontal or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 nX4 array.

The programs for A220149, there is no canonical definition to state claims against.
-/

/-! ## A220149.P14284492432203567545

`A220153(∑[n+4]+3)`
-/

namespace A220149.P14284492432203567545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220153 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A220149.P14284492432203567545

/-!
# A220150: Number of n X 5 arrays of the minimum value of corresponding elements and their horizontal or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 n X 5 array.

The programs for A220150, there is no canonical definition to state claims against.
-/

/-! ## A220150.P2372533893257214181

`A220153(Δ[A264443(n)])`
-/

namespace A220150.P2372533893257214181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220153 (f1 (n + 1) - f1 n).toNat

end

end A220150.P2372533893257214181

/-!
# A220151: Number of nX6 arrays of the minimum value of corresponding elements and their horizontal or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 nX6 array.

The programs for A220151, there is no canonical definition to state claims against.
-/

/-! ## A220151.P17630476168731689161

`A220153(∑[n+6]+10)`
-/

namespace A220151.P17630476168731689161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220153 (∑ j ∈ Finset.range (n + 1), f1 j + 10)

end

end A220151.P17630476168731689161

/-!
# A220152: Number of nX7 arrays of the minimum value of corresponding elements and their horizontal or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 nX7 array.

The programs for A220152, there is no canonical definition to state claims against.
-/

/-! ## A220152.P17871636493050042038

`A220153(A055999(n+4))`
-/

namespace A220152.P17871636493050042038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220153 (A055999 (n + 4)).toNat

end

end A220152.P17871636493050042038

/-!
# A220154: Number of 2 X n arrays of the minimum value of corresponding elements and their horizontal or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 2 X n array.

The programs for A220154, the canonical program `A220154.P3287903527583354397` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220154 has offset 1).

The definition of A220154 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220154.P18253931338667057938

`ogf((6-7x+8x^2+8x^3-4x^4)/(1-3x+3x^2-x^3))`
-/

namespace A220154.P18253931338667057938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -7, 8, 8, -4] [1, -3, 3, -1] n

end

end A220154.P18253931338667057938

namespace A220154

/-- `ogf((6-7x+8x^2+8x^3-4x^4)/(1-3x+3x^2-x^3))` -/
def P18253931338667057938.Spec : Prop :=
  ∀ n, P18253931338667057938.a n = A220154 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18253931338667057938.correct : P18253931338667057938.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220154, Nat.add_sub_cancel, A220154.P18253931338667057938.a, A220154.P3287903527583354397.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A220154

/-! ## A220154.P3287903527583354397

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=6, a(1)=11, a(2)=23, a(3)=50, a(4)=88`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220154

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P3287903527583354397.Spec : Prop :=
  ∀ n, P3287903527583354397.a n = A220154 (n + 1)

theorem P3287903527583354397.correct : P3287903527583354397.Spec := by
  intro n
  simp only [A220154, Nat.add_sub_cancel]

end A220154

/-! ## A220154.P10768706100866545254

`A005899(n)+A000326(round(acot(n)+n))`
-/

namespace A220154.P10768706100866545254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005899 n + A000326 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

end

end A220154.P10768706100866545254

namespace A220154

/-- `A005899(n)+A000326(round(acot(n)+n))` -/
def P10768706100866545254.Spec : Prop :=
  ∀ n, P10768706100866545254.a n = A220154 (n + 1)

end A220154

/-! ## A220154.P14601541640123263124

`A141056(A151800(n))+A022268(n)`
-/

namespace A220154.P14601541640123263124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141056 (A151800 n).toNat + A022268 n

end

end A220154.P14601541640123263124

namespace A220154

/-- `A141056(A151800(n))+A022268(n)` -/
def P14601541640123263124.Spec : Prop :=
  ∀ n, P14601541640123263124.a n = A220154 (n + 1)

end A220154

/-! ## A220154.P2704765173880601678

`A143689(n)+A080335(record[A029579(n)])`
-/

namespace A220154.P2704765173880601678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143689 n + A080335 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A220154.P2704765173880601678

namespace A220154

/-- `A143689(n)+A080335(record[A029579(n)])` -/
def P2704765173880601678.Spec : Prop :=
  ∀ n, P2704765173880601678.a n = A220154 (n + 1)

end A220154

/-! ## A220154.P5402632811264332599

`A005899(n)+A000326(A233583(n+1))`
-/

namespace A220154.P5402632811264332599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005899 n + A000326 (A233583 (n + 1)).toNat

end

end A220154.P5402632811264332599

namespace A220154

/-- `A005899(n)+A000326(A233583(n+1))` -/
def P5402632811264332599.Spec : Prop :=
  ∀ n, P5402632811264332599.a n = A220154 (n + 1)

end A220154

/-! ## A220154.P10549808546046481790

`A016825(record[A000463(n+1)])+A000326(n)`
-/

namespace A220154.P10549808546046481790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat + A000326 n

end

end A220154.P10549808546046481790

namespace A220154

/-- `A016825(record[A000463(n+1)])+A000326(n)` -/
def P10549808546046481790.Spec : Prop :=
  ∀ n, P10549808546046481790.a n = A220154 (n + 1)

end A220154

/-!
# A220155: Number of 3Xn arrays of the minimum value of corresponding elements and their horizontal or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 3Xn array.

The programs for A220155, there is no canonical definition to state claims against.
-/

/-! ## A220155.P14290665874825343078

`A220153(∑[n+2]+4)`
-/

namespace A220155.P14290665874825343078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220153 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220155.P14290665874825343078

/-! ## A220155.P7915874740499686452

`record[A220153(A167614(floor(n/(xor(n, n+1)+1))+1))]`
-/

namespace A220155.P7915874740499686452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220153 (A167614 (⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋ + 1).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220155.P7915874740499686452

/-!
# A220156: Number of 4Xn arrays of the minimum value of corresponding elements and their horizontal or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 4Xn array.

The programs for A220156, there is no canonical definition to state claims against.
-/

/-! ## A220156.P10444901974283177956

`A220153(∑[n+3]+7)`
-/

namespace A220156.P10444901974283177956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220153 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A220156.P10444901974283177956

/-!
# A220157: Number of 5Xn arrays of the minimum value of corresponding elements and their horizontal or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 5Xn array.

The programs for A220157, there is no canonical definition to state claims against.
-/

/-! ## A220157.P14086236048579733836

`A220153(C(n+6, 2)-n)`
-/

namespace A220157.P14086236048579733836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220153 (Nat.choose (n + 6) 2 - n)

end

end A220157.P14086236048579733836

/-!
# A220158: Number of 6Xn arrays of the minimum value of corresponding elements and their horizontal or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 6Xn array.

The programs for A220158, there is no canonical definition to state claims against.
-/

/-! ## A220158.P13192161903947666704

`A220153(A166136(n+4))`
-/

namespace A220158.P13192161903947666704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220153 (A166136 (n + 4)).toNat

end

end A220158.P13192161903947666704

/-!
# A220159: Number of 7Xn arrays of the minimum value of corresponding elements and their horizontal or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..2 7Xn array.

The programs for A220159, there is no canonical definition to state claims against.
-/

/-! ## A220159.P4555322166678733113

`A220153(A056119(n)+28)`
-/

namespace A220159.P4555322166678733113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220153 (A056119 n + 28).toNat

end

end A220159.P4555322166678733113

/-!
# A220160: Numbers n for which phi(n) = phi(n-1) - phi(n+1).

The programs for A220160, there is no canonical definition to state claims against.
-/

/-! ## A220160.P6946193034936769665

`1+A197112(n+1)`
-/

namespace A220160.P6946193034936769665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A197112 (n + 1)

end

end A220160.P6946193034936769665

/-! ## A220160.P6282630013720559176

`A066232(1+n)-1`
-/

namespace A220160.P6282630013720559176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066232 (1 + n) - 1

end

end A220160.P6282630013720559176

/-! ## A220160.P6303330752696496005

`xor(1, A066232(n+1))`
-/

namespace A220160.P6303330752696496005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A066232 (n + 1))

end

end A220160.P6303330752696496005

/-! ## A220160.P14649224338367798172

`abs(1-A066232(-xor(n, -1)))`
-/

namespace A220160.P14649224338367798172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A066232 (-Int.xor (n : ℤ) (-1)).toNat|

end

end A220160.P14649224338367798172

/-!
# A220161: a(n) = 1 + 2^(2^n) + 2^(2^(n+1)).

The programs for A220161, the canonical program `A220161.P16072184001693440708` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220161 has offset 0).

The definition of A220161 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1+2^2^n+2^2^(n+1)` (program `A220161.P16072184001693440708`, by `A220161.P16072184001693440708.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A220161.P16072184001693440708

`1+2^2^n+2^2^(n+1)`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220161

/-- `1+2^2^n+2^2^(n+1)` -/
def P16072184001693440708.Spec : Prop :=
  ∀ n, (P16072184001693440708.a n : ℤ) = A220161 n

theorem P16072184001693440708.correct : P16072184001693440708.Spec := by
  intro n
  simp only [A220161]

end A220161

/-! ## A220161.P14639778649746871854

`7*A198411(n)`
-/

namespace A220161.P14639778649746871854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A198411 n

end

end A220161.P14639778649746871854

namespace A220161

/-- `7*A198411(n)` -/
def P14639778649746871854.Spec : Prop :=
  ∀ n, P14639778649746871854.a n = A220161 n

end A220161

/-! ## A220161.P13931950368680666372

`A001576(2^n)`
-/

namespace A220161.P13931950368680666372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001576 (2 ^ n)

end

end A220161.P13931950368680666372

namespace A220161

/-- `A001576(2^n)` -/
def P13931950368680666372.Spec : Prop :=
  ∀ n, P13931950368680666372.a n = A220161 n

end A220161

/-! ## A220161.P7720264765773177576

`A038184(2^n)`
-/

namespace A220161.P7720264765773177576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038184 (2 ^ n)

end

end A220161.P7720264765773177576

namespace A220161

/-- `A038184(2^n)` -/
def P7720264765773177576.Spec : Prop :=
  ∀ n, P7720264765773177576.a n = A220161 n

end A220161

/-!
# A220162: Smallest prime expressible as 2p + 3q (p, q primes) exactly in n ways.

The programs for A220162, there is no canonical definition to state claims against.
-/

/-! ## A220162.P12980468588716632452

`A161850(A340112(n+1)+A115319(n+1))`
-/

namespace A220162.P12980468588716632452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161850 (A340112 (n + 1) + A115319 (n + 1)).toNat

end

end A220162.P12980468588716632452

/-!
# A220163: Triangle read by rows: N_s(n,k) of spt-crank coefficients, n >= 1, k >= 0.

The programs for A220163, there is no canonical definition to state claims against.
-/

/-! ## A220163.P6626219118577101833

`A195011(comp[∑[n-1]])`
-/

namespace A220163.P6626219118577101833
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195011 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A220163.P6626219118577101833

/-! ## A220163.P2920979553157755062

`A297773(A322790(n+1))`
-/

namespace A220163.P2920979553157755062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297773 (A322790 (n + 1)).toNat

end

end A220163.P2920979553157755062

/-!
# A220164: Number of simple squared squares of order n up to symmetry.

The programs for A220164, there is no canonical definition to state claims against.
-/

/-! ## A220164.P2850399958422896630

`A006983(n+1)+A002962(n+1)`
-/

namespace A220164.P2850399958422896630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006983 (n + 1) + A002962 (n + 1)

end

end A220164.P2850399958422896630

/-! ## A220164.P15603879324736944830

`A002962(n+1)+A181735(n+1)-A181340(n+1)`
-/

namespace A220164.P15603879324736944830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002962 (n + 1) + (A181735 (n + 1) - A181340 (n + 1))

end

end A220164.P15603879324736944830

/-! ## A220164.P9832212529652530414

`A002962(n+1)+A217156(n+1)-A217155(n+1)`
-/

namespace A220164.P9832212529652530414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002962 (n + 1) + (A217156 (n + 1) - A217155 (n + 1))

end

end A220164.P9832212529652530414

/-! ## A220164.P2609229305886944194

`A002962(n+1)+A181735(n+1)+A057428(n)*A181340(n+1)`
-/

namespace A220164.P2609229305886944194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002962 (n + 1) + (A181735 (n + 1) + A057428 n * A181340 (n + 1))

end

end A220164.P2609229305886944194

/-! ## A220164.P6121207560256225072

`A002962(n+1)+A217156(n+1)+A057428(n)*A217155(n+1)`
-/

namespace A220164.P6121207560256225072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002962 (n + 1) + (A217156 (n + 1) + A057428 n * A217155 (n + 1))

end

end A220164.P6121207560256225072

/-!
# A220165: Number of nonsquare simple imperfect squared rectangles of order n up to symmetry.

The programs for A220165, there is no canonical definition to state claims against.
-/

/-! ## A220165.P17914495412333245427

`A002881(1+n)-A002962(n+1)`
-/

namespace A220165.P17914495412333245427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002881 (1 + n) - A002962 (n + 1)

end

end A220165.P17914495412333245427

/-! ## A220165.P12194886618321300649

`A002881(n+1)+A002962(n+1)*A057428(n)`
-/

namespace A220165.P12194886618321300649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002881 (n + 1) + A002962 (n + 1) * A057428 n

end

end A220165.P12194886618321300649

/-! ## A220165.P8754200407850608366

`A002881(n+1)-(A220164(n+1)-A006983(n+1))`
-/

namespace A220165.P8754200407850608366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002881 (n + 1) - (A220164 (n + 1) - A006983 (n + 1))

end

end A220165.P8754200407850608366

/-! ## A220165.P195292239438291372

`A002881(n+1)-(A220164(n+1)+1-A178688(n+1))`
-/

namespace A220165.P195292239438291372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002881 (n + 1) - (A220164 (n + 1) + (1 - A178688 (n + 1)))

end

end A220165.P195292239438291372

/-! ## A220165.P5233640538719814028

`A002881(n+1)-(A217155(n+1)+A220164(n+1)-A217156(n+1))`
-/

namespace A220165.P5233640538719814028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002881 (n + 1) - (A217155 (n + 1) + (A220164 (n + 1) - A217156 (n + 1)))

end

end A220165.P5233640538719814028

/-!
# A220166: Number of nonsquare simple squared rectangles of order n up to symmetry.

The programs for A220166, there is no canonical definition to state claims against.
-/

/-! ## A220166.P15022585625157163442

`A220165(1+n)+A219766(n+1)`
-/

namespace A220166.P15022585625157163442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220165 (1 + n) + A219766 (n + 1)

end

end A220166.P15022585625157163442

/-! ## A220166.P9403336009898543887

`A002881(n+1)+A219766(n+1)-A002962(n+1)`
-/

namespace A220166.P9403336009898543887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002881 (n + 1) + (A219766 (n + 1) - A002962 (n + 1))

end

end A220166.P9403336009898543887

/-! ## A220166.P5425070093904057077

`A002839(n+1)+A002881(n+1)-A220164(n+1)`
-/

namespace A220166.P5425070093904057077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002839 (n + 1) + (A002881 (n + 1) - A220164 (n + 1))

end

end A220166.P5425070093904057077

/-! ## A220166.P14703921451764255454

`A002839(n+1)+A220165(n+1)-A006983(n+1)`
-/

namespace A220166.P14703921451764255454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002839 (n + 1) + (A220165 (n + 1) - A006983 (n + 1))

end

end A220166.P14703921451764255454

/-! ## A220166.P3868019038651213853

`A220165(n+1)+A002839(n+1)+1-A178688(n+1)`
-/

namespace A220166.P3868019038651213853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220165 (n + 1) + (A002839 (n + 1) + (1 - A178688 (n + 1)))

end

end A220166.P3868019038651213853

/-!
# A220167: Number of simple squared rectangles of order n up to symmetry.

The programs for A220167, there is no canonical definition to state claims against.
-/

/-! ## A220167.P11294433364070683315

`∑[A061358(∑[A268804(n+1)])]`
-/

namespace A220167.P11294433364070683315
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268804 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061358 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220167.P11294433364070683315

/-!
# A220168: Numbers k that divide Fibonacci(k+2).

The programs for A220168, there is no canonical definition to state claims against.
-/

/-! ## A220168.P9907853231216366881

`eq[n, gcd(n, A000045(n+2))]`
-/

namespace A220168.P9907853231216366881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A000045 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A220168.P9907853231216366881

/-!
# A220169: Numbers k for which phi(k^2) = phi(k-1) * phi(k+1).

The programs for A220169, there is no canonical definition to state claims against.
-/

/-! ## A220169.P12541925444658547606

`A256510(n+1)-1`
-/

namespace A220169.P12541925444658547606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256510 (n + 1) - 1

end

end A220169.P12541925444658547606

/-! ## A220169.P10996626781261171353

`xor(1, A256510(Δ[n²]-n))`
-/

namespace A220169.P10996626781261171353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A256510 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat)

end

end A220169.P10996626781261171353

/-! ## A220169.P13653495941367360010

`record[A256510(A328399(n))-1]`
-/

namespace A220169.P13653495941367360010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256510 (A328399 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220169.P13653495941367360010

/-! ## A220169.P5924048953867703877

`A000010(A256510(n+1))`
-/

namespace A220169.P5924048953867703877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A256510 (n + 1)).toNat

end

end A220169.P5924048953867703877

/-! ## A220169.P15284341614722957495

`∩[A006093(n+1), A299535(n+1)]`
-/

namespace A220169.P15284341614722957495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299535 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220169.P15284341614722957495

/-!
# A220171: An ordered subset of primitive values of x^2 + x*y + y^2 where at least two ordered pairs (x1,y1) and (x2,y2) with x1 != x2, y1 != y2 and gcd(x1,y1) = gcd(x2,y2) = 1 yield identical primitive values.

The programs for A220171, there is no canonical definition to state claims against.
-/

/-! ## A220171.P6911244781937940700

`lt[2, A000086(A028310(n))]`
-/

namespace A220171.P6911244781937940700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000086 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A220171.P6911244781937940700

/-! ## A220171.P6386540760836996409

`eq[4, A092575(A008574(n))]`
-/

namespace A220171.P6386540760836996409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092575 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A220171.P6386540760836996409

/-! ## A220171.P6691040465906477398

`eq[4, A000086(A257088(n))]`
-/

namespace A220171.P6691040465906477398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000086 (A257088 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A220171.P6691040465906477398

/-! ## A220171.P9662485314067994515

`A004442(lt[2, A000086(n+1)])`
-/

namespace A220171.P9662485314067994515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000086 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A220171.P9662485314067994515

/-! ## A220171.P3601443377231811835

`A011760(eq[4, A000086(n+1)])`
-/

namespace A220171.P3601443377231811835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000086 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011760 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A220171.P3601443377231811835

/-!
# A220172: Sum of neighbor maps: number of n X 1 binary arrays indicating the locations of corresponding elements equal to the sum mod 3 of their horizontal, vertical and antidiagonal neighbors in a random 0..2 n X 1 array.

The programs for A220172, the canonical program `A220172.P16616725166183935297` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220172 has offset 1).

The definition of A220172 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 331 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220172.P16616725166183935297

`ogf((2-2x+4x^2-8x^3+8x^6)/(1-2x-4x^3+8x^4+4x^6-8x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220172

/-- `ogf((2-2x+4x^2-8x^3+8x^6)/(1-2x-4x^3+8x^4+4x^6-8x^7))` -/
def P16616725166183935297.Spec : Prop :=
  ∀ n, P16616725166183935297.a n = A220172 (n + 1)

theorem P16616725166183935297.correct : P16616725166183935297.Spec := by
  intro n
  simp only [A220172, Nat.add_sub_cancel]

end A220172

/-! ## A220172.P17944147651216432536

`A221072(∑[n]+1)`
-/

namespace A220172.P17944147651216432536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221072 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220172.P17944147651216432536

namespace A220172

/-- `A221072(∑[n]+1)` -/
def P17944147651216432536.Spec : Prop :=
  ∀ n, P17944147651216432536.a n = A220172 (n + 1)

end A220172

/-! ## A220172.P9715500467038767982

`A222386(∑[n]+1)`
-/

namespace A220172.P9715500467038767982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222386 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220172.P9715500467038767982

namespace A220172

/-- `A222386(∑[n]+1)` -/
def P9715500467038767982.Spec : Prop :=
  ∀ n, P9715500467038767982.a n = A220172 (n + 1)

end A220172

/-! ## A220172.P5585341096308355215

`A222935(∑[n]+1)`
-/

namespace A220172.P5585341096308355215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222935 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220172.P5585341096308355215

namespace A220172

/-- `A222935(∑[n]+1)` -/
def P5585341096308355215.Spec : Prop :=
  ∀ n, P5585341096308355215.a n = A220172 (n + 1)

end A220172

/-! ## A220172.P2759152577279721554

`A220177(∑[n]+1)`
-/

namespace A220172.P2759152577279721554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220177 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220172.P2759152577279721554

namespace A220172

/-- `A220177(∑[n]+1)` -/
def P2759152577279721554.Spec : Prop :=
  ∀ n, P2759152577279721554.a n = A220172 (n + 1)

end A220172

/-!
# A220173: Sum of neighbor maps: number of nX2 binary arrays indicating the locations of corresponding elements equal to the sum mod 3 of their horizontal, vertical and antidiagonal neighbors in a random 0..2 nX2 array.

The programs for A220173, there is no canonical definition to state claims against.
-/

/-! ## A220173.P15670082797359886922

`A220177(∑[n+1]+2)`
-/

namespace A220173.P15670082797359886922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220177 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A220173.P15670082797359886922

/-! ## A220173.P18445934789130116845

`record[A010054(n)*A220177(n+2)]`
-/

namespace A220173.P18445934789130116845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A220177 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220173.P18445934789130116845

/-! ## A220173.P3018726011344239686

`record[A220177(n+1)/A036073(n)]`
-/

namespace A220173.P3018726011344239686
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220177 (n + 1) : ℚ) / (A036073 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220173.P3018726011344239686

/-! ## A220173.P4741413625427624469

`record[A220177(n+3)/A126791(n)]`
-/

namespace A220173.P4741413625427624469
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220177 (n + 3) : ℚ) / (A126791 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220173.P4741413625427624469

/-! ## A220173.P4151085001726219885

`record[root(A220177(n+1), A156366(n))]`
-/

namespace A220173.P4151085001726219885
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A220177 (n + 1) : ℝ) ^ (1 / (A156366 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220173.P4151085001726219885

/-!
# A220174: Sum of neighbor maps: number of nX3 binary arrays indicating the locations of corresponding elements equal to the sum mod 3 of their horizontal, vertical and antidiagonal neighbors in a random 0..2 nX3 array.

The programs for A220174, there is no canonical definition to state claims against.
-/

/-! ## A220174.P6422043691315666280

`A220177(∑[n+2]+4)`
-/

namespace A220174.P6422043691315666280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220177 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220174.P6422043691315666280

/-! ## A220174.P17015522839560733937

`record[A220177(n+4)/A286781(n)]`
-/

namespace A220174.P17015522839560733937
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220177 (n + 4) : ℚ) / (A286781 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220174.P17015522839560733937

/-! ## A220174.P5111715301532543819

`record[root(A220177(n+4), A126791(n))]`
-/

namespace A220174.P5111715301532543819
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A220177 (n + 4) : ℝ) ^ (1 / (A126791 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220174.P5111715301532543819

/-!
# A220175: Sum of neighbor maps: number of nX4 binary arrays indicating the locations of corresponding elements equal to the sum mod 3 of their horizontal, vertical and antidiagonal neighbors in a random 0..2 nX4 array.

The programs for A220175, there is no canonical definition to state claims against.
-/

/-! ## A220175.P12589804129895621597

`16^∑[and(8, n)!]`
-/

namespace A220175.P12589804129895621597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.land 8 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16 ^ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220175.P12589804129895621597

/-! ## A220175.P3576815086989942522

`∑{e}[5^(n+1), (4^#)²]`
-/

namespace A220175.P3576815086989942522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), (4 ^ Nat.factorization (f1 n) p) ^ 2

end

end A220175.P3576815086989942522

/-! ## A220175.P12754215301139201520

`∏{e}[5^(n+1), (4^#)²]`
-/

namespace A220175.P12754215301139201520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (4 ^ Nat.factorization (f1 n) p) ^ 2

end

end A220175.P12754215301139201520

/-! ## A220175.P11663375469045402999

`∑{#}[2^(n+2), 2^(n+2)*C(n, #)]²`
-/

namespace A220175.P11663375469045402999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), 2 ^ (n + 2) * Nat.choose n k) ^ 2

end

end A220175.P11663375469045402999

/-!
# A220176: Sum of neighbor maps: number of nX5 binary arrays indicating the locations of corresponding elements equal to the sum mod 3 of their horizontal, vertical and antidiagonal neighbors in a random 0..2 nX5 array.

The programs for A220176, there is no canonical definition to state claims against.
-/

/-! ## A220176.P6125339317183270879

`A220177(A374005(n+1))`
-/

namespace A220176.P6125339317183270879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220177 (A374005 (n + 1)).toNat

end

end A220176.P6125339317183270879

/-!
# A220177: T(n,k)=Sum of neighbor maps: number of nXk binary arrays indicating the locations of corresponding elements equal to the sum mod 3 of their horizontal, vertical and antidiagonal neighbors in a random 0..2 nXk array.

The programs for A220177, there is no canonical definition to state claims against.
-/

/-! ## A220177.P2331869078266629041

`A220254(n+1)+A255477(3*n+1)%A220254(n+1)`
-/

namespace A220177.P2331869078266629041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220254 (n + 1) + Int.tmod (A255477 (3 * n + 1)) (A220254 (n + 1))

end

end A220177.P2331869078266629041

/-!
# A220178: Triangle where the g.f. for row n equals d^n/dx^n (1+x+x^2)^n / n! for n>=0, as read by rows.

The programs for A220178, the canonical program `A220178.P11707166294473283135` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220178 has offset 0).

The definition of A220178 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5151 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220178.P11707166294473283135

`A046899(n)*A094531(n)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A220178

/-- `A046899(n)*A094531(n)` -/
def P11707166294473283135.Spec : Prop :=
  ∀ n, P11707166294473283135.a n = A220178 n

theorem P11707166294473283135.correct : P11707166294473283135.Spec := by
  intro n
  simp only [A220178]

end A220178

/-! ## A220178.P15386565259119927981

`A046899(n)*A111808(A038722(n+1))`
-/

namespace A220178.P15386565259119927981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046899 n * A111808 (A038722 (n + 1)).toNat

end

end A220178.P15386565259119927981

namespace A220178

/-- `A046899(n)*A111808(A038722(n+1))` -/
def P15386565259119927981.Spec : Prop :=
  ∀ n, P15386565259119927981.a n = A220178 n

end A220178

/-! ## A220178.P14558628828167757281

`A046899(n)*A111808(A061579(n)+1)`
-/

namespace A220178.P14558628828167757281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046899 n * A111808 (A061579 n + 1).toNat

end

end A220178.P14558628828167757281

namespace A220178

/-- `A046899(n)*A111808(A061579(n)+1)` -/
def P14558628828167757281.Spec : Prop :=
  ∀ n, P14558628828167757281.a n = A220178 n

end A220178

/-! ## A220178.P9538003311973490760

`A027907(A061885(n))*A046899(n)`
-/

namespace A220178.P9538003311973490760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027907 (A061885 n).toNat * A046899 n

end

end A220178.P9538003311973490760

namespace A220178

/-- `A027907(A061885(n))*A046899(n)` -/
def P9538003311973490760.Spec : Prop :=
  ∀ n, P9538003311973490760.a n = A220178 n

end A220178

/-! ## A220178.P3966463663463780897

`A027907(eq[1, A118175(n)])*A046899(n)`
-/

namespace A220178.P3966463663463780897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118175 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027907 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) * A046899 n

end

end A220178.P3966463663463780897

namespace A220178

/-- `A027907(eq[1, A118175(n)])*A046899(n)` -/
def P3966463663463780897.Spec : Prop :=
  ∀ n, P3966463663463780897.a n = A220178 n

end A220178

/-! ## A220178.P5662844736476677788

`A027907(A004201(n+1)-1)*A046899(n)`
-/

namespace A220178.P5662844736476677788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027907 (A004201 (n + 1) - 1).toNat * A046899 n

end

end A220178.P5662844736476677788

namespace A220178

/-- `A027907(A004201(n+1)-1)*A046899(n)` -/
def P5662844736476677788.Spec : Prop :=
  ∀ n, P5662844736476677788.a n = A220178 n

end A220178

/-! ## A220178.P8182248147536246068

`A007318(A245300(n))*A094531(n)`
-/

namespace A220178.P8182248147536246068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A245300 n).toNat * A094531 n

end

end A220178.P8182248147536246068

namespace A220178

/-- `A007318(A245300(n))*A094531(n)` -/
def P8182248147536246068.Spec : Prop :=
  ∀ n, P8182248147536246068.a n = A220178 n

end A220178

/-!
# A220179: E.g.f.: Sum_{n>=1} (1 - exp(-n^2*x))^n / n.

The programs for A220179, there is no canonical definition to state claims against.
-/

/-! ## A220179.P1149339528845685774

`A136126(A064226(n))`
-/

namespace A220179.P1149339528845685774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136126 (A064226 n).toNat

end

end A220179.P1149339528845685774

/-!
# A220180: E.g.f.: exp( Sum_{n>=1} (n+1)^(n-1) * x^n / n ).

The programs for A220180, there is no canonical definition to state claims against.
-/

/-! ## A220180.P16919145671051497927

`A218656(∑[n]^n)`
-/

namespace A220180.P16919145671051497927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218656 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ n)

end

end A220180.P16919145671051497927

/-!
# A220181: E.g.f.: Sum_{n>=0} (1 - exp(-n*x))^n.

The programs for A220181, there is no canonical definition to state claims against.
-/

/-! ## A220181.P5458994855965405871

`A136126(2*n²+1)`
-/

namespace A220181.P5458994855965405871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136126 (2 * n ^ 2 + 1)

end

end A220181.P5458994855965405871

/-! ## A220181.P5675109849800373456

`ceil(A048163(n+1)/2)`
-/

namespace A220181.P5675109849800373456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A048163 (n + 1) : ℚ) / 2⌉

end

end A220181.P5675109849800373456

/-! ## A220181.P7703003528500026128

`floor((1+A306267(2*n))/2)`
-/

namespace A220181.P7703003528500026128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + A306267 (2 * n) : ℚ) / 2⌋

end

end A220181.P7703003528500026128

/-! ## A220181.P13811803144987310107

`A048163(A028310(n)+1)/2`
-/

namespace A220181.P13811803144987310107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048163 (A028310 n + 1).toNat : ℚ) / 2

end

end A220181.P13811803144987310107

/-! ## A220181.P12923013832528816884

`A266695(2*A028310(n))/2`
-/

namespace A220181.P12923013832528816884
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266695 (2 * A028310 n).toNat : ℚ) / 2

end

end A220181.P12923013832528816884

/-!
# A220182: Number of changes of parity in the Collatz trajectory of n.

The programs for A220182, there is no canonical definition to state claims against.
-/

/-! ## A220182.P7588227687458817915

`2*A006667(n+1)+1-(n+1)%2`
-/

namespace A220182.P7588227687458817915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006667 (n + 1) + 1 - (((n + 1) % 2 : ℕ) : ℤ)

end

end A220182.P7588227687458817915

/-! ## A220182.P3734594313812426961

`2*A006667(n+1)+n%2`
-/

namespace A220182.P3734594313812426961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006667 (n + 1) + ((n % 2 : ℕ) : ℤ)

end

end A220182.P3734594313812426961

/-! ## A220182.P14427937532918550475

`A286380(n+1)+A006667(n+1)`
-/

namespace A220182.P14427937532918550475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286380 (n + 1) + A006667 (n + 1)

end

end A220182.P14427937532918550475

/-! ## A220182.P18068500075019907574

`A000035(n)+2*A006667(n+1)`
-/

namespace A220182.P18068500075019907574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n + 2 * A006667 (n + 1)

end

end A220182.P18068500075019907574

/-! ## A220182.P17060201437029836351

`2*A286380(n+1)-A000035(n)`
-/

namespace A220182.P17060201437029836351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A286380 (n + 1) - A000035 n

end

end A220182.P17060201437029836351

/-! ## A220182.P14242551955121572329

`char[A005408(n)]+2*A006667(n+1)`
-/

namespace A220182.P14242551955121572329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + 2 * A006667 (n + 1)

end

end A220182.P14242551955121572329

/-! ## A220182.P1720421030287765172

`A078719(n+1)+A286380(n+1)-1`
-/

namespace A220182.P1720421030287765172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078719 (n + 1) + (A286380 (n + 1) - 1)

end

end A220182.P1720421030287765172

/-! ## A220182.P9571657332797266718

`A286380(A000265(n+1))+A286380(n+1)`
-/

namespace A220182.P9571657332797266718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286380 (A000265 (n + 1)).toNat + A286380 (n + 1)

end

end A220182.P9571657332797266718

/-! ## A220182.P101143691662024438

`A006667(n+1)+A213209(n+1)+A213181(n+1)`
-/

namespace A220182.P101143691662024438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006667 (n + 1) + (A213209 (n + 1) + A213181 (n + 1))

end

end A220182.P101143691662024438

/-! ## A220182.P17916828801331424598

`A059841(n+1)+2*A006667(n+1)`
-/

namespace A220182.P17916828801331424598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (n + 1) + 2 * A006667 (n + 1)

end

end A220182.P17916828801331424598

/-! ## A220182.P16801549052592452987

`2*A078719(n+1)-A000034(n+1)`
-/

namespace A220182.P16801549052592452987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A078719 (n + 1) - A000034 (n + 1)

end

end A220182.P16801549052592452987

/-! ## A220182.P8781280911569170146

`A076182(A092892(n))+2*A006667(n+1)`
-/

namespace A220182.P8781280911569170146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076182 (A092892 n).toNat + 2 * A006667 (n + 1)

end

end A220182.P8781280911569170146

/-!
# A220183: Triangle read by rows: T(n,k) is the number of permutations of {1,2,...,n} having k triple descents (n>=0,0<=k<=n-3). We say that i is a triple descent of a permutation p if p(i) > p(i+1) > p(i+2) > p(i+3).

The programs for A220183, there is no canonical definition to state claims against.
-/

/-! ## A220183.P12418668763103304409

`A342840(n)+A299214(n!)`
-/

namespace A220183.P12418668763103304409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342840 n + A299214 (Nat.factorial n)

end

end A220183.P12418668763103304409

/-! ## A220183.P13383416080959688541

`or(A139352(n!*∑[1/n!]), A350273(n))`
-/

namespace A220183.P13383416080959688541
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (Nat.factorial n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A139352 (SequenceMachineLib.roundAway ((Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j))).toNat) (A350273 n)

end

end A220183.P13383416080959688541

/-! ## A220183.P11171961961713200798

`or(A139352(n!*∑[1/n!]), A350274(n))`
-/

namespace A220183.P11171961961713200798
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (Nat.factorial n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A139352 (SequenceMachineLib.roundAway ((Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j))).toNat) (A350274 n)

end

end A220183.P11171961961713200798

/-!
# A220185: Numbers n such that n^2 + n(n+1) is an oblong number (A002378).

The programs for A220185, the canonical program `A220185.P16979615577951138036` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220185 has offset 1).

The definition of A220185 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220185.P2438317594066134336

`ogf((10x-2x^2)/(1-35x+35x^2-x^3))`
-/

namespace A220185.P2438317594066134336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, -2] [1, -35, 35, -1] n

end

end A220185.P2438317594066134336

namespace A220185

/-- `ogf((10x-2x^2)/(1-35x+35x^2-x^3))` -/
def P2438317594066134336.Spec : Prop :=
  ∀ n, P2438317594066134336.a n = A220185 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2438317594066134336.correct : P2438317594066134336.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220185, Nat.add_sub_cancel, A220185.P2438317594066134336.a, A220185.P16979615577951138036.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A220185

/-! ## A220185.P16979615577951138036

`35*(a(n-1)-a(n-2))+a(n-3)` with `a(0)=0, a(1)=10, a(2)=348`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220185

/-- `35*(a(n-1)-a(n-2))+a(n-3)` -/
def P16979615577951138036.Spec : Prop :=
  ∀ n, P16979615577951138036.a n = A220185 (n + 1)

theorem P16979615577951138036.correct : P16979615577951138036.Spec := by
  intro n
  simp only [A220185, Nat.add_sub_cancel]

end A220185

/-! ## A220185.P17086329663201185019

`A251867(n+1)-A001542(n)²`
-/

namespace A220185.P17086329663201185019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251867 (n + 1) - A001542 n ^ 2

end

end A220185.P17086329663201185019

namespace A220185

/-- `A251867(n+1)-A001542(n)²` -/
def P17086329663201185019.Spec : Prop :=
  ∀ n, P17086329663201185019.a n = A220185 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17086329663201185019.correct : P17086329663201185019.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220185] [A220185.P17086329663201185019.a, A220185.P16979615577951138036.a] [A001542, A001542.P12377176778292333708.a, A251867, A251867.P16106857954171248714.a]

end A220185

/-! ## A220185.P6566227599669474944

`A114620(2*n)`
-/

namespace A220185.P6566227599669474944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114620 (2 * n)

end

end A220185.P6566227599669474944

namespace A220185

/-- `A114620(2*n)` -/
def P6566227599669474944.Spec : Prop :=
  ∀ n, P6566227599669474944.a n = A220185 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6566227599669474944.correct : P6566227599669474944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220185] [A220185.P6566227599669474944.a, A220185.P16979615577951138036.a] [A114620, A114620.P13997147457107866865.a, A000129, A000129.P3563729298025900801.a]

end A220185

/-! ## A220185.P6480311493980996125

`2*A084158(2*n)`
-/

namespace A220185.P6480311493980996125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A084158 (2 * n)

end

end A220185.P6480311493980996125

namespace A220185

/-- `2*A084158(2*n)` -/
def P6480311493980996125.Spec : Prop :=
  ∀ n, P6480311493980996125.a n = A220185 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6480311493980996125.correct : P6480311493980996125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220185] [A220185.P6480311493980996125.a, A220185.P16979615577951138036.a] [A084158, A084158.P3989063176071994718.a]

end A220185

/-! ## A220185.P16282879984848508723

`A001652(2*n)/2`
-/

namespace A220185.P16282879984848508723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001652 (2 * n) : ℚ) / 2

end

end A220185.P16282879984848508723

namespace A220185

/-- `A001652(2*n)/2` -/
def P16282879984848508723.Spec : Prop :=
  ∀ n, P16282879984848508723.a n = (A220185 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16282879984848508723.correct : P16282879984848508723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220185] [A220185.P16282879984848508723.a, A220185.P16979615577951138036.a] [A001652, A001652.P6132989287930925608.a]

end A220185

/-! ## A220185.P16624813895739806992

`A046729(2*n)/2`
-/

namespace A220185.P16624813895739806992
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046729 (2 * n) : ℚ) / 2

end

end A220185.P16624813895739806992

namespace A220185

/-- `A046729(2*n)/2` -/
def P16624813895739806992.Spec : Prop :=
  ∀ n, P16624813895739806992.a n = (A220185 (n + 1) : ℚ)

end A220185

/-! ## A220185.P5229129659219569746

`floor(A046090(2*n)/2)`
-/

namespace A220185.P5229129659219569746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A046090 (2 * n) : ℚ) / 2⌋

end

end A220185.P5229129659219569746

namespace A220185

/-- `floor(A046090(2*n)/2)` -/
def P5229129659219569746.Spec : Prop :=
  ∀ n, P5229129659219569746.a n = A220185 (n + 1)

end A220185

/-! ## A220185.P13853825172695923821

`floor(A084159(2*n)/2)`
-/

namespace A220185.P13853825172695923821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A084159 (2 * n) : ℚ) / 2⌋

end

end A220185.P13853825172695923821

namespace A220185

/-- `floor(A084159(2*n)/2)` -/
def P13853825172695923821.Spec : Prop :=
  ∀ n, P13853825172695923821.a n = A220185 (n + 1)

end A220185

/-! ## A220185.P10396554732238278407

`floor(A002315(2*n)/4)`
-/

namespace A220185.P10396554732238278407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002315 (2 * n) : ℚ) / 4⌋

end

end A220185.P10396554732238278407

namespace A220185

/-- `floor(A002315(2*n)/4)` -/
def P10396554732238278407.Spec : Prop :=
  ∀ n, P10396554732238278407.a n = A220185 (n + 1)

end A220185

/-!
# A220186: Numbers n >= 0 such that n^2 + n*(n+1)/2 is a square.

The programs for A220186, the canonical program `A220186.P18380314458229327017` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220186 has offset 1).

The definition of A220186 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220186.P10387830359394378525

`ogf((8x+8x^2)/(1-99x+99x^2-x^3))`
-/

namespace A220186.P10387830359394378525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, 8] [1, -99, 99, -1] n

end

end A220186.P10387830359394378525

namespace A220186

/-- `ogf((8x+8x^2)/(1-99x+99x^2-x^3))` -/
def P10387830359394378525.Spec : Prop :=
  ∀ n, P10387830359394378525.a n = A220186 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10387830359394378525.correct : P10387830359394378525.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220186, Nat.add_sub_cancel, A220186.P10387830359394378525.a, A220186.P18380314458229327017.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A220186

/-! ## A220186.P9265729930093603888

`floor(1/12*(49+20*sqrt(6))^n)`
-/

namespace A220186.P9265729930093603888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((1 : ℚ) / 12 : ℝ) * (49 + 20 * Real.sqrt (6 : ℝ)) ^ n⌋

end

end A220186.P9265729930093603888

namespace A220186

/-- `floor(1/12*(49+20*sqrt(6))^n)` -/
def P9265729930093603888.Spec : Prop :=
  ∀ n, P9265729930093603888.a n = A220186 (n + 1)

end A220186

/-! ## A220186.P18380314458229327017

`99*a(n-1)-99*a(n-2)+a(n-3)` with `a(0)=0, a(1)=8, a(2)=800`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220186

/-- `99*a(n-1)-99*a(n-2)+a(n-3)` -/
def P18380314458229327017.Spec : Prop :=
  ∀ n, P18380314458229327017.a n = A220186 (n + 1)

theorem P18380314458229327017.correct : P18380314458229327017.Spec := by
  intro n
  simp only [A220186, Nat.add_sub_cancel]

end A220186

/-! ## A220186.P17376532559751363220

`A098308(2*n)`
-/

namespace A220186.P17376532559751363220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098308 (2 * n)

end

end A220186.P17376532559751363220

namespace A220186

/-- `A098308(2*n)` -/
def P17376532559751363220.Spec : Prop :=
  ∀ n, P17376532559751363220.a n = A220186 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17376532559751363220.correct : P17376532559751363220.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220186] [A220186.P17376532559751363220.a, A220186.P18380314458229327017.a] [A098308, A098308.P813780107730414017.a]

end A220186

/-! ## A220186.P15119007254790850905

`8*A108741(n)`
-/

namespace A220186.P15119007254790850905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A108741 n

end

end A220186.P15119007254790850905

namespace A220186

/-- `8*A108741(n)` -/
def P15119007254790850905.Spec : Prop :=
  ∀ n, P15119007254790850905.a n = A220186 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15119007254790850905.correct : P15119007254790850905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220186] [A220186.P15119007254790850905.a, A220186.P18380314458229327017.a] [A108741, A108741.P11066247329875612269.a]

end A220186

/-! ## A220186.P347135518029598497

`A173115(n)/3`
-/

namespace A220186.P347135518029598497
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173115 n : ℚ) / 3

end

end A220186.P347135518029598497

namespace A220186

/-- `A173115(n)/3` -/
def P347135518029598497.Spec : Prop :=
  ∀ n, P347135518029598497.a n = (A220186 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P347135518029598497.correct : P347135518029598497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220186] [A220186.P347135518029598497.a, A220186.P18380314458229327017.a] [A173115, A173115.P15177088250404863837.a, A132596, A132596.P16382786537045356623.a]

end A220186

/-! ## A220186.P17070122629557922771

`2*A001078(n)²`
-/

namespace A220186.P17070122629557922771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001078 n ^ 2

end

end A220186.P17070122629557922771

namespace A220186

/-- `2*A001078(n)²` -/
def P17070122629557922771.Spec : Prop :=
  ∀ n, P17070122629557922771.a n = A220186 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17070122629557922771.correct : P17070122629557922771.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220186] [A220186.P17070122629557922771.a, A220186.P18380314458229327017.a] [A001078, A001078.P5768478573712416427.a]

end A220186

/-! ## A220186.P9061468479935353613

`A122652(n)²/2`
-/

namespace A220186.P9061468479935353613
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122652 n ^ 2 : ℚ) / 2

end

end A220186.P9061468479935353613

namespace A220186

/-- `A122652(n)²/2` -/
def P9061468479935353613.Spec : Prop :=
  ∀ n, P9061468479935353613.a n = (A220186 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9061468479935353613.correct : P9061468479935353613.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220186] [A220186.P9061468479935353613.a, A220186.P18380314458229327017.a] [A122652, A122652.P586422497315091442.a]

end A220186

/-! ## A220186.P8459310081419479826

`8*A004189(n)²`
-/

namespace A220186.P8459310081419479826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A004189 n ^ 2

end

end A220186.P8459310081419479826

namespace A220186

/-- `8*A004189(n)²` -/
def P8459310081419479826.Spec : Prop :=
  ∀ n, P8459310081419479826.a n = A220186 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8459310081419479826.correct : P8459310081419479826.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220186] [A220186.P8459310081419479826.a, A220186.P18380314458229327017.a] [A004189, A004189.P15540389601031025057.a]

end A220186

/-! ## A220186.P6487824136125189164

`A132596(2*n)/3`
-/

namespace A220186.P6487824136125189164
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132596 (2 * n) : ℚ) / 3

end

end A220186.P6487824136125189164

namespace A220186

/-- `A132596(2*n)/3` -/
def P6487824136125189164.Spec : Prop :=
  ∀ n, P6487824136125189164.a n = (A220186 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6487824136125189164.correct : P6487824136125189164.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220186] [A220186.P6487824136125189164.a, A220186.P18380314458229327017.a] [A132596, A132596.P16382786537045356623.a]

end A220186

/-!
# A220188: Number of representations of n-th prime as 2p + 3q (p, q primes not necessarily distinct).

The programs for A220188, there is no canonical definition to state claims against.
-/

/-! ## A220188.P9767845684615838793

`A001221(A350191(n+1))-char[4]`
-/

namespace A220188.P9767845684615838793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A350191 (n + 1)).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A220188.P9767845684615838793

/-! ## A220188.P2703145745944283087

`A116374(3*n+5)%A069169(A139398(n))`
-/

namespace A220188.P2703145745944283087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A116374 (3 * n + 5)) (A069169 (A139398 n).toNat)

end

end A220188.P2703145745944283087

/-! ## A220188.P1073705114865922737

`A065718(A386382(n+1)%A393176(3*(n+2)))`
-/

namespace A220188.P1073705114865922737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065718 (Int.tmod (A386382 (n + 1)) (A393176 (3 * (n + 2)))).toNat

end

end A220188.P1073705114865922737

/-!
# A220191: Majority value maps: number of n X 2 binary arrays indicating the locations of corresponding elements equal to at least half of their king-move neighbors in a random 0..2 n X 2 array.

The programs for A220191, the canonical program `A220191.P1975712531078129876` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220191 has offset 1).

The definition of A220191 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 186 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220191.P1975712531078129876

`ogf((2+2x+9x^2+10x^3+19x^4-5x^5-2x^6-14x^7-4x^8-4x^9)/(1-2x-2x^2-8x^3-2x^4-16x^5-2x^6-6x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220191

/-- `ogf((2+2x+9x^2+10x^3+19x^4-5x^5-2x^6-14x^7-4x^8-4x^9)/(1-2x-2x^2-8x^3-2x^4-16x^5-2x^6-6x^7))` -/
def P1975712531078129876.Spec : Prop :=
  ∀ n, P1975712531078129876.a n = A220191 (n + 1)

theorem P1975712531078129876.correct : P1975712531078129876.Spec := by
  intro n
  simp only [A220191, Nat.add_sub_cancel]

end A220191

/-! ## A220191.P11827537083680739996

`A220194(∑[n+1]+2)`
-/

namespace A220191.P11827537083680739996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220194 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A220191.P11827537083680739996

namespace A220191

/-- `A220194(∑[n+1]+2)` -/
def P11827537083680739996.Spec : Prop :=
  ∀ n, P11827537083680739996.a n = A220191 (n + 1)

end A220191

/-! ## A220191.P10360255555760910068

`record[root(A220194(n+2), A303696(n))]`
-/

namespace A220191.P10360255555760910068
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A220194 (n + 2) : ℝ) ^ (1 / (A303696 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220191.P10360255555760910068

namespace A220191

/-- `record[root(A220194(n+2), A303696(n))]` -/
def P10360255555760910068.Spec : Prop :=
  ∀ n, P10360255555760910068.a n = (A220191 (n + 1) : ℝ)

end A220191

/-! ## A220191.P17074680660070985247

`record[A220194(A133263(val(n+1, 2)+1))]`
-/

namespace A220191.P17074680660070985247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220194 (A133263 (SequenceMachineLib.valuation (n + 1) 2 + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220191.P17074680660070985247

namespace A220191

/-- `record[A220194(A133263(val(n+1, 2)+1))]` -/
def P17074680660070985247.Spec : Prop :=
  ∀ n, P17074680660070985247.a n = A220191 (n + 1)

end A220191

/-! ## A220191.P15411395124400488645

`record[A220194(n+3)/A058876(n+2)]`
-/

namespace A220191.P15411395124400488645
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220194 (n + 3) : ℚ) / (A058876 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220191.P15411395124400488645

namespace A220191

/-- `record[A220194(n+3)/A058876(n+2)]` -/
def P15411395124400488645.Spec : Prop :=
  ∀ n, P15411395124400488645.a n = (A220191 (n + 1) : ℚ)

end A220191

/-!
# A220192: Majority value maps: number of n X 3 binary arrays indicating the locations of corresponding elements equal to at least half of their king-move neighbors in a random 0..2 n X 3 array.

The programs for A220192, there is no canonical definition to state claims against.
-/

/-! ## A220192.P7777458257877381909

`A220194(∑[n+2]+4)`
-/

namespace A220192.P7777458257877381909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220194 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220192.P7777458257877381909

/-!
# A220193: Majority value maps: number of nX4 binary arrays indicating the locations of corresponding elements equal to at least half of their king-move neighbors in a random 0..2 nX4 array.

The programs for A220193, there is no canonical definition to state claims against.
-/

/-! ## A220193.P13971355141209013286

`A220194(A141214(n)+7)`
-/

namespace A220193.P13971355141209013286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220194 (A141214 n + 7).toNat

end

end A220193.P13971355141209013286

/-! ## A220193.P16729761561806835476

`A220194(A020752(n+1))`
-/

namespace A220193.P16729761561806835476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220194 (A020752 (n + 1)).toNat

end

end A220193.P16729761561806835476

/-!
# A220194: T(n,k)=Majority value maps: number of nXk binary arrays indicating the locations of corresponding elements equal to at least half of their king-move neighbors in a random 0..2 nXk array.

The programs for A220194, there is no canonical definition to state claims against.
-/

/-! ## A220194.P2849581207560048932

`A220358(A328617(n+1))`
-/

namespace A220194.P2849581207560048932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220358 (A328617 (n + 1)).toNat

end

end A220194.P2849581207560048932

/-! ## A220194.P13219638888387305713

`A302042(2*A220358(n+1))`
-/

namespace A220194.P13219638888387305713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302042 (2 * A220358 (n + 1)).toNat

end

end A220194.P13219638888387305713

/-! ## A220194.P6870422037870978291

`A220358(n+1)%A135926(n)`
-/

namespace A220194.P6870422037870978291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A220358 (n + 1)) (A135926 n)

end

end A220194.P6870422037870978291

/-! ## A220194.P17564748246003213214

`A220358(n+1)+A000007(A255494(n))`
-/

namespace A220194.P17564748246003213214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220358 (n + 1) + A000007 (A255494 n).toNat

end

end A220194.P17564748246003213214

/-!
# A220195: Sum of neighbor maps: log base 2 of the number of n X n binary arrays indicating the locations of corresponding elements equal to the sum mod 2 of their horizontal and vertical neighbors in a random 0..1 n X n array.

The programs for A220195, there is no canonical definition to state claims against.
-/

/-! ## A220195.P2951351039617670797

`(1+n)²-A159257(n+1)`
-/

namespace A220195.P2951351039617670797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ 2 : ℤ) - A159257 (n + 1)

end

end A220195.P2951351039617670797

/-! ## A220195.P5553651902103129885

`(n+1)²-log2(A075462(n+1))`
-/

namespace A220195.P5553651902103129885
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℝ) - Real.logb 2 (A075462 (n + 1) : ℝ)

end

end A220195.P5553651902103129885

/-! ## A220195.P12879764373037773285

`A005563(n)+1-A159257(n+1)`
-/

namespace A220195.P12879764373037773285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n + (1 - A159257 (n + 1))

end

end A220195.P12879764373037773285

/-! ## A220195.P2967429882477525543

`∑[A005408(n)]-val(A075462(n+1), 2)`
-/

namespace A220195.P2967429882477525543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (SequenceMachineLib.valuation (A075462 (n + 1)).toNat 2 : ℤ)

end

end A220195.P2967429882477525543

/-! ## A220195.P14823711033564223873

`A000027(n+1)²-val(A075462(n+1), 2)`
-/

namespace A220195.P14823711033564223873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) ^ 2 - (SequenceMachineLib.valuation (A075462 (n + 1)).toNat 2 : ℤ)

end

end A220195.P14823711033564223873

/-! ## A220195.P10144006458446007336

`(n+1)²-A005843(val(A075462(n+1), 4))`
-/

namespace A220195.P10144006458446007336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A005843 (SequenceMachineLib.valuation (A075462 (n + 1)).toNat 4)

end

end A220195.P10144006458446007336

/-! ## A220195.P10737855659027033557

`∑[A004442(2*n)]-val(A075462(n+1), 2)`
-/

namespace A220195.P10737855659027033557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (SequenceMachineLib.valuation (A075462 (n + 1)).toNat 2 : ℤ)

end

end A220195.P10737855659027033557

/-! ## A220195.P17252346411856705930

`∑[n+1]+A000217(n)-A159257(n+1)`
-/

namespace A220195.P17252346411856705930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A000217 n - A159257 (n + 1))

end

end A220195.P17252346411856705930

/-! ## A220195.P5037163217377199365

`(n+1)²-2*A001222(sqrt(A075462(n+1)))`
-/

namespace A220195.P5037163217377199365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - 2 * A001222 (SequenceMachineLib.roundAway (Real.sqrt (A075462 (n + 1) : ℝ))).toNat

end

end A220195.P5037163217377199365

/-!
# A220196: T(n,k) = Sum of neighbor maps: log base 2 of the number of n X k binary arrays indicating the locations of corresponding elements equal to the sum mod 2 of their horizontal and vertical neighbors in a random 0..1 n X k array.

The programs for A220196, there is no canonical definition to state claims against.
-/

/-! ## A220196.P14678295958098890124

`A199570(A208001(n+1))`
-/

namespace A220196.P14678295958098890124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199570 (A208001 (n + 1)).toNat

end

end A220196.P14678295958098890124

/-! ## A220196.P3808066067044748338

`A087117(11*A220805(n+1))`
-/

namespace A220196.P3808066067044748338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 (11 * A220805 (n + 1)).toNat

end

end A220196.P3808066067044748338

/-!
# A220197: Number of n X n arrays of the minimum value of corresponding elements and their horizontal, vertical or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 n X n array.

The programs for A220197, there is no canonical definition to state claims against.
-/

/-! ## A220197.P17426809941203448493

`A220204(∑[4*n]+1)`
-/

namespace A220197.P17426809941203448493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220204 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220197.P17426809941203448493

/-!
# A220198: Number of n X 2 arrays of the minimum value of corresponding elements and their horizontal, vertical or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 n X 2 array.

The programs for A220198, the canonical program `A220198.P17820515127782392986` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220198 has offset 1).

The definition of A220198 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220198.P17820515127782392986

`ogf((4-26x+92x^2-215x^3+350x^4-386x^5+277x^6-119x^7+29x^8-4x^9)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220198

/-- `ogf((4-26x+92x^2-215x^3+350x^4-386x^5+277x^6-119x^7+29x^8-4x^9)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P17820515127782392986.Spec : Prop :=
  ∀ n, P17820515127782392986.a n = A220198 (n + 1)

theorem P17820515127782392986.correct : P17820515127782392986.Spec := by
  intro n
  simp only [A220198, Nat.add_sub_cancel]

end A220198

/-! ## A220198.P12655422924238874167

`A220204(∑[2+n])`
-/

namespace A220198.P12655422924238874167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220204 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220198.P12655422924238874167

namespace A220198

/-- `A220204(∑[2+n])` -/
def P12655422924238874167.Spec : Prop :=
  ∀ n, P12655422924238874167.a n = A220198 (n + 1)

end A220198

/-! ## A220198.P8904891741084776461

`record[A220204(∑[A152271(n)])]`
-/

namespace A220198.P8904891741084776461
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220204 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220198.P8904891741084776461

namespace A220198

/-- `record[A220204(∑[A152271(n)])]` -/
def P8904891741084776461.Spec : Prop :=
  ∀ n, P8904891741084776461.a n = A220198 (n + 1)

end A220198

/-! ## A220198.P4295190725492876676

`record[A220204(A117142(n+1))]`
-/

namespace A220198.P4295190725492876676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220204 (A117142 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220198.P4295190725492876676

namespace A220198

/-- `record[A220204(A117142(n+1))]` -/
def P4295190725492876676.Spec : Prop :=
  ∀ n, P4295190725492876676.a n = A220198 (n + 1)

end A220198

/-! ## A220198.P15876465691098092909

`record[A220204(gcd(n, A238125(n)))]`
-/

namespace A220198.P15876465691098092909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220204 (Int.gcd (n : ℤ) (A238125 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220198.P15876465691098092909

namespace A220198

/-- `record[A220204(gcd(n, A238125(n)))]` -/
def P15876465691098092909.Spec : Prop :=
  ∀ n, P15876465691098092909.a n = A220198 (n + 1)

end A220198

/-!
# A220199: Number of nX3 arrays of the minimum value of corresponding elements and their horizontal, vertical or diagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 nX3 array.

The programs for A220199, there is no canonical definition to state claims against.
-/

/-! ## A220199.P17863796490672080818

`A220204(∑[n+3]+1)`
-/

namespace A220199.P17863796490672080818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220204 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220199.P17863796490672080818

