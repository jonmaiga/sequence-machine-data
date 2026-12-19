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
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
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
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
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
# A145600: a(n) is the number of walks from (0,0) to (0,1) that remain in the upper half-plane y >= 0 using (2*n - 1) unit steps either up (U), down (D), left (L) or right (R).

The programs for A145600, the canonical program `A145600.P14114066443938343505` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145600 has offset 1).

The definition of A145600 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145600.P12087506113430996232

`1/(n+1)*C(2*(n+1), n+2)*C(2*(n+1), n)`
-/

namespace A145600.P12087506113430996232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * (Nat.choose (2 * (n + 1)) (n + 2) : ℚ) * (Nat.choose (2 * (n + 1)) n : ℚ)

end

end A145600.P12087506113430996232

namespace A145600

/-- `1/(n+1)*C(2*(n+1), n+2)*C(2*(n+1), n)` -/
def P12087506113430996232.Spec : Prop :=
  ∀ n, P12087506113430996232.a n = (A145600 (n + 1) : ℚ)

end A145600

/-! ## A145600.P11577620050344042348

`C(2*(n+1), n+2)*C(2*(n+1), n)/(n+1)`
-/

namespace A145600.P11577620050344042348
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * (n + 1)) (n + 2) * Nat.choose (2 * (n + 1)) n : ℚ) / (n + 1 : ℚ)

end

end A145600.P11577620050344042348

namespace A145600

/-- `C(2*(n+1), n+2)*C(2*(n+1), n)/(n+1)` -/
def P11577620050344042348.Spec : Prop :=
  ∀ n, P11577620050344042348.a n = (A145600 (n + 1) : ℚ)

end A145600

/-! ## A145600.P14114066443938343505

`A135389(n)/(n+2)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A145600

/-- `A135389(n)/(n+2)` -/
def P14114066443938343505.Spec : Prop :=
  ∀ n, P14114066443938343505.a n = (A145600 (n + 1) : ℚ)

end A145600

/-! ## A145600.P5495648757812002845

`A268085(1+n)`
-/

namespace A145600.P5495648757812002845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268085 (1 + n)

end

end A145600.P5495648757812002845

namespace A145600

/-- `A268085(1+n)` -/
def P5495648757812002845.Spec : Prop :=
  ∀ n, P5495648757812002845.a n = A145600 (n + 1)

end A145600

/-! ## A145600.P4728848866949628125

`A005559(Δ[n²])`
-/

namespace A145600.P4728848866949628125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005559 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A145600.P4728848866949628125

namespace A145600

/-- `A005559(Δ[n²])` -/
def P4728848866949628125.Spec : Prop :=
  ∀ n, P4728848866949628125.a n = A145600 (n + 1)

end A145600

/-! ## A145600.P16653328653675140314

`∑[abs(Δ[A268085(n)])]`
-/

namespace A145600.P16653328653675140314
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268085 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145600.P16653328653675140314

namespace A145600

/-- `∑[abs(Δ[A268085(n)])]` -/
def P16653328653675140314.Spec : Prop :=
  ∀ n, P16653328653675140314.a n = A145600 (n + 1)

end A145600

/-! ## A145600.P17343678264325464345

`A267982(n+1)/4`
-/

namespace A145600.P17343678264325464345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267982 (n + 1) : ℚ) / 4

end

end A145600.P17343678264325464345

namespace A145600

/-- `A267982(n+1)/4` -/
def P17343678264325464345.Spec : Prop :=
  ∀ n, P17343678264325464345.a n = (A145600 (n + 1) : ℚ)

end A145600

/-! ## A145600.P4894630009934484654

`record[A268085(abs(1-n))]`
-/

namespace A145600.P4894630009934484654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268085 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145600.P4894630009934484654

namespace A145600

/-- `record[A268085(abs(1-n))]` -/
def P4894630009934484654.Spec : Prop :=
  ∀ n, P4894630009934484654.a n = A145600 (n + 1)

end A145600

/-! ## A145600.P12497364673170025568

`(n+1)*A001246(n+1)`
-/

namespace A145600.P12497364673170025568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A001246 (n + 1)

end

end A145600.P12497364673170025568

namespace A145600

/-- `(n+1)*A001246(n+1)` -/
def P12497364673170025568.Spec : Prop :=
  ∀ n, P12497364673170025568.a n = A145600 (n + 1)

end A145600

/-! ## A145600.P17368869960268833649

`(n+1)*A039598(∑[n])²`
-/

namespace A145600.P17368869960268833649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A039598 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A145600.P17368869960268833649

namespace A145600

/-- `(n+1)*A039598(∑[n])²` -/
def P17368869960268833649.Spec : Prop :=
  ∀ n, P17368869960268833649.a n = A145600 (n + 1)

end A145600

/-!
# A145601: a(n) is the number of walks from (0,0) to (0,2) that remain in the upper half-plane y >= 0 using 2*n unit steps either up (U), down (D), left (L) or right (R).

The programs for A145601, the canonical program `A145601.P10301756151199915796` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145601 has offset 1).

The definition of A145601 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145601.P10301756151199915796

`3/(2*(n+1)+1)*C(2*(n+1)+1, n+3)*C(2*(n+1)+1, n)`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145601

/-- `3/(2*(n+1)+1)*C(2*(n+1)+1, n+3)*C(2*(n+1)+1, n)` -/
def P10301756151199915796.Spec : Prop :=
  ∀ n, P10301756151199915796.a n = (A145601 (n + 1) : ℚ)

end A145601

/-! ## A145601.P15427145738381775679

`3*C(2*(n+1)+1, n+3)*C(2*(n+1)+1, n)/(2*(n+1)+1)`
-/

namespace A145601.P15427145738381775679
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * Nat.choose (2 * (n + 1) + 1) (n + 3) * Nat.choose (2 * (n + 1) + 1) n : ℚ) / (2 * (n + 1) + 1 : ℚ)

end

end A145601.P15427145738381775679

namespace A145601

/-- `3*C(2*(n+1)+1, n+3)*C(2*(n+1)+1, n)/(2*(n+1)+1)` -/
def P15427145738381775679.Spec : Prop :=
  ∀ n, P15427145738381775679.a n = (A145601 (n + 1) : ℚ)

end A145601

/-! ## A145601.P13077701118123730634

`A005560(2*(1+n))`
-/

namespace A145601.P13077701118123730634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005560 (2 * (1 + n))

end

end A145601.P13077701118123730634

namespace A145601

/-- `A005560(2*(1+n))` -/
def P13077701118123730634.Spec : Prop :=
  ∀ n, P13077701118123730634.a n = A145601 (n + 1)

end A145601

/-! ## A145601.P18421251117062249060

`A067802(∑[n+1]+1)`
-/

namespace A145601.P18421251117062249060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067802 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A145601.P18421251117062249060

namespace A145601

/-- `A067802(∑[n+1]+1)` -/
def P18421251117062249060.Spec : Prop :=
  ∀ n, P18421251117062249060.a n = A145601 (n + 1)

end A145601

/-! ## A145601.P8388686923858770909

`record[A005560(n+2)/A033999(n)]`
-/

namespace A145601.P8388686923858770909
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005560 (n + 2) : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145601.P8388686923858770909

namespace A145601

/-- `record[A005560(n+2)/A033999(n)]` -/
def P8388686923858770909.Spec : Prop :=
  ∀ n, P8388686923858770909.a n = (A145601 (n + 1) : ℚ)

end A145601

/-! ## A145601.P17196624706439565475

`A000245(n+1)*A002054(n+1)`
-/

namespace A145601.P17196624706439565475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 (n + 1) * A002054 (n + 1)

end

end A145601.P17196624706439565475

namespace A145601

/-- `A000245(n+1)*A002054(n+1)` -/
def P17196624706439565475.Spec : Prop :=
  ∀ n, P17196624706439565475.a n = A145601 (n + 1)

end A145601

/-! ## A145601.P12282882393508097041

`A002054(n+1)*A071724(n+1)`
-/

namespace A145601.P12282882393508097041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002054 (n + 1) * A071724 (n + 1)

end

end A145601.P12282882393508097041

namespace A145601

/-- `A002054(n+1)*A071724(n+1)` -/
def P12282882393508097041.Spec : Prop :=
  ∀ n, P12282882393508097041.a n = A145601 (n + 1)

end A145601

/-! ## A145601.P13031959900149931128

`Δ[A000108(n+1)]*A002054(n+1)`
-/

namespace A145601.P13031959900149931128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A002054 (n + 1)

end

end A145601.P13031959900149931128

namespace A145601

/-- `Δ[A000108(n+1)]*A002054(n+1)` -/
def P13031959900149931128.Spec : Prop :=
  ∀ n, P13031959900149931128.a n = A145601 (n + 1)

end A145601

/-! ## A145601.P724661617919473193

`(A162551(n+1)-A002054(n+1))*A002054(n+1)`
-/

namespace A145601.P724661617919473193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A162551 (n + 1) - A002054 (n + 1)) * A002054 (n + 1)

end

end A145601.P724661617919473193

namespace A145601

/-- `(A162551(n+1)-A002054(n+1))*A002054(n+1)` -/
def P724661617919473193.Spec : Prop :=
  ∀ n, P724661617919473193.a n = A145601 (n + 1)

end A145601

/-! ## A145601.P5540434574609383780

`A052174(A096376(n+1))`
-/

namespace A145601.P5540434574609383780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052174 (A096376 (n + 1)).toNat

end

end A145601.P5540434574609383780

namespace A145601

/-- `A052174(A096376(n+1))` -/
def P5540434574609383780.Spec : Prop :=
  ∀ n, P5540434574609383780.a n = A145601 (n + 1)

end A145601

/-!
# A145602: a(n) is the number of walks from (0,0) to (0,3) that remain in the upper half-plane y >= 0 using 2*n +1 unit steps either up (U), down (D), left (L) or right (R).

The programs for A145602, the canonical program `A145602.P7840400419011264682` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145602 has offset 1).

The definition of A145602 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145602.P7840400419011264682

`2/(n+2)*C(2*(n+1)+2, n+4)*C(2*(n+1)+2, n)`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145602

/-- `2/(n+2)*C(2*(n+1)+2, n+4)*C(2*(n+1)+2, n)` -/
def P7840400419011264682.Spec : Prop :=
  ∀ n, P7840400419011264682.a n = (A145602 (n + 1) : ℚ)

end A145602

/-! ## A145602.P8058614803632020052

`2*C(2*(n+1)+2, n+4)*C(2*(n+1)+2, n)/(n+2)`
-/

namespace A145602.P8058614803632020052
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (2 * (n + 1) + 2) (n + 4) * Nat.choose (2 * (n + 1) + 2) n : ℚ) / (n + 2 : ℚ)

end

end A145602.P8058614803632020052

namespace A145602

/-- `2*C(2*(n+1)+2, n+4)*C(2*(n+1)+2, n)/(n+2)` -/
def P8058614803632020052.Spec : Prop :=
  ∀ n, P8058614803632020052.a n = (A145602 (n + 1) : ℚ)

end A145602

/-! ## A145602.P13893429148717887731

`A005561(2*n+3)`
-/

namespace A145602.P13893429148717887731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005561 (2 * n + 3)

end

end A145602.P13893429148717887731

namespace A145602

/-- `A005561(2*n+3)` -/
def P13893429148717887731.Spec : Prop :=
  ∀ n, P13893429148717887731.a n = A145602 (n + 1)

end A145602

/-! ## A145602.P18127778098747654847

`A002057(n)²*(n+2)/2`
-/

namespace A145602.P18127778098747654847
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002057 n ^ 2 * (n + 2 : ℤ) : ℚ) / 2

end

end A145602.P18127778098747654847

namespace A145602

/-- `A002057(n)²*(n+2)/2` -/
def P18127778098747654847.Spec : Prop :=
  ∀ n, P18127778098747654847.a n = (A145602 (n + 1) : ℚ)

end A145602

/-! ## A145602.P12918914636087220432

`A002057(n)*A002694(n+2)`
-/

namespace A145602.P12918914636087220432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002057 n * A002694 (n + 2)

end

end A145602.P12918914636087220432

namespace A145602

/-- `A002057(n)*A002694(n+2)` -/
def P12918914636087220432.Spec : Prop :=
  ∀ n, P12918914636087220432.a n = A145602 (n + 1)

end A145602

/-! ## A145602.P11341740919562472618

`record[A005561(n+3)/A033999(n)]`
-/

namespace A145602.P11341740919562472618
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005561 (n + 3) : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145602.P11341740919562472618

namespace A145602

/-- `record[A005561(n+3)/A033999(n)]` -/
def P11341740919562472618.Spec : Prop :=
  ∀ n, P11341740919562472618.a n = (A145602 (n + 1) : ℚ)

end A145602

/-! ## A145602.P13079772938831619625

`A006659(n+1)/2*A002057(n)`
-/

namespace A145602.P13079772938831619625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006659 (n + 1) : ℚ) / 2 * (A002057 n : ℚ)

end

end A145602.P13079772938831619625

namespace A145602

/-- `A006659(n+1)/2*A002057(n)` -/
def P13079772938831619625.Spec : Prop :=
  ∀ n, P13079772938831619625.a n = (A145602 (n + 1) : ℚ)

end A145602

/-! ## A145602.P1782950796421575894

`∑[A026016(n+1)]*A002694(n+2)`
-/

namespace A145602.P1782950796421575894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026016 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A002694 (n + 2)

end

end A145602.P1782950796421575894

namespace A145602

/-- `∑[A026016(n+1)]*A002694(n+2)` -/
def P1782950796421575894.Spec : Prop :=
  ∀ n, P1782950796421575894.a n = A145602 (n + 1)

end A145602

/-! ## A145602.P8323165574658287864

`(n+2)*A099376(n+1)/2*A002057(n)`
-/

namespace A145602.P8323165574658287864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) * A099376 (n + 1) : ℚ) / 2 * (A002057 n : ℚ)

end

end A145602.P8323165574658287864

namespace A145602

/-- `(n+2)*A099376(n+1)/2*A002057(n)` -/
def P8323165574658287864.Spec : Prop :=
  ∀ n, P8323165574658287864.a n = (A145602 (n + 1) : ℚ)

end A145602

/-! ## A145602.P3746392259038493848

`(n+1)/3*Δ[A000108(n+2)]*A002057(n)`
-/

namespace A145602.P3746392259038493848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 3 * (f1 (n + 1) - f1 n : ℚ) * (A002057 n : ℚ)

end

end A145602.P3746392259038493848

namespace A145602

/-- `(n+1)/3*Δ[A000108(n+2)]*A002057(n)` -/
def P3746392259038493848.Spec : Prop :=
  ∀ n, P3746392259038493848.a n = (A145602 (n + 1) : ℚ)

end A145602

/-!
# A145603: a(n) is the number of walks from (0,0) to (0,4) that remain in the upper half-plane y >= 0 using 2*n +2 unit steps either up (U), down (D), left (L) or right (R).

The programs for A145603, the canonical program `A145603.P9048623581506707738` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145603 has offset 1).

The definition of A145603 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145603.P9048623581506707738

`5/(2*(n+1)+3)*C(2*(n+1)+3, n+5)*C(2*(n+1)+3, n)`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145603

/-- `5/(2*(n+1)+3)*C(2*(n+1)+3, n+5)*C(2*(n+1)+3, n)` -/
def P9048623581506707738.Spec : Prop :=
  ∀ n, P9048623581506707738.a n = (A145603 (n + 1) : ℚ)

end A145603

/-! ## A145603.P2011084783258662879

`5*C(2*(n+1)+3, n+5)*C(2*(n+1)+3, n)/(2*(n+1)+3)`
-/

namespace A145603.P2011084783258662879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * Nat.choose (2 * (n + 1) + 3) (n + 5) * Nat.choose (2 * (n + 1) + 3) n : ℚ) / (2 * (n + 1) + 3 : ℚ)

end

end A145603.P2011084783258662879

namespace A145603

/-- `5*C(2*(n+1)+3, n+5)*C(2*(n+1)+3, n)/(2*(n+1)+3)` -/
def P2011084783258662879.Spec : Prop :=
  ∀ n, P2011084783258662879.a n = (A145603 (n + 1) : ℚ)

end A145603

/-! ## A145603.P12520702854226329378

`A005562(2*(2+n))`
-/

namespace A145603.P12520702854226329378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005562 (2 * (2 + n))

end

end A145603.P12520702854226329378

namespace A145603

/-- `A005562(2*(2+n))` -/
def P12520702854226329378.Spec : Prop :=
  ∀ n, P12520702854226329378.a n = A145603 (n + 1)

end A145603

/-! ## A145603.P3092834148799310274

`record[A005562(n+4)/A033999(n)]`
-/

namespace A145603.P3092834148799310274
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005562 (n + 4) : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145603.P3092834148799310274

namespace A145603

/-- `record[A005562(n+4)/A033999(n)]` -/
def P3092834148799310274.Spec : Prop :=
  ∀ n, P3092834148799310274.a n = (A145603 (n + 1) : ℚ)

end A145603

/-! ## A145603.P2898559055396499597

`record[gcd(A005562(n+4), A138364(n))]`
-/

namespace A145603.P2898559055396499597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005562 (n + 4)) (A138364 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145603.P2898559055396499597

namespace A145603

/-- `record[gcd(A005562(n+4), A138364(n))]` -/
def P2898559055396499597.Spec : Prop :=
  ∀ n, (P2898559055396499597.a n : ℤ) = A145603 (n + 1)

end A145603

/-! ## A145603.P17505522083604146544

`A000344(n+2)*A003516(n+2)`
-/

namespace A145603.P17505522083604146544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000344 (n + 2) * A003516 (n + 2)

end

end A145603.P17505522083604146544

namespace A145603

/-- `A000344(n+2)*A003516(n+2)` -/
def P17505522083604146544.Spec : Prop :=
  ∀ n, P17505522083604146544.a n = A145603 (n + 1)

end A145603

/-! ## A145603.P5092640252684084675

`∑[A026013(n+1)]*A003516(n+2)`
-/

namespace A145603.P5092640252684084675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026013 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A003516 (n + 2)

end

end A145603.P5092640252684084675

namespace A145603

/-- `∑[A026013(n+1)]*A003516(n+2)` -/
def P5092640252684084675.Spec : Prop :=
  ∀ n, P5092640252684084675.a n = A145603 (n + 1)

end A145603

/-! ## A145603.P5538535176364527151

`A000344(n+2)/2*A002058(n+5)`
-/

namespace A145603.P5538535176364527151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000344 (n + 2) : ℚ) / 2 * (A002058 (n + 5) : ℚ)

end

end A145603.P5538535176364527151

namespace A145603

/-- `A000344(n+2)/2*A002058(n+5)` -/
def P5538535176364527151.Spec : Prop :=
  ∀ n, P5538535176364527151.a n = (A145603 (n + 1) : ℚ)

end A145603

/-! ## A145603.P462174832781866302

`(A006659(n+1)-A000344(n+2))*A000344(n+2)`
-/

namespace A145603.P462174832781866302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006659 (n + 1) - A000344 (n + 2)) * A000344 (n + 2)

end

end A145603.P462174832781866302

namespace A145603

/-- `(A006659(n+1)-A000344(n+2))*A000344(n+2)` -/
def P462174832781866302.Spec : Prop :=
  ∀ n, P462174832781866302.a n = A145603 (n + 1)

end A145603

/-! ## A145603.P17308917753259026454

`(A006659(n+1)-A003516(n+2))*A003516(n+2)`
-/

namespace A145603.P17308917753259026454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006659 (n + 1) - A003516 (n + 2)) * A003516 (n + 2)

end

end A145603.P17308917753259026454

namespace A145603

/-- `(A006659(n+1)-A003516(n+2))*A003516(n+2)` -/
def P17308917753259026454.Spec : Prop :=
  ∀ n, P17308917753259026454.a n = A145603 (n + 1)

end A145603

/-!
# A145604: Number of pairs of consecutive integers x, x+1 such that both are prime(n)-smooth but both are not prime(n-1)-smooth.

The programs for A145604, there is no canonical definition to state claims against.
-/

/-! ## A145604.P6192503561645424437

`Δ[A002071(A028310(n))%(4^n)]`
-/

namespace A145604.P6192503561645424437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002071 (A028310 n).toNat) (4 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A145604.P6192503561645424437

/-! ## A145604.P154176906008702410

`∪[Δ[A002071(n+1)], A001017(2*n+1)]`
-/

namespace A145604.P154176906008702410
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002071 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001017 (2 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A145604.P154176906008702410

/-! ## A145604.P4284868712386132550

`A000007(n)+Δ[A002071(A028310(n))]`
-/

namespace A145604.P4284868712386132550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002071 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A145604.P4284868712386132550

/-! ## A145604.P12319626125623341839

`Δ[A040000(n)+A002071(A028310(n))]`
-/

namespace A145604.P12319626125623341839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n + A002071 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A145604.P12319626125623341839

/-!
# A145606: Largest number x such that x and x+1 are prime(n)-smooth but not prime(n-1)-smooth.

The programs for A145606, there is no canonical definition to state claims against.
-/

/-! ## A145606.P3601171005391573158

`A145605(A002071(n+1))`
-/

namespace A145606.P3601171005391573158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145605 (A002071 (n + 1)).toNat

end

end A145606.P3601171005391573158

/-! ## A145606.P15726922598104144916

`floor(A175607(A342042(n+3)-1)/2)`
-/

namespace A145606.P15726922598104144916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A175607 (A342042 (n + 3) - 1).toNat : ℚ) / 2⌋

end

end A145606.P15726922598104144916

/-! ## A145606.P3068453555289287886

`(A175607(n+1)+1)/2-A230093(A268598(n))`
-/

namespace A145606.P3068453555289287886
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A175607 (n + 1) + 1 : ℚ) / 2 - (A230093 (A268598 n).toNat : ℚ)

end

end A145606.P3068453555289287886

/-!
# A145607: Numbers k such that (3*(2*k + 1)^2 + 2)/5 is a square.

The programs for A145607, the canonical program `A145607.P56969428198288111` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145607 has offset 1).

The definition of A145607 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145607.P56969428198288111

`ogf((4x-x^2)/(1-9x+9x^2-x^3))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145607

/-- `ogf((4x-x^2)/(1-9x+9x^2-x^3))` -/
def P56969428198288111.Spec : Prop :=
  ∀ n, P56969428198288111.a n = A145607 (n + 1)

theorem P56969428198288111.correct : P56969428198288111.Spec := by
  intro n
  simp only [A145607, Nat.add_sub_cancel]

end A145607

/-! ## A145607.P3339875361005302714

`(A057080(n)-1)/2`
-/

namespace A145607.P3339875361005302714
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057080 n - 1 : ℚ) / 2

end

end A145607.P3339875361005302714

namespace A145607

/-- `(A057080(n)-1)/2` -/
def P3339875361005302714.Spec : Prop :=
  ∀ n, P3339875361005302714.a n = (A145607 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3339875361005302714.correct : P3339875361005302714.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145607, Nat.add_sub_cancel, A145607.P3339875361005302714.a, A145607.P56969428198288111.a, A057080, A057080.P5160504863345441443.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 4, -1] [1, -9, 9, -1] [1] [1, -9, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A145607

/-! ## A145607.P5468141875381323332

`∑[ogf((4x-x^2)/(1-8x+x^2))]`
-/

namespace A145607.P5468141875381323332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, -1] [1, -8, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145607.P5468141875381323332

namespace A145607

/-- `∑[ogf((4x-x^2)/(1-8x+x^2))]` -/
def P5468141875381323332.Spec : Prop :=
  ∀ n, P5468141875381323332.a n = A145607 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P5468141875381323332.correct : P5468141875381323332.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145607, Nat.add_sub_cancel, A145607.P5468141875381323332.f1, A145607.P5468141875381323332.a, A145607.P56969428198288111.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 4, -1] [1, -9, 9, -1] [1] [1, -9, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 4, -1] [1, -8, 1] [1] [1, -8, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A145607

/-! ## A145607.P15311196112284433239

`8*a(n-1)+3-a(n-2)` with `a(0)=0, a(1)=4`
-/

namespace A145607.P15311196112284433239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n a =>
  8 * a (n - 1) + (3 - a (n - 2))

end

end A145607.P15311196112284433239

namespace A145607

/-- `8*a(n-1)+3-a(n-2)` -/
def P15311196112284433239.Spec : Prop :=
  ∀ n, P15311196112284433239.a n = A145607 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15311196112284433239.correct : P15311196112284433239.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145607, Nat.add_sub_cancel, A145607.P15311196112284433239.a, A145607.P56969428198288111.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A145607

/-! ## A145607.P5302802563994879698

`3-(a(n-2)-8*a(n-1))` with `a(0)=0, a(1)=4`
-/

namespace A145607.P5302802563994879698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n a =>
  3 - (a (n - 2) - 8 * a (n - 1))

end

end A145607.P5302802563994879698

namespace A145607

/-- `3-(a(n-2)-8*a(n-1))` -/
def P5302802563994879698.Spec : Prop :=
  ∀ n, P5302802563994879698.a n = A145607 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5302802563994879698.correct : P5302802563994879698.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145607, Nat.add_sub_cancel, A145607.P5302802563994879698.a, A145607.P56969428198288111.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A145607

/-! ## A145607.P7577822227609401218

`floor(A057080(n)/2)`
-/

namespace A145607.P7577822227609401218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A057080 n : ℚ) / 2⌋

end

end A145607.P7577822227609401218

namespace A145607

/-- `floor(A057080(n)/2)` -/
def P7577822227609401218.Spec : Prop :=
  ∀ n, P7577822227609401218.a n = A145607 (n + 1)

end A145607

/-! ## A145607.P4646709547239715992

`∑[A001091(n)]-1`
-/

namespace A145607.P4646709547239715992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001091 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A145607.P4646709547239715992

namespace A145607

/-- `∑[A001091(n)]-1` -/
def P4646709547239715992.Spec : Prop :=
  ∀ n, P4646709547239715992.a n = A145607 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4646709547239715992.correct : P4646709547239715992.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145607] [A145607.P4646709547239715992.f1, A145607.P4646709547239715992.a, A145607.P56969428198288111.a] [A001091, A001091.P16201814864229132762.a]

end A145607

/-! ## A145607.P15852711650735469612

`A253470(n+1)-1`
-/

namespace A145607.P15852711650735469612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253470 (n + 1) - 1

end

end A145607.P15852711650735469612

namespace A145607

/-- `A253470(n+1)-1` -/
def P15852711650735469612.Spec : Prop :=
  ∀ n, P15852711650735469612.a n = A145607 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P15852711650735469612.correct : P15852711650735469612.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145607, Nat.add_sub_cancel, A145607.P15852711650735469612.a, A145607.P56969428198288111.a, A253470, A253470.P11777615646132955038.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 4, -1] [1, -9, 9, -1] [1] [1, -9, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A145607

/-! ## A145607.P9289014341679851406

`∑[A080871(2*n)]-1`
-/

namespace A145607.P9289014341679851406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080871 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A145607.P9289014341679851406

namespace A145607

/-- `∑[A080871(2*n)]-1` -/
def P9289014341679851406.Spec : Prop :=
  ∀ n, P9289014341679851406.a n = A145607 (n + 1)

end A145607

/-! ## A145607.P12117242983992304585

`∑[A086903(n)/2]-1`
-/

namespace A145607.P12117242983992304585
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086903 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A145607.P12117242983992304585

namespace A145607

/-- `∑[A086903(n)/2]-1` -/
def P12117242983992304585.Spec : Prop :=
  ∀ n, P12117242983992304585.a n = (A145607 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12117242983992304585.correct : P12117242983992304585.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145607] [A145607.P12117242983992304585.f1, A145607.P12117242983992304585.a, A145607.P56969428198288111.a] [A086903, A086903.P9577980893199714492.a]

end A145607

/-! ## A145607.P4147559333691179677

`record[floor(A177187(n+1)/2)]`
-/

namespace A145607.P4147559333691179677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A177187 (n + 1) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145607.P4147559333691179677

namespace A145607

/-- `record[floor(A177187(n+1)/2)]` -/
def P4147559333691179677.Spec : Prop :=
  ∀ n, P4147559333691179677.a n = A145607 (n + 1)

end A145607

/-! ## A145607.P10907554369416992986

`floor(A177187(2*n+1)/2)`
-/

namespace A145607.P10907554369416992986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A177187 (2 * n + 1) : ℚ) / 2⌋

end

end A145607.P10907554369416992986

namespace A145607

/-- `floor(A177187(2*n+1)/2)` -/
def P10907554369416992986.Spec : Prop :=
  ∀ n, P10907554369416992986.a n = A145607 (n + 1)

end A145607

/-! ## A145607.P8987767915933135794

`(A322780(2*n+1)-1)/2`
-/

namespace A145607.P8987767915933135794
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322780 (2 * n + 1) - 1 : ℚ) / 2

end

end A145607.P8987767915933135794

namespace A145607

/-- `(A322780(2*n+1)-1)/2` -/
def P8987767915933135794.Spec : Prop :=
  ∀ n, P8987767915933135794.a n = (A145607 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8987767915933135794.correct : P8987767915933135794.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145607] [A145607.P8987767915933135794.a, A145607.P56969428198288111.a] [A322780, A322780.P6283503046525586684.a]

end A145607

/-! ## A145607.P4094695980217261522

`A145608(n)+A001090(n)`
-/

namespace A145607.P4094695980217261522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145608 n + A001090 n

end

end A145607.P4094695980217261522

namespace A145607

/-- `A145608(n)+A001090(n)` -/
def P4094695980217261522.Spec : Prop :=
  ∀ n, P4094695980217261522.a n = A145607 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4094695980217261522.correct : P4094695980217261522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145607] [A145607.P4094695980217261522.a, A145607.P56969428198288111.a] [A001090, A001090.P18442934862726773041.a, A145608, A145608.P15793203225573079035.a]

end A145607

/-! ## A145607.P4447481072895236608

`A001090(n+1)-A182432(n)`
-/

namespace A145607.P4447481072895236608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001090 (n + 1) - A182432 n

end

end A145607.P4447481072895236608

namespace A145607

/-- `A001090(n+1)-A182432(n)` -/
def P4447481072895236608.Spec : Prop :=
  ∀ n, P4447481072895236608.a n = A145607 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4447481072895236608.correct : P4447481072895236608.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145607] [A145607.P4447481072895236608.a, A145607.P56969428198288111.a] [A001090, A001090.P18442934862726773041.a, A182432, A182432.P3115205228624983578.a]

end A145607

/-! ## A145607.P2320063883477609378

`∑[A144479(n)+A001090(n)]-1`
-/

namespace A145607.P2320063883477609378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144479 n + A001090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A145607.P2320063883477609378

namespace A145607

/-- `∑[A144479(n)+A001090(n)]-1` -/
def P2320063883477609378.Spec : Prop :=
  ∀ n, P2320063883477609378.a n = A145607 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2320063883477609378.correct : P2320063883477609378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145607] [A145607.P2320063883477609378.f1, A145607.P2320063883477609378.a, A145607.P56969428198288111.a] [A001090, A001090.P18442934862726773041.a, A144479, A144479.P3142805812909204977.a]

end A145607

/-! ## A145607.P12985192654222109522

`∑[A080871(2*n)*A178334(n)]`
-/

namespace A145607.P12985192654222109522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080871 (2 * n) * A178334 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145607.P12985192654222109522

namespace A145607

/-- `∑[A080871(2*n)*A178334(n)]` -/
def P12985192654222109522.Spec : Prop :=
  ∀ n, P12985192654222109522.a n = A145607 (n + 1)

end A145607

/-! ## A145607.P4190899176306595487

`A103200(2*n+1)-A070997(n)`
-/

namespace A145607.P4190899176306595487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103200 (2 * n + 1) - A070997 n

end

end A145607.P4190899176306595487

namespace A145607

/-- `A103200(2*n+1)-A070997(n)` -/
def P4190899176306595487.Spec : Prop :=
  ∀ n, P4190899176306595487.a n = A145607 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4190899176306595487.correct : P4190899176306595487.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145607] [A145607.P4190899176306595487.a, A145607.P56969428198288111.a] [A070997, A070997.P10308215639543342380.a, A103200, A103200.P6274132736230566760.a]

end A145607

/-! ## A145607.P15563899676980801033

`A105076(2*(n+1))-A070997(n)`
-/

namespace A145607.P15563899676980801033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105076 (2 * (n + 1)) - A070997 n

end

end A145607.P15563899676980801033

namespace A145607

/-- `A105076(2*(n+1))-A070997(n)` -/
def P15563899676980801033.Spec : Prop :=
  ∀ n, P15563899676980801033.a n = A145607 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15563899676980801033.correct : P15563899676980801033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145607] [A145607.P15563899676980801033.a, A145607.P56969428198288111.a] [A070997, A070997.P10308215639543342380.a, A105076, A105076.P8360830396209348555.a]

end A145607

/-! ## A145607.P16054691994378131365

`∑[∑[A070997(n)]-A273053(n+1)]-1`
-/

namespace A145607.P16054691994378131365
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070997 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A273053 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A145607.P16054691994378131365

namespace A145607

/-- `∑[∑[A070997(n)]-A273053(n+1)]-1` -/
def P16054691994378131365.Spec : Prop :=
  ∀ n, P16054691994378131365.a n = A145607 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16054691994378131365.correct : P16054691994378131365.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145607] [A145607.P16054691994378131365.f2, A145607.P16054691994378131365.f1, A145607.P16054691994378131365.a, A145607.P56969428198288111.a] [A070997, A070997.P10308215639543342380.a, A273053, A273053.P4497561484926069250.a]

end A145607

/-!
# A145608: Numbers a(n)=k such that (1/3)*(5*(2k+1)^2-2) is A057080(n)^2.

The programs for A145608, the canonical program `A145608.P15793203225573079035` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145608 has offset 0).

The definition of A145608 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145608.P5519342087582221533

`ogf(3x/(1-9x+9x^2-x^3))`
-/

namespace A145608.P5519342087582221533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3] [1, -9, 9, -1] n

end

end A145608.P5519342087582221533

namespace A145608

/-- `ogf(3x/(1-9x+9x^2-x^3))` -/
def P5519342087582221533.Spec : Prop :=
  ∀ n, P5519342087582221533.a n = A145608 n

/-- Found by the tactic `generating_function`. -/
theorem P5519342087582221533.correct : P5519342087582221533.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145608, Nat.add_sub_cancel, A145608.P5519342087582221533.a, A145608.P15793203225573079035.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A145608

/-! ## A145608.P15793203225573079035

`8*a(n-1)-a(n-2)+3` with `a(0)=0, a(1)=3`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145608

/-- `8*a(n-1)-a(n-2)+3` -/
def P15793203225573079035.Spec : Prop :=
  ∀ n, P15793203225573079035.a n = A145608 n

theorem P15793203225573079035.correct : P15793203225573079035.Spec := by
  intro n
  simp only [A145608]

end A145608

/-! ## A145608.P3716666321260490949

`(A070997(n)-1)/2`
-/

namespace A145608.P3716666321260490949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070997 n - 1 : ℚ) / 2

end

end A145608.P3716666321260490949

namespace A145608

/-- `(A070997(n)-1)/2` -/
def P3716666321260490949.Spec : Prop :=
  ∀ n, P3716666321260490949.a n = (A145608 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3716666321260490949.correct : P3716666321260490949.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145608] [A145608.P3716666321260490949.a, A145608.P15793203225573079035.a] [A070997, A070997.P10308215639543342380.a]

end A145608

/-! ## A145608.P14896379828741606838

`∑[ogf(3x/(1-8x+x^2))]`
-/

namespace A145608.P14896379828741606838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3] [1, -8, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145608.P14896379828741606838

namespace A145608

/-- `∑[ogf(3x/(1-8x+x^2))]` -/
def P14896379828741606838.Spec : Prop :=
  ∀ n, P14896379828741606838.a n = A145608 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14896379828741606838.correct : P14896379828741606838.Spec := by
  sequence_tactic Tactics.keepers_merged [A145608] [A145608.P14896379828741606838.f1, A145608.P14896379828741606838.a, A145608.P15793203225573079035.a] []

end A145608

/-! ## A145608.P12166891534248359234

`∑[8*a(n-1)-a(n-2)]` with `a(0)=0, a(1)=3`
-/

namespace A145608.P12166891534248359234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  8 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145608.P12166891534248359234

namespace A145608

/-- `∑[8*a(n-1)-a(n-2)]` -/
def P12166891534248359234.Spec : Prop :=
  ∀ n, P12166891534248359234.a n = A145608 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12166891534248359234.correct : P12166891534248359234.Spec := by
  sequence_tactic Tactics.keepers_merged [A145608] [A145608.P12166891534248359234.f1, A145608.P12166891534248359234.a, A145608.P15793203225573079035.a] []

end A145608

/-! ## A145608.P16558772635622526973

`8*a(n-1)+3-a(n-2)` with `a(0)=0, a(1)=3`
-/

namespace A145608.P16558772635622526973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n a =>
  8 * a (n - 1) + 3 - a (n - 2)

end

end A145608.P16558772635622526973

namespace A145608

/-- `8*a(n-1)+3-a(n-2)` -/
def P16558772635622526973.Spec : Prop :=
  ∀ n, P16558772635622526973.a n = A145608 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16558772635622526973.correct : P16558772635622526973.Spec := by
  intro n
  simp only [A145608, Nat.add_sub_cancel, A145608.P16558772635622526973.a, A145608.P15793203225573079035.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A145608

/-! ## A145608.P5614396199474631427

`3-(a(n-2)-8*a(n-1))` with `a(0)=0, a(1)=3`
-/

namespace A145608.P5614396199474631427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n a =>
  3 - (a (n - 2) - 8 * a (n - 1))

end

end A145608.P5614396199474631427

namespace A145608

/-- `3-(a(n-2)-8*a(n-1))` -/
def P5614396199474631427.Spec : Prop :=
  ∀ n, P5614396199474631427.a n = A145608 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5614396199474631427.correct : P5614396199474631427.Spec := by
  sequence_tactic Tactics.keepers_merged [A145608] [A145608.P5614396199474631427.a, A145608.P15793203225573079035.a] []

end A145608

/-! ## A145608.P13735823792398923496

`∑[A136325(n)]`
-/

namespace A145608.P13735823792398923496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136325 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145608.P13735823792398923496

namespace A145608

/-- `∑[A136325(n)]` -/
def P13735823792398923496.Spec : Prop :=
  ∀ n, P13735823792398923496.a n = A145608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13735823792398923496.correct : P13735823792398923496.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145608] [A145608.P13735823792398923496.f1, A145608.P13735823792398923496.a, A145608.P15793203225573079035.a] [A136325, A136325.P3497085767817226290.a]

end A145608

/-! ## A145608.P12830428658147675891

`A182432(n)-1`
-/

namespace A145608.P12830428658147675891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182432 n - 1

end

end A145608.P12830428658147675891

namespace A145608

/-- `A182432(n)-1` -/
def P12830428658147675891.Spec : Prop :=
  ∀ n, P12830428658147675891.a n = A145608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12830428658147675891.correct : P12830428658147675891.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145608] [A145608.P12830428658147675891.a, A145608.P15793203225573079035.a] [A182432, A182432.P3115205228624983578.a]

end A145608

/-! ## A145608.P7111016350308022534

`floor(A070997(n)/2)`
-/

namespace A145608.P7111016350308022534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A070997 n : ℚ) / 2⌋

end

end A145608.P7111016350308022534

namespace A145608

/-- `floor(A070997(n)/2)` -/
def P7111016350308022534.Spec : Prop :=
  ∀ n, P7111016350308022534.a n = A145608 n

end A145608

/-! ## A145608.P1964448265824610849

`∑[3*A001090(n)]`
-/

namespace A145608.P1964448265824610849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145608.P1964448265824610849

namespace A145608

/-- `∑[3*A001090(n)]` -/
def P1964448265824610849.Spec : Prop :=
  ∀ n, P1964448265824610849.a n = A145608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1964448265824610849.correct : P1964448265824610849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145608] [A145608.P1964448265824610849.f1, A145608.P1964448265824610849.a, A145608.P15793203225573079035.a] [A001090, A001090.P18442934862726773041.a]

end A145608

/-! ## A145608.P15259475079726504479

`(A041023(2*n)-1)/2`
-/

namespace A145608.P15259475079726504479
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041023 (2 * n) - 1 : ℚ) / 2

end

end A145608.P15259475079726504479

namespace A145608

/-- `(A041023(2*n)-1)/2` -/
def P15259475079726504479.Spec : Prop :=
  ∀ n, P15259475079726504479.a n = (A145608 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15259475079726504479.correct : P15259475079726504479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145608] [A145608.P15259475079726504479.a, A145608.P15793203225573079035.a] [A041023, A041023.P1461513321263085676.a]

end A145608

/-! ## A145608.P8006935667446532989

`∑[3*A273053(n+1)/4]`
-/

namespace A145608.P8006935667446532989
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * ((A273053 (n + 1) : ℚ) / 4)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145608.P8006935667446532989

namespace A145608

/-- `∑[3*A273053(n+1)/4]` -/
def P8006935667446532989.Spec : Prop :=
  ∀ n, P8006935667446532989.a n = (A145608 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8006935667446532989.correct : P8006935667446532989.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145608] [A145608.P8006935667446532989.f1, A145608.P8006935667446532989.a, A145608.P15793203225573079035.a] [A273053, A273053.P4497561484926069250.a]

end A145608

/-! ## A145608.P3189675487350991110

`(A080871(2*n+1)-1)/2`
-/

namespace A145608.P3189675487350991110
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080871 (2 * n + 1) - 1 : ℚ) / 2

end

end A145608.P3189675487350991110

namespace A145608

/-- `(A080871(2*n+1)-1)/2` -/
def P3189675487350991110.Spec : Prop :=
  ∀ n, P3189675487350991110.a n = (A145608 n : ℚ)

end A145608

/-! ## A145608.P1806994787667339958

`∑[A070997(n)-A001091(n)]`
-/

namespace A145608.P1806994787667339958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070997 n - A001091 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145608.P1806994787667339958

namespace A145608

/-- `∑[A070997(n)-A001091(n)]` -/
def P1806994787667339958.Spec : Prop :=
  ∀ n, P1806994787667339958.a n = A145608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1806994787667339958.correct : P1806994787667339958.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145608] [A145608.P1806994787667339958.f1, A145608.P1806994787667339958.a, A145608.P15793203225573079035.a] [A001091, A001091.P16201814864229132762.a, A070997, A070997.P10308215639543342380.a]

end A145608

/-! ## A145608.P9417951108989218578

`A076765(n)-A095003(n+1)`
-/

namespace A145608.P9417951108989218578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076765 n - A095003 (n + 1)

end

end A145608.P9417951108989218578

namespace A145608

/-- `A076765(n)-A095003(n+1)` -/
def P9417951108989218578.Spec : Prop :=
  ∀ n, P9417951108989218578.a n = A145608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9417951108989218578.correct : P9417951108989218578.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145608] [A145608.P9417951108989218578.a, A145608.P15793203225573079035.a] [A076765, A076765.P3663594550425032543.a, A095003, A095003.P11937971178776369156.a]

end A145608

/-! ## A145608.P9255528202076321380

`A001090(n+1)-∑[A001091(n)]`
-/

namespace A145608.P9255528202076321380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001091 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001090 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145608.P9255528202076321380

namespace A145608

/-- `A001090(n+1)-∑[A001091(n)]` -/
def P9255528202076321380.Spec : Prop :=
  ∀ n, P9255528202076321380.a n = A145608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9255528202076321380.correct : P9255528202076321380.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145608] [A145608.P9255528202076321380.f1, A145608.P9255528202076321380.a, A145608.P15793203225573079035.a] [A001090, A001090.P18442934862726773041.a, A001091, A001091.P16201814864229132762.a]

end A145608

/-! ## A145608.P554083529761430056

`A105076(2*n+1)+A001090(n)`
-/

namespace A145608.P554083529761430056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105076 (2 * n + 1) + A001090 n

end

end A145608.P554083529761430056

namespace A145608

/-- `A105076(2*n+1)+A001090(n)` -/
def P554083529761430056.Spec : Prop :=
  ∀ n, P554083529761430056.a n = A145608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P554083529761430056.correct : P554083529761430056.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145608] [A145608.P554083529761430056.a, A145608.P15793203225573079035.a] [A001090, A001090.P18442934862726773041.a, A105076, A105076.P8360830396209348555.a]

end A145608

/-! ## A145608.P4071955890719663619

`A292294(n+2)+A292293(n+3)`
-/

namespace A145608.P4071955890719663619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292294 (n + 2) + A292293 (n + 3)

end

end A145608.P4071955890719663619

namespace A145608

/-- `A292294(n+2)+A292293(n+3)` -/
def P4071955890719663619.Spec : Prop :=
  ∀ n, P4071955890719663619.a n = A145608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4071955890719663619.correct : P4071955890719663619.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145608] [A145608.P4071955890719663619.a, A145608.P15793203225573079035.a] [A292293, A292293.P2244350110303147724.a, A292294, A292294.P2169992613130786916.a]

end A145608

/-! ## A145608.P4776596486484408033

`A103200(2*n+1)-A001090(n+1)`
-/

namespace A145608.P4776596486484408033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103200 (2 * n + 1) - A001090 (n + 1)

end

end A145608.P4776596486484408033

namespace A145608

/-- `A103200(2*n+1)-A001090(n+1)` -/
def P4776596486484408033.Spec : Prop :=
  ∀ n, P4776596486484408033.a n = A145608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4776596486484408033.correct : P4776596486484408033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145608] [A145608.P4776596486484408033.a, A145608.P15793203225573079035.a] [A001090, A001090.P18442934862726773041.a, A103200, A103200.P6274132736230566760.a]

end A145608

/-!
# A145609: Numerator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=1.

The programs for A145609, the canonical program `A145609.P11425567724915738602` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145609 has offset 1).

The definition of A145609 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 116 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A145609.P15380661010841326973

`A001008(2*(1+n))`
-/

namespace A145609.P15380661010841326973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001008 (2 * (1 + n))

end

end A145609.P15380661010841326973

namespace A145609

/-- `A001008(2*(1+n))` -/
def P15380661010841326973.Spec : Prop :=
  ∀ n, P15380661010841326973.a n = A145609 (n + 1)

end A145609

/-! ## A145609.P16576944414244016252

`A145737(n+1)²*A145738(n+1)`
-/

namespace A145609.P16576944414244016252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145737 (n + 1) ^ 2 * A145738 (n + 1)

end

end A145609.P16576944414244016252

namespace A145609

/-- `A145737(n+1)²*A145738(n+1)` -/
def P16576944414244016252.Spec : Prop :=
  ∀ n, P16576944414244016252.a n = A145609 (n + 1)

end A145609

/-! ## A145609.P15000963094475560755

`A145610(n+1)+A064169(2*(n+1))`
-/

namespace A145609.P15000963094475560755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145610 (n + 1) + A064169 (2 * (n + 1))

end

end A145609.P15000963094475560755

namespace A145609

/-- `A145610(n+1)+A064169(2*(n+1))` -/
def P15000963094475560755.Spec : Prop :=
  ∀ n, P15000963094475560755.a n = A145609 (n + 1)

end A145609

/-! ## A145609.P15434217583134798412

`A064168(2*(n+1))-A145610(n+1)`
-/

namespace A145609.P15434217583134798412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064168 (2 * (n + 1)) - A145610 (n + 1)

end

end A145609.P15434217583134798412

namespace A145609

/-- `A064168(2*(n+1))-A145610(n+1)` -/
def P15434217583134798412.Spec : Prop :=
  ∀ n, P15434217583134798412.a n = A145609 (n + 1)

end A145609

/-! ## A145609.P4410846049958960589

`A064169(2*(n+1))+A002805(2*(n+1))`
-/

namespace A145609.P4410846049958960589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064169 (2 * (n + 1)) + A002805 (2 * (n + 1))

end

end A145609.P4410846049958960589

namespace A145609

/-- `A064169(2*(n+1))+A002805(2*(n+1))` -/
def P4410846049958960589.Spec : Prop :=
  ∀ n, P4410846049958960589.a n = A145609 (n + 1)

end A145609

/-! ## A145609.P3907626145526841112

`A064168(2*(n+1))-A002805(2*(n+1))`
-/

namespace A145609.P3907626145526841112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064168 (2 * (n + 1)) - A002805 (2 * (n + 1))

end

end A145609.P3907626145526841112

namespace A145609

/-- `A064168(2*(n+1))-A002805(2*(n+1))` -/
def P3907626145526841112.Spec : Prop :=
  ∀ n, P3907626145526841112.a n = A145609 (n + 1)

end A145609

/-! ## A145609.P15507881677135223185

`A025529(2*(n+1))/A110566(2*(n+1))`
-/

namespace A145609.P15507881677135223185
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025529 (2 * (n + 1)) : ℚ) / (A110566 (2 * (n + 1)) : ℚ)

end

end A145609.P15507881677135223185

namespace A145609

/-- `A025529(2*(n+1))/A110566(2*(n+1))` -/
def P15507881677135223185.Spec : Prop :=
  ∀ n, P15507881677135223185.a n = (A145609 (n + 1) : ℚ)

end A145609

/-! ## A145609.P17422387482297891812

`A096617(2*(n+1))/A120263(2*(n+1))`
-/

namespace A145609.P17422387482297891812
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A096617 (2 * (n + 1)) : ℚ) / (A120263 (2 * (n + 1)) : ℚ)

end

end A145609.P17422387482297891812

namespace A145609

/-- `A096617(2*(n+1))/A120263(2*(n+1))` -/
def P17422387482297891812.Spec : Prop :=
  ∀ n, P17422387482297891812.a n = (A145609 (n + 1) : ℚ)

end A145609

/-! ## A145609.P11425567724915738602

`A025529(2*(n+1))/gcd(A003418(n+1), A025529(2*(n+1)))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A145609

/-- `A025529(2*(n+1))/gcd(A003418(n+1), A025529(2*(n+1)))` -/
def P11425567724915738602.Spec : Prop :=
  ∀ n, P11425567724915738602.a n = (A145609 (n + 1) : ℚ)

end A145609

/-! ## A145609.P2452671669038542353

`A002805(2*(n+1))+A027457(2*(n+1))/A110566(2*(n+1))`
-/

namespace A145609.P2452671669038542353
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002805 (2 * (n + 1)) : ℚ) + (A027457 (2 * (n + 1)) : ℚ) / (A110566 (2 * (n + 1)) : ℚ)

end

end A145609.P2452671669038542353

namespace A145609

/-- `A002805(2*(n+1))+A027457(2*(n+1))/A110566(2*(n+1))` -/
def P2452671669038542353.Spec : Prop :=
  ∀ n, P2452671669038542353.a n = (A145609 (n + 1) : ℚ)

end A145609

/-! ## A145609.P7749732470645858920

`A096617(2*(n+1))/gcd(A096617(2*(n+1)), A103517(2*n+1))`
-/

namespace A145609.P7749732470645858920
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A096617 (2 * (n + 1)) : ℚ) / (Int.gcd (A096617 (2 * (n + 1))) (A103517 (2 * n + 1)) : ℚ)

end

end A145609.P7749732470645858920

namespace A145609

/-- `A096617(2*(n+1))/gcd(A096617(2*(n+1)), A103517(2*n+1))` -/
def P7749732470645858920.Spec : Prop :=
  ∀ n, P7749732470645858920.a n = (A145609 (n + 1) : ℚ)

end A145609

/-! ## A145609.P5332184307131408759

`gcd(A096617(2*(n+1)), A193758(2*n+3))`
-/

namespace A145609.P5332184307131408759
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A096617 (2 * (n + 1))) (A193758 (2 * n + 3))

end

end A145609.P5332184307131408759

namespace A145609

/-- `gcd(A096617(2*(n+1)), A193758(2*n+3))` -/
def P5332184307131408759.Spec : Prop :=
  ∀ n, (P5332184307131408759.a n : ℤ) = A145609 (n + 1)

end A145609

/-! ## A145609.P5602322752073416171

`lcm(A000265(n+1), A096617(2*(n+1)))/A000265(n+1)`
-/

namespace A145609.P5602322752073416171
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A000265 (n + 1)) (A096617 (2 * (n + 1))) : ℚ) / (A000265 (n + 1) : ℚ)

end

end A145609.P5602322752073416171

namespace A145609

/-- `lcm(A000265(n+1), A096617(2*(n+1)))/A000265(n+1)` -/
def P5602322752073416171.Spec : Prop :=
  ∀ n, P5602322752073416171.a n = (A145609 (n + 1) : ℚ)

end A145609

/-! ## A145609.P2596389440589732626

`lcm(A002547(2*(n+1)), A175441(2*(n+1)))`
-/

namespace A145609.P2596389440589732626
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A002547 (2 * (n + 1))) (A175441 (2 * (n + 1)))

end

end A145609.P2596389440589732626

namespace A145609

/-- `lcm(A002547(2*(n+1)), A175441(2*(n+1)))` -/
def P2596389440589732626.Spec : Prop :=
  ∀ n, (P2596389440589732626.a n : ℤ) = A145609 (n + 1)

end A145609

/-!
# A145610: Denominator of the polynomial A_l(x) = Sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=1.

The programs for A145610, the canonical program `A145610.P553506621032330798` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145610 has offset 1).

The definition of A145610 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 116 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A145610.P553506621032330798

`A002805(2*(n+1))`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A145610

/-- `A002805(2*(n+1))` -/
def P553506621032330798.Spec : Prop :=
  ∀ n, P553506621032330798.a n = A145610 (n + 1)

theorem P553506621032330798.correct : P553506621032330798.Spec := by
  intro n
  simp only [A145610, Nat.add_sub_cancel]

end A145610

/-! ## A145610.P11910633205491162103

`A064168(2*(n+1))-A001008(2*(n+1))`
-/

namespace A145610.P11910633205491162103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064168 (2 * (n + 1)) - A001008 (2 * (n + 1))

end

end A145610.P11910633205491162103

namespace A145610

/-- `A064168(2*(n+1))-A001008(2*(n+1))` -/
def P11910633205491162103.Spec : Prop :=
  ∀ n, P11910633205491162103.a n = A145610 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11910633205491162103.correct : P11910633205491162103.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145610] [A145610.P11910633205491162103.a, A145610.P553506621032330798.a] [A001008, A001008.P14452720140578332173.a, A002805, A002805.P15380155363923936140.a, A064168, A064168.P16026541195674488063.a, A000254, A000254.P9428527937712228311.a]

end A145610

/-! ## A145610.P14413807335503746011

`A001008(2*(n+1))-A064169(2*(n+1))`
-/

namespace A145610.P14413807335503746011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001008 (2 * (n + 1)) - A064169 (2 * (n + 1))

end

end A145610.P14413807335503746011

namespace A145610

/-- `A001008(2*(n+1))-A064169(2*(n+1))` -/
def P14413807335503746011.Spec : Prop :=
  ∀ n, P14413807335503746011.a n = A145610 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14413807335503746011.correct : P14413807335503746011.Spec := by
  intro n
  simp only [A145610, Nat.add_sub_cancel, A145610.P14413807335503746011.a, A145610.P553506621032330798.a, A001008, A001008.P14452720140578332173.a, A002805, A002805.P15380155363923936140.a, A064169, A064169.P16990074960060079416.a, A000254, A000254.P9428527937712228311.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A145610

/-! ## A145610.P5007830339314908959

`A003418(2*(n+1))/A110566(2*(n+1))`
-/

namespace A145610.P5007830339314908959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003418 (2 * (n + 1)) : ℚ) / (A110566 (2 * (n + 1)) : ℚ)

end

end A145610.P5007830339314908959

namespace A145610

/-- `A003418(2*(n+1))/A110566(2*(n+1))` -/
def P5007830339314908959.Spec : Prop :=
  ∀ n, P5007830339314908959.a n = (A145610 (n + 1) : ℚ)

end A145610

/-! ## A145610.P6348957091266069592

`A051426(2*(n+1))/(2*A110566(2*(n+1)))`
-/

namespace A145610.P6348957091266069592
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051426 (2 * (n + 1)) : ℚ) / (2 * A110566 (2 * (n + 1)) : ℚ)

end

end A145610.P6348957091266069592

namespace A145610

/-- `A051426(2*(n+1))/(2*A110566(2*(n+1)))` -/
def P6348957091266069592.Spec : Prop :=
  ∀ n, P6348957091266069592.a n = (A145610 (n + 1) : ℚ)

end A145610

/-! ## A145610.P3885437370149214217

`A051426(2*(n+1))/A005843(A110566(2*(n+1)))`
-/

namespace A145610.P3885437370149214217
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051426 (2 * (n + 1)) : ℚ) / (A005843 (A110566 (2 * (n + 1))).toNat : ℚ)

end

end A145610.P3885437370149214217

namespace A145610

/-- `A051426(2*(n+1))/A005843(A110566(2*(n+1)))` -/
def P3885437370149214217.Spec : Prop :=
  ∀ n, P3885437370149214217.a n = (A145610 (n + 1) : ℚ)

end A145610

/-! ## A145610.P4469271801956610754

`A051451(A065515(2*(n+1)))/A110566(2*(n+1))`
-/

namespace A145610.P4469271801956610754
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051451 (A065515 (2 * (n + 1))).toNat : ℚ) / (A110566 (2 * (n + 1)) : ℚ)

end

end A145610.P4469271801956610754

namespace A145610

/-- `A051451(A065515(2*(n+1)))/A110566(2*(n+1))` -/
def P4469271801956610754.Spec : Prop :=
  ∀ n, P4469271801956610754.a n = (A145610 (n + 1) : ℚ)

end A145610

/-! ## A145610.P9317607996355575859

`A025529(2*(n+1))/A110566(2*(n+1))-A064169(2*(n+1))`
-/

namespace A145610.P9317607996355575859
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025529 (2 * (n + 1)) : ℚ) / (A110566 (2 * (n + 1)) : ℚ) - (A064169 (2 * (n + 1)) : ℚ)

end

end A145610.P9317607996355575859

namespace A145610

/-- `A025529(2*(n+1))/A110566(2*(n+1))-A064169(2*(n+1))` -/
def P9317607996355575859.Spec : Prop :=
  ∀ n, P9317607996355575859.a n = (A145610 (n + 1) : ℚ)

end A145610

/-! ## A145610.P2679014088206452988

`lcm(A002547(2*(n+1)), A175441(2*(n+1)))-A064169(2*(n+1))`
-/

namespace A145610.P2679014088206452988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A002547 (2 * (n + 1))) (A175441 (2 * (n + 1))) : ℤ) - A064169 (2 * (n + 1))

end

end A145610.P2679014088206452988

namespace A145610

/-- `lcm(A002547(2*(n+1)), A175441(2*(n+1)))-A064169(2*(n+1))` -/
def P2679014088206452988.Spec : Prop :=
  ∀ n, P2679014088206452988.a n = A145610 (n + 1)

end A145610

/-! ## A145610.P17594412026963370788

`A213999(A091823(n+1))`
-/

namespace A145610.P17594412026963370788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213999 (A091823 (n + 1)).toNat

end

end A145610.P17594412026963370788

namespace A145610

/-- `A213999(A091823(n+1))` -/
def P17594412026963370788.Spec : Prop :=
  ∀ n, P17594412026963370788.a n = A145610 (n + 1)

end A145610

/-!
# A145611: Numerator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=2.

The programs for A145611, there is no canonical definition to state claims against.
-/

/-! ## A145611.P9576102492673477882

`A145656(2*n+3)`
-/

namespace A145611.P9576102492673477882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145656 (2 * n + 3)

end

end A145611.P9576102492673477882

/-!
# A145612: Denominator of the polynomial A_l(x) = Sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=2.

The programs for A145612, there is no canonical definition to state claims against.
-/

/-! ## A145612.P10599866666571105231

`A000027(A290344(2*(n+1)))*A006519(n+1)`
-/

namespace A145612.P10599866666571105231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A290344 (2 * (n + 1))).toNat * A006519 (n + 1)

end

end A145612.P10599866666571105231

/-! ## A145612.P12073322396540923468

`A000265(A290344(2*n+2))*A006519(n+1)`
-/

namespace A145612.P12073322396540923468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A290344 (2 * n + 2)).toNat * A006519 (n + 1)

end

end A145612.P12073322396540923468

/-! ## A145612.P17587298653481980970

`lcm(A065331(A145638(n+1)), A145632(n+1))`
-/

namespace A145612.P17587298653481980970
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A065331 (A145638 (n + 1)).toNat) (A145632 (n + 1))

end

end A145612.P17587298653481980970

/-!
# A145613: Numerator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=3.

The programs for A145613, there is no canonical definition to state claims against.
-/

/-! ## A145613.P14855177339956810887

`A145658(2*n+3)`
-/

namespace A145613.P14855177339956810887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145658 (2 * n + 3)

end

end A145613.P14855177339956810887

/-! ## A145613.P839469935147298377

`record[Δ[A145658(A099375(n))]]`
-/

namespace A145613.P839469935147298377
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145658 (A099375 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145613.P839469935147298377

/-! ## A145613.P17073849648425141160

`record[A145658(A079886(n+1))]`
-/

namespace A145613.P17073849648425141160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145658 (A079886 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145613.P17073849648425141160

/-! ## A145613.P1513368607156942898

`record[A145658(A133265(n)+1)]`
-/

namespace A145613.P1513368607156942898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145658 (A133265 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145613.P1513368607156942898

/-! ## A145613.P659142818088781711

`record[A145658(A099375(n)+2)]`
-/

namespace A145613.P659142818088781711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145658 (A099375 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145613.P659142818088781711

/-!
# A145614: Denominator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=3.

The programs for A145614, there is no canonical definition to state claims against.
-/

/-! ## A145614.P3230564382300254901

`A145626(n+1)/A111235(A111235(n+1))`
-/

namespace A145614.P3230564382300254901
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145626 (n + 1) : ℚ) / (A111235 (A111235 (n + 1)).toNat : ℚ)

end

end A145614.P3230564382300254901

/-!
# A145615: Numerator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=4.

The programs for A145615, there is no canonical definition to state claims against.
-/

/-! ## A145615.P2390669430169589696

`A145660(2*n+3)`
-/

namespace A145615.P2390669430169589696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145660 (2 * n + 3)

end

end A145615.P2390669430169589696

/-! ## A145615.P17161392745012663634

`record[A145660(xor(1, n+2))]`
-/

namespace A145615.P17161392745012663634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145660 (Nat.xor 1 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145615.P17161392745012663634

/-! ## A145615.P1816642735276253667

`record[Δ[A145660(A099375(n))]]`
-/

namespace A145615.P1816642735276253667
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145660 (A099375 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145615.P1816642735276253667

/-! ## A145615.P5337985388563838393

`record[A145660(A079886(n+1))]`
-/

namespace A145615.P5337985388563838393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145660 (A079886 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145615.P5337985388563838393

/-! ## A145615.P124545029557517809

`record[A145660(A099375(n+1))]`
-/

namespace A145615.P124545029557517809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145660 (A099375 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145615.P124545029557517809

/-!
# A145616: Denominator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=4.

The programs for A145616, there is no canonical definition to state claims against.
-/

/-! ## A145616.P17777678383153850487

`lcm(A145640(n+1), A165053(n!))`
-/

namespace A145616.P17777678383153850487
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A145640 (n + 1)) (A165053 (Nat.factorial n))

end

end A145616.P17777678383153850487

/-! ## A145616.P6482506718856818465

`A115362(n)*A306286(A272743(n))`
-/

namespace A145616.P6482506718856818465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115362 n * A306286 (A272743 n).toNat

end

end A145616.P6482506718856818465

/-! ## A145616.P17924917152869147165

`A000002(A000272(n))*A145640(n+1)`
-/

namespace A145616.P17924917152869147165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (A000272 n).toNat * A145640 (n + 1)

end

end A145616.P17924917152869147165

/-!
# A145617: Numerator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=5.

The programs for A145617, there is no canonical definition to state claims against.
-/

/-! ## A145617.P18208962359277022676

`A145662(2*n+3)`
-/

namespace A145617.P18208962359277022676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145662 (2 * n + 3)

end

end A145617.P18208962359277022676

/-! ## A145617.P9635794374605398716

`record[Δ[A145662(A099375(n))]]`
-/

namespace A145617.P9635794374605398716
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145662 (A099375 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145617.P9635794374605398716

/-! ## A145617.P6196069891754086756

`record[A145662(A079886(n+1))]`
-/

namespace A145617.P6196069891754086756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145662 (A079886 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145617.P6196069891754086756

/-! ## A145617.P3087485471706708285

`record[A145662(A099375(n+1))]`
-/

namespace A145617.P3087485471706708285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145662 (A099375 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145617.P3087485471706708285

/-!
# A145618: Denominator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=5.

The programs for A145618, there is no canonical definition to state claims against.
-/

/-! ## A145618.P3187091692113607242

`gcd(∏[A082781(n+1)], A082688(n+1))`
-/

namespace A145618.P3187091692113607242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082781 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∏ j ∈ Finset.range (n + 1), f1 j) (A082688 (n + 1))

end

end A145618.P3187091692113607242

/-! ## A145618.P5256578904600306828

`gcd(A058312(2*(n+1)), A366603(A168263(n+1)))`
-/

namespace A145618.P5256578904600306828
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A058312 (2 * (n + 1))) (A366603 (A168263 (n + 1)).toNat)

end

end A145618.P5256578904600306828

/-! ## A145618.P10019943260589434890

`A392050(A392044(n))*A392059(2*(n+1))`
-/

namespace A145618.P10019943260589434890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392050 (A392044 n).toNat * A392059 (2 * (n + 1))

end

end A145618.P10019943260589434890

/-!
# A145619: Numerator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=6.

The programs for A145619, there is no canonical definition to state claims against.
-/

/-! ## A145619.P7328476141247288684

`A145664(2*n+3)`
-/

namespace A145619.P7328476141247288684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145664 (2 * n + 3)

end

end A145619.P7328476141247288684

/-! ## A145619.P2293195729662500081

`record[Δ[A145664(A099375(n))]]`
-/

namespace A145619.P2293195729662500081
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145664 (A099375 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145619.P2293195729662500081

/-! ## A145619.P4210704549068399415

`record[A145664(A079886(n+1))]`
-/

namespace A145619.P4210704549068399415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145664 (A079886 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145619.P4210704549068399415

/-! ## A145619.P3545002207658938075

`record[A145664(A133265(n)+1)]`
-/

namespace A145619.P3545002207658938075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145664 (A133265 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145619.P3545002207658938075

/-!
# A145620: Denominator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=6.

The programs for A145620, there is no canonical definition to state claims against.
-/

/-! ## A145620.P11263197767674419081

`2^val(n+1, 2)*A355588(A070111(2*n+1))`
-/

namespace A145620.P11263197767674419081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℤ) * A355588 (A070111 (2 * n + 1)).toNat

end

end A145620.P11263197767674419081

/-! ## A145620.P13840717729444677046

`lcm(A065330(A035077(n)), A072436(n+1))`
-/

namespace A145620.P13840717729444677046
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A065330 (A035077 n).toNat) (A072436 (n + 1))

end

end A145620.P13840717729444677046

/-! ## A145620.P2308247115089756695

`gcd(A008706(A145612(n+1)), A145626(n+1))`
-/

namespace A145620.P2308247115089756695
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008706 (A145612 (n + 1)).toNat) (A145626 (n + 1))

end

end A145620.P2308247115089756695

/-!
# A145621: Numerator of the polynomial A_i(x) = Sum_{d=1..i-1} x^(i-d)/d for index i=2n+1 evaluated at x=7.

The programs for A145621, there is no canonical definition to state claims against.
-/

/-! ## A145621.P15093819136527871679

`A145666(2*n+3)`
-/

namespace A145621.P15093819136527871679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145666 (2 * n + 3)

end

end A145621.P15093819136527871679

/-! ## A145621.P17972979318690074578

`record[Δ[A145666(A099375(n))]]`
-/

namespace A145621.P17972979318690074578
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145666 (A099375 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145621.P17972979318690074578

/-! ## A145621.P10122330436669290170

`record[A145666(A079886(n+1))]`
-/

namespace A145621.P10122330436669290170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145666 (A079886 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145621.P10122330436669290170

/-! ## A145621.P8173098812028532373

`record[A145666(A099375(n+1))]`
-/

namespace A145621.P8173098812028532373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145666 (A099375 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145621.P8173098812028532373

/-!
# A145622: Denominator of the polynomial A_i(x) = Sum_{d=1..i-1} x^(i-d)/d for index i=2n+1 evaluated at x=7.

The programs for A145622, there is no canonical definition to state claims against.
-/

/-! ## A145622.P15449399896865699729

`gcd(A002805(2*(n+1)), A389297(A306505(n)))`
-/

namespace A145622.P15449399896865699729
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002805 (2 * (n + 1))) (A389297 (A306505 n).toNat)

end

end A145622.P15449399896865699729

/-!
# A145624: Denominator of the polynomial A_l(x) = Sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=8.

The programs for A145624, there is no canonical definition to state claims against.
-/

/-! ## A145624.P15180866440924985778

`A030379(A189358(n))*A229726(n)`
-/

namespace A145624.P15180866440924985778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030379 (A189358 n).toNat * A229726 n

end

end A145624.P15180866440924985778

/-! ## A145624.P874193299425288912

`A103755(A251581(n))*A229726(n)`
-/

namespace A145624.P874193299425288912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103755 (A251581 n).toNat * A229726 n

end

end A145624.P874193299425288912

/-! ## A145624.P4286008162162460001

`A122497(A291000(n))*A229726(n)`
-/

namespace A145624.P4286008162162460001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122497 (A291000 n).toNat * A229726 n

end

end A145624.P4286008162162460001

/-!
# A145626: Denominator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=9.

The programs for A145626, there is no canonical definition to state claims against.
-/

/-! ## A145626.P10029616194505096490

`gcd(A007559(A082672(n+1)), A082688(n+1))`
-/

namespace A145626.P10029616194505096490
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007559 (A082672 (n + 1)).toNat) (A082688 (n + 1))

end

end A145626.P10029616194505096490

/-! ## A145626.P9178989758860767136

`lcm(A000265(A145614(n+1)), A145636(n+1))`
-/

namespace A145626.P9178989758860767136
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000265 (A145614 (n + 1)).toNat) (A145636 (n + 1))

end

end A145626.P9178989758860767136

/-! ## A145626.P13036099657391114684

`filter[A128501(2*n), A130853(#)]`
-/

namespace A145626.P13036099657391114684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128501 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A130853 (f1 j).toNat = 1) n)

end

end A145626.P13036099657391114684

/-!
# A145629: Denominator of the polynomial A_l(x) = Sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=10.

The programs for A145629, there is no canonical definition to state claims against.
-/

/-! ## A145629.P5183858268736392578

`A072438(lcm(A145616(n+1), A145620(n+1)))`
-/

namespace A145629.P5183858268736392578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072438 (Int.lcm (A145616 (n + 1)) (A145620 (n + 1)))

end

end A145629.P5183858268736392578

/-!
# A145630: Denominator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=11.

The programs for A145630, there is no canonical definition to state claims against.
-/

/-! ## A145630.P672963218225135436

`A003418(2*(n+1))/A084066(A070767(n+1))`
-/

namespace A145630.P672963218225135436
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003418 (2 * (n + 1)) : ℚ) / (A084066 (A070767 (n + 1)).toNat : ℚ)

end

end A145630.P672963218225135436

/-! ## A145630.P2016116772334403471

`gcd(A003418(2*(n+1)), A036471(A348410(n)))`
-/

namespace A145630.P2016116772334403471
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003418 (2 * (n + 1))) (A036471 (A348410 n).toNat)

end

end A145630.P2016116772334403471

/-! ## A145630.P2467100781767660044

`A003418(A161953(2*(n+1)))/A065031(2*n+1)`
-/

namespace A145630.P2467100781767660044
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003418 (A161953 (2 * (n + 1))).toNat : ℚ) / (A065031 (2 * n + 1) : ℚ)

end

end A145630.P2467100781767660044

/-!
# A145632: Denominator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=12.

The programs for A145632, there is no canonical definition to state claims against.
-/

/-! ## A145632.P15059913211302724950

`gcd(A023545(A145612(n+1)), A145620(n+1))`
-/

namespace A145632.P15059913211302724950
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A023545 (A145612 (n + 1)).toNat) (A145620 (n + 1))

end

end A145632.P15059913211302724950

/-! ## A145632.P3981989018803686815

`gcd(A026741(A145612(n+1)), A145626(n+1))`
-/

namespace A145632.P3981989018803686815
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026741 (A145612 (n + 1)).toNat) (A145626 (n + 1))

end

end A145632.P3981989018803686815

/-! ## A145632.P7018291873937303329

`A038502(gcd(A145612(n+1), A145616(n+1)))`
-/

namespace A145632.P7018291873937303329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038502 (Int.gcd (A145612 (n + 1)) (A145616 (n + 1)))

end

end A145632.P7018291873937303329

/-!
# A145634: Denominator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=13.

The programs for A145634, there is no canonical definition to state claims against.
-/

/-! ## A145634.P16470560466222204190

`A002805(∑{e}[A208146(n+1), #])`
-/

namespace A145634.P16470560466222204190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208146 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002805 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A145634.P16470560466222204190

/-!
# A145636: Denominator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=15.

The programs for A145636, there is no canonical definition to state claims against.
-/

/-! ## A145636.P16895200938905238464

`gcd(∏[A082783(n+1)], A082688(n+1))`
-/

namespace A145636.P16895200938905238464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082783 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∏ j ∈ Finset.range (n + 1), f1 j) (A082688 (n + 1))

end

end A145636.P16895200938905238464

/-! ## A145636.P2712950960345696447

`gcd(A000027(A145618(n+1)), A145626(n+1))`
-/

namespace A145636.P2712950960345696447
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (A145618 (n + 1)).toNat) (A145626 (n + 1))

end

end A145636.P2712950960345696447

/-! ## A145636.P9231805477387910525

`gcd(A016743(A145620(n+1)), A145618(n+1))`
-/

namespace A145636.P9231805477387910525
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A016743 (A145620 (n + 1)).toNat) (A145618 (n + 1))

end

end A145636.P9231805477387910525

/-!
# A145638: Denominator the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=14.

The programs for A145638, there is no canonical definition to state claims against.
-/

/-! ## A145638.P7114102246702231461

`A318509(A034496(n))`
-/

namespace A145638.P7114102246702231461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318509 (A034496 n).toNat

end

end A145638.P7114102246702231461

/-! ## A145638.P13328936622813722405

`A106608(lcm(n+1, A025547(n+1)))`
-/

namespace A145638.P13328936622813722405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106608 (Int.lcm (n + 1 : ℤ) (A025547 (n + 1)))

end

end A145638.P13328936622813722405

/-!
# A145640: Denominator of the polynomial A_l(x) = sum_{d=1..l-1} x^(l-d)/d for index l=2n+1 evaluated at x=16.

The programs for A145640, there is no canonical definition to state claims against.
-/

/-! ## A145640.P10435699872606307176

`gcd(A001147(A132576(n+1)), A145610(n+1))`
-/

namespace A145640.P10435699872606307176
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001147 (A132576 (n + 1)).toNat) (A145610 (n + 1))

end

end A145640.P10435699872606307176

/-! ## A145640.P6614079426128588332

`lcm(A000265(A145616(n+1)), A052468(n+1))`
-/

namespace A145640.P6614079426128588332
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000265 (A145616 (n + 1)).toNat) (A052468 (n + 1))

end

end A145640.P6614079426128588332

/-!
# A145641: Numbers whose binary representation is the concatenation of n 1's, n 0's and n 1's.

The programs for A145641, the canonical program `A145641.P7937718060023487315` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145641 has offset 1).

The definition of A145641 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145641.P4266727765764758023

`ogf((5-24x+40x^2)/(1-15x+70x^2-120x^3+64x^4))`
-/

namespace A145641.P4266727765764758023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -24, 40] [1, -15, 70, -120, 64] n

end

end A145641.P4266727765764758023

namespace A145641

/-- `ogf((5-24x+40x^2)/(1-15x+70x^2-120x^3+64x^4))` -/
def P4266727765764758023.Spec : Prop :=
  ∀ n, P4266727765764758023.a n = A145641 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4266727765764758023.correct : P4266727765764758023.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145641, Nat.add_sub_cancel, A145641.P4266727765764758023.a, A145641.P7937718060023487315.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A145641

/-! ## A145641.P7937718060023487315

`(2^(n+1)-1)*(2^(2*(n+1))+1)`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145641

/-- `(2^(n+1)-1)*(2^(2*(n+1))+1)` -/
def P7937718060023487315.Spec : Prop :=
  ∀ n, P7937718060023487315.a n = A145641 (n + 1)

theorem P7937718060023487315.correct : P7937718060023487315.Spec := by
  intro n
  simp only [A145641, Nat.add_sub_cancel]

end A145641

/-! ## A145641.P7086951745146429235

`A059409(1+n)+∑[2^n]`
-/

namespace A145641.P7086951745146429235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059409 (1 + n) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A145641.P7086951745146429235

namespace A145641

/-- `A059409(1+n)+∑[2^n]` -/
def P7086951745146429235.Spec : Prop :=
  ∀ n, P7086951745146429235.a n = A145641 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7086951745146429235.correct : P7086951745146429235.Spec := by
  sequence_tactic Tactics.window7_closers_references [A145641] [A145641.P7086951745146429235.f1, A145641.P7086951745146429235.a, A145641.P7937718060023487315.a] [A059409, A059409.P13303064921923202936.a]

end A145641

/-! ## A145641.P3067018080822125967

`lcm(∑[2^n], A000051(2*(n+1)))`
-/

namespace A145641.P3067018080822125967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A000051 (2 * (n + 1)))

end

end A145641.P3067018080822125967

namespace A145641

/-- `lcm(∑[2^n], A000051(2*(n+1)))` -/
def P3067018080822125967.Spec : Prop :=
  ∀ n, (P3067018080822125967.a n : ℤ) = A145641 (n + 1)

end A145641

/-! ## A145641.P12011341339228965111

`(A282417(2*n+1)+1)*2^(n+1)-1`
-/

namespace A145641.P12011341339228965111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A282417 (2 * n + 1) + 1) * (2 ^ (n + 1) : ℤ) - 1

end

end A145641.P12011341339228965111

namespace A145641

/-- `(A282417(2*n+1)+1)*2^(n+1)-1` -/
def P12011341339228965111.Spec : Prop :=
  ∀ n, P12011341339228965111.a n = A145641 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P12011341339228965111.correct : P12011341339228965111.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A145641] [A145641.P12011341339228965111.a, A145641.P7937718060023487315.a] [A282417, A282417.P1547961641862508463.a, A052551, A052551.P12451787209951696191.a, A072345, A072345.P14018415858760845876.a]

end A145641

/-! ## A145641.P12578816297559397334

`record[A020737(n)*A077896(n)]`
-/

namespace A145641.P12578816297559397334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020737 n * A077896 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145641.P12578816297559397334

namespace A145641

/-- `record[A020737(n)*A077896(n)]` -/
def P12578816297559397334.Spec : Prop :=
  ∀ n, P12578816297559397334.a n = A145641 (n + 1)

end A145641

/-! ## A145641.P2999222315799741024

`lcm(A020737(2*n), A126646(n))`
-/

namespace A145641.P2999222315799741024
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020737 (2 * n)) (A126646 n)

end

end A145641.P2999222315799741024

namespace A145641

/-- `lcm(A020737(2*n), A126646(n))` -/
def P2999222315799741024.Spec : Prop :=
  ∀ n, (P2999222315799741024.a n : ℤ) = A145641 (n + 1)

end A145641

/-! ## A145641.P1610028856960267361

`lcm(∑[A000079(n)], A052539(n+1))`
-/

namespace A145641.P1610028856960267361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (∑ j ∈ Finset.range (n + 1), f1 j) (A052539 (n + 1))

end

end A145641.P1610028856960267361

namespace A145641

/-- `lcm(∑[A000079(n)], A052539(n+1))` -/
def P1610028856960267361.Spec : Prop :=
  ∀ n, (P1610028856960267361.a n : ℤ) = A145641 (n + 1)

end A145641

/-! ## A145641.P16423357619413491670

`A074603(n+1)-A052539(n+1)`
-/

namespace A145641.P16423357619413491670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074603 (n + 1) - A052539 (n + 1)

end

end A145641.P16423357619413491670

namespace A145641

/-- `A074603(n+1)-A052539(n+1)` -/
def P16423357619413491670.Spec : Prop :=
  ∀ n, P16423357619413491670.a n = A145641 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16423357619413491670.correct : P16423357619413491670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145641] [A145641.P16423357619413491670.a, A145641.P7937718060023487315.a] [A052539, A052539.P3422248518252475595.a, A074603, A074603.P11349206355285757590.a]

end A145641

/-! ## A145641.P17889358175054789220

`A155592(n+1)-A000079(n+1)²`
-/

namespace A145641.P17889358175054789220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155592 (n + 1) - A000079 (n + 1) ^ 2

end

end A145641.P17889358175054789220

namespace A145641

/-- `A155592(n+1)-A000079(n+1)²` -/
def P17889358175054789220.Spec : Prop :=
  ∀ n, P17889358175054789220.a n = A145641 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17889358175054789220.correct : P17889358175054789220.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145641] [A145641.P17889358175054789220.a, A145641.P7937718060023487315.a] [A000079, A000079.P10855139691139572931.a, A155592, A155592.P5195456742387795530.a]

end A145641

/-! ## A145641.P13205016499677882189

`A060242(n+1)+A000225(n+2)-1`
-/

namespace A145641.P13205016499677882189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060242 (n + 1) + (A000225 (n + 2) - 1)

end

end A145641.P13205016499677882189

namespace A145641

/-- `A060242(n+1)+A000225(n+2)-1` -/
def P13205016499677882189.Spec : Prop :=
  ∀ n, P13205016499677882189.a n = A145641 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13205016499677882189.correct : P13205016499677882189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145641] [A145641.P13205016499677882189.a, A145641.P7937718060023487315.a] [A000225, A000225.P6535533121115206393.a, A060242, A060242.P628711798503248840.a]

end A145641

/-! ## A145641.P11691439560962021822

`A000079(n+1)*A020515(n+1)-1`
-/

namespace A145641.P11691439560962021822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A020515 (n + 1) - 1

end

end A145641.P11691439560962021822

namespace A145641

/-- `A000079(n+1)*A020515(n+1)-1` -/
def P11691439560962021822.Spec : Prop :=
  ∀ n, P11691439560962021822.a n = A145641 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11691439560962021822.correct : P11691439560962021822.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145641] [A145641.P11691439560962021822.a, A145641.P7937718060023487315.a] [A000079, A000079.P10855139691139572931.a, A020515, A020515.P9986950794544563724.a]

end A145641

/-! ## A145641.P4982859289926909387

`A060242(n+1)+2*A000225(n+1)`
-/

namespace A145641.P4982859289926909387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060242 (n + 1) + 2 * A000225 (n + 1)

end

end A145641.P4982859289926909387

namespace A145641

/-- `A060242(n+1)+2*A000225(n+1)` -/
def P4982859289926909387.Spec : Prop :=
  ∀ n, P4982859289926909387.a n = A145641 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4982859289926909387.correct : P4982859289926909387.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145641] [A145641.P4982859289926909387.a, A145641.P7937718060023487315.a] [A000225, A000225.P6535533121115206393.a, A060242, A060242.P628711798503248840.a]

end A145641

/-! ## A145641.P8980883279855693808

`A034496(n+1)-2*A052539(n+1)`
-/

namespace A145641.P8980883279855693808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034496 (n + 1) - 2 * A052539 (n + 1)

end

end A145641.P8980883279855693808

namespace A145641

/-- `A034496(n+1)-2*A052539(n+1)` -/
def P8980883279855693808.Spec : Prop :=
  ∀ n, P8980883279855693808.a n = A145641 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8980883279855693808.correct : P8980883279855693808.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145641] [A145641.P8980883279855693808.a, A145641.P7937718060023487315.a] [A034496, A034496.P2641262732449208046.a, A052539, A052539.P3422248518252475595.a]

end A145641

/-! ## A145641.P10056484368103045587

`A000225(n+1)+A000079(n)*A059153(n)`
-/

namespace A145641.P10056484368103045587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) + A000079 n * A059153 n

end

end A145641.P10056484368103045587

namespace A145641

/-- `A000225(n+1)+A000079(n)*A059153(n)` -/
def P10056484368103045587.Spec : Prop :=
  ∀ n, P10056484368103045587.a n = A145641 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10056484368103045587.correct : P10056484368103045587.Spec := by
  intro n
  simp only [A145641, Nat.add_sub_cancel, A145641.P10056484368103045587.a, A145641.P7937718060023487315.a, A000079, A000079.P10855139691139572931.a, A000225, A000225.P6535533121115206393.a, A059153, A059153.P18154160339219698843.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A145641

/-! ## A145641.P14244794000272584199

`A147538(n+1)+A147538(n+1)+A000225(n+1)`
-/

namespace A145641.P14244794000272584199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147538 (n + 1) + (A147538 (n + 1) + A000225 (n + 1))

end

end A145641.P14244794000272584199

namespace A145641

/-- `A147538(n+1)+A147538(n+1)+A000225(n+1)` -/
def P14244794000272584199.Spec : Prop :=
  ∀ n, P14244794000272584199.a n = A145641 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14244794000272584199.correct : P14244794000272584199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145641] [A145641.P14244794000272584199.a, A145641.P7937718060023487315.a] [A000225, A000225.P6535533121115206393.a, A147538, A147538.P3948891018729714867.a]

end A145641

/-! ## A145641.P16494630037739175590

`A000225(n+1)+A062395(n+1)-A052539(n+1)`
-/

namespace A145641.P16494630037739175590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) + (A062395 (n + 1) - A052539 (n + 1))

end

end A145641.P16494630037739175590

namespace A145641

/-- `A000225(n+1)+A062395(n+1)-A052539(n+1)` -/
def P16494630037739175590.Spec : Prop :=
  ∀ n, P16494630037739175590.a n = A145641 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16494630037739175590.correct : P16494630037739175590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145641] [A145641.P16494630037739175590.a, A145641.P7937718060023487315.a] [A000225, A000225.P6535533121115206393.a, A052539, A052539.P3422248518252475595.a, A062395, A062395.P18355041700075076809.a]

end A145641

/-! ## A145641.P10464516911283583756

`A000225(n+1)+A155592(n+1)-A099393(n+1)`
-/

namespace A145641.P10464516911283583756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) + (A155592 (n + 1) - A099393 (n + 1))

end

end A145641.P10464516911283583756

namespace A145641

/-- `A000225(n+1)+A155592(n+1)-A099393(n+1)` -/
def P10464516911283583756.Spec : Prop :=
  ∀ n, P10464516911283583756.a n = A145641 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10464516911283583756.correct : P10464516911283583756.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145641] [A145641.P10464516911283583756.a, A145641.P7937718060023487315.a] [A000225, A000225.P6535533121115206393.a, A099393, A099393.P9893508864860866410.a, A155592, A155592.P5195456742387795530.a]

end A145641

/-! ## A145641.P13954811438636394053

`A000225(n+1)+A000225(n+1)*A000302(n+1)`
-/

namespace A145641.P13954811438636394053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) + A000225 (n + 1) * A000302 (n + 1)

end

end A145641.P13954811438636394053

namespace A145641

/-- `A000225(n+1)+A000225(n+1)*A000302(n+1)` -/
def P13954811438636394053.Spec : Prop :=
  ∀ n, P13954811438636394053.a n = A145641 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13954811438636394053.correct : P13954811438636394053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145641] [A145641.P13954811438636394053.a, A145641.P7937718060023487315.a] [A000225, A000225.P6535533121115206393.a, A000302, A000302.P5166485833484575275.a]

end A145641

/-! ## A145641.P5274116771125715912

`A000225(n+1)+A000079(n+1)*A020522(n+1)`
-/

namespace A145641.P5274116771125715912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) + A000079 (n + 1) * A020522 (n + 1)

end

end A145641.P5274116771125715912

namespace A145641

/-- `A000225(n+1)+A000079(n+1)*A020522(n+1)` -/
def P5274116771125715912.Spec : Prop :=
  ∀ n, P5274116771125715912.a n = A145641 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5274116771125715912.correct : P5274116771125715912.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145641] [A145641.P5274116771125715912.a, A145641.P7937718060023487315.a] [A000079, A000079.P10855139691139572931.a, A000225, A000225.P6535533121115206393.a, A020522, A020522.P10227953348410881457.a]

end A145641

/-!
# A145642: Cubefree part of n!.

The programs for A145642, the canonical program `A145642.P7677048617916036936` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145642 has offset 1).

The definition of A145642 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A050985, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A145642.P9637145463076225213

`(n+1)!/A248762(n+1)`
-/

namespace A145642.P9637145463076225213
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℚ) / (A248762 (n + 1) : ℚ)

end

end A145642.P9637145463076225213

namespace A145642

/-- `(n+1)!/A248762(n+1)` -/
def P9637145463076225213.Spec : Prop :=
  ∀ n, P9637145463076225213.a n = (A145642 (n + 1) : ℚ)

end A145642

/-! ## A145642.P5718057292627664432

`(n+1)!/A248763(n+1)^3`
-/

namespace A145642.P5718057292627664432
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℚ) / (A248763 (n + 1) ^ 3 : ℚ)

end

end A145642.P5718057292627664432

namespace A145642

/-- `(n+1)!/A248763(n+1)^3` -/
def P5718057292627664432.Spec : Prop :=
  ∀ n, P5718057292627664432.a n = (A145642 (n + 1) : ℚ)

end A145642

/-! ## A145642.P7677048617916036936

`A050985(A000142(n+1))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A145642

/-- `A050985(A000142(n+1))` -/
def P7677048617916036936.Spec : Prop :=
  ∀ n, P7677048617916036936.a n = A145642 (n + 1)

theorem P7677048617916036936.correct : P7677048617916036936.Spec := by
  intro n
  simp only [A145642, Nat.add_sub_cancel]

end A145642

/-! ## A145642.P270667785973254072

`A248764(n+1)/A248762(n+1)*A248766(n+1)`
-/

namespace A145642.P270667785973254072
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248764 (n + 1) : ℚ) / (A248762 (n + 1) : ℚ) * (A248766 (n + 1) : ℚ)

end

end A145642.P270667785973254072

namespace A145642

/-- `A248764(n+1)/A248762(n+1)*A248766(n+1)` -/
def P270667785973254072.Spec : Prop :=
  ∀ n, P270667785973254072.a n = (A145642 (n + 1) : ℚ)

end A145642

/-! ## A145642.P3249294667891827423

`A000142(n+1)/A248762(n+1)`
-/

namespace A145642.P3249294667891827423
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 (n + 1) : ℚ) / (A248762 (n + 1) : ℚ)

end

end A145642.P3249294667891827423

namespace A145642

/-- `A000142(n+1)/A248762(n+1)` -/
def P3249294667891827423.Spec : Prop :=
  ∀ n, P3249294667891827423.a n = (A145642 (n + 1) : ℚ)

end A145642

/-! ## A145642.P1076898280246528805

`A248779(∑[n+1]+2)`
-/

namespace A145642.P1076898280246528805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248779 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A145642.P1076898280246528805

namespace A145642

/-- `A248779(∑[n+1]+2)` -/
def P1076898280246528805.Spec : Prop :=
  ∀ n, P1076898280246528805.a n = A145642 (n + 1)

end A145642

/-!
# A145643: Cubefree part of n!!.

The programs for A145643, the canonical program `A145643.P5565039089606067867` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145643 has offset 1).

The definition of A145643 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A050985, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A145643.P5565039089606067867

`A050985(A006882(n+1))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A145643

/-- `A050985(A006882(n+1))` -/
def P5565039089606067867.Spec : Prop :=
  ∀ n, P5565039089606067867.a n = A145643 (n + 1)

theorem P5565039089606067867.correct : P5565039089606067867.Spec := by
  intro n
  simp only [A145643, Nat.add_sub_cancel]

end A145643

/-! ## A145643.P9788404188297086840

`A050985((n+1)*a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A145643.P9788404188297086840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A050985 ((n + 1 : ℤ) * a (n - 2)).toNat

end

end A145643.P9788404188297086840

namespace A145643

/-- `A050985((n+1)*a(n-2))` -/
def P9788404188297086840.Spec : Prop :=
  ∀ n, P9788404188297086840.a n = A145643 (n + 1)

end A145643

/-!
# A145644: Cubefree part of 10^n.

The programs for A145644, the canonical program `A145644.P2867390009126792975` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145644 has offset 0).

The definition of A145644 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145644.P2867390009126792975

`10^(n%3)`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145644

/-- `10^(n%3)` -/
def P2867390009126792975.Spec : Prop :=
  ∀ n, (P2867390009126792975.a n : ℤ) = A145644 n

theorem P2867390009126792975.correct : P2867390009126792975.Spec := by
  intro n
  simp only [A145644]

end A145644

/-!
# A145645: Numbers k such that (binary weight of k)/(length of binary representation of k) equals 1/3.

The programs for A145645, the canonical program `A145645.P239735135967047320` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145645 has offset 1).

The definition of A145645 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 199 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A145645.P239735135967047320

`eq[A000120(n), A037861(n)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A145645

/-- `eq[A000120(n), A037861(n)]` -/
def P239735135967047320.Spec : Prop :=
  ∀ n, (P239735135967047320.a n : ℤ) = A145645 (n + 1)

theorem P239735135967047320.correct : P239735135967047320.Spec := by
  intro n
  simp only [A145645, Nat.add_sub_cancel]

end A145645

/-! ## A145645.P2479696050676924191

`eq[log2(A001316(n)), A037861(n)]`
-/

namespace A145645.P2479696050676924191
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A001316 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℝ)) n

end

end A145645.P2479696050676924191

namespace A145645

/-- `eq[log2(A001316(n)), A037861(n)]` -/
def P2479696050676924191.Spec : Prop :=
  ∀ n, (P2479696050676924191.a n : ℤ) = A145645 (n + 1)

end A145645

/-! ## A145645.P11639983878592349210

`eq[log2(A102376(n)), A023416(n)]`
-/

namespace A145645.P11639983878592349210
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A102376 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℝ)) n

end

end A145645.P11639983878592349210

namespace A145645

/-- `eq[log2(A102376(n)), A023416(n)]` -/
def P11639983878592349210.Spec : Prop :=
  ∀ n, (P11639983878592349210.a n : ℤ) = A145645 (n + 1)

end A145645

/-! ## A145645.P13780904547227343716

`eq[dr(A007088(n)), A037861(n)]`
-/

namespace A145645.P13780904547227343716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A007088 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A145645.P13780904547227343716

namespace A145645

/-- `eq[dr(A007088(n)), A037861(n)]` -/
def P13780904547227343716.Spec : Prop :=
  ∀ n, (P13780904547227343716.a n : ℤ) = A145645 (n + 1)

end A145645

/-! ## A145645.P648015238268795158

`eq[3*n-A004134(n), A037861(n)]`
-/

namespace A145645.P648015238268795158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - A004134 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A145645.P648015238268795158

namespace A145645

/-- `eq[3*n-A004134(n), A037861(n)]` -/
def P648015238268795158.Spec : Prop :=
  ∀ n, (P648015238268795158.a n : ℤ) = A145645 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P648015238268795158.correct : P648015238268795158.Spec := by
  intro n
  simp only [A145645, Nat.add_sub_cancel, A145645.P648015238268795158.f1, A145645.P648015238268795158.f2, A145645.P648015238268795158.a, A145645.P239735135967047320.f1, A145645.P239735135967047320.f2, A145645.P239735135967047320.a, A000120, A000120.P2816527436160941581.a, A004134, A004134.P15858984416175637375.a, A037861, A037861.P603769739827553154.a, A005187, A005187.P3874015513960485494.a, A023416, A023416.P8124303482289229133.a, A070939, A070939.P14677302147902843740.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A145645

/-! ## A145645.P11434407126610835718

`eq[A001414(A001316(n)), A023416(n)]`
-/

namespace A145645.P11434407126610835718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A001316 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A145645.P11434407126610835718

namespace A145645

/-- `eq[A001414(A001316(n)), A023416(n)]` -/
def P11434407126610835718.Spec : Prop :=
  ∀ n, (P11434407126610835718.a n : ℤ) = A145645 (n + 1)

end A145645

/-! ## A145645.P16020478080556728659

`eq[A005843(A000120(n)), A023416(n)]`
-/

namespace A145645.P16020478080556728659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A000120 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A145645.P16020478080556728659

namespace A145645

/-- `eq[A005843(A000120(n)), A023416(n)]` -/
def P16020478080556728659.Spec : Prop :=
  ∀ n, (P16020478080556728659.a n : ℤ) = A145645 (n + 1)

end A145645

/-! ## A145645.P14099096866911623451

`eq[A004277(A023416(n)), A056791(n)]`
-/

namespace A145645.P14099096866911623451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A023416 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056791 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A145645.P14099096866911623451

namespace A145645

/-- `eq[A004277(A023416(n)), A056791(n)]` -/
def P14099096866911623451.Spec : Prop :=
  ∀ n, (P14099096866911623451.a n : ℤ) = A145645 (n + 1)

end A145645

/-! ## A145645.P6591122360103923943

`eq[A001222(A001316(2*n)), A037861(n)]`
-/

namespace A145645.P6591122360103923943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A001316 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A145645.P6591122360103923943

namespace A145645

/-- `eq[A001222(A001316(2*n)), A037861(n)]` -/
def P6591122360103923943.Spec : Prop :=
  ∀ n, (P6591122360103923943.a n : ℤ) = A145645 (n + 1)

end A145645

/-!
# A145646: Wavelength (in ångströms) of the series limit of the Hydrogen spectrum for main quantum number n.

The programs for A145646, the canonical program `A145646.P5341098854746392983` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145646 has offset 1).

The definition of A145646 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A145646.P5341098854746392983

`ogf((911+912x+910x^2+913x^3-x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145646

/-- `ogf((911+912x+910x^2+913x^3-x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))` -/
def P5341098854746392983.Spec : Prop :=
  ∀ n, P5341098854746392983.a n = A145646 (n + 1)

theorem P5341098854746392983.correct : P5341098854746392983.Spec := by
  intro n
  simp only [A145646, Nat.add_sub_cancel]

end A145646

/-!
# A145647: First differences of A145646.

The programs for A145647, the canonical program `A145647.P4963004574540599105` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145647 has offset 1).

The definition of A145647 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A145647.P4963004574540599105

`Δ[A145646(1+n)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A145647

/-- `Δ[A145646(1+n)]` -/
def P4963004574540599105.Spec : Prop :=
  ∀ n, P4963004574540599105.a n = A145647 (n + 1)

theorem P4963004574540599105.correct : P4963004574540599105.Spec := by
  intro n
  simp only [A145647, Nat.add_sub_cancel]

end A145647

/-! ## A145647.P13409039391699927380

`A145646(n+2)-A145646(n+1)`
-/

namespace A145647.P13409039391699927380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145646 (n + 2) - A145646 (n + 1)

end

end A145647.P13409039391699927380

namespace A145647

/-- `A145646(n+2)-A145646(n+1)` -/
def P13409039391699927380.Spec : Prop :=
  ∀ n, P13409039391699927380.a n = A145647 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P13409039391699927380.correct : P13409039391699927380.Spec := by
  intro n
  simp only [A145647, Nat.add_sub_cancel, A145647.P13409039391699927380.a, A145647.P4963004574540599105.f1, A145647.P4963004574540599105.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A145647

/-!
# A145648: Weight distribution of [42,21,10] binary extended quadratic-residue (or QR) code.

The programs for A145648, there is no canonical definition to state claims against.
-/

/-! ## A145648.P8441837577580307312

`A171397(C(ceil(2/acot(n)²), 10*n))`
-/

namespace A145648.P8441837577580307312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171397 (Nat.choose ⌈2 / SequenceMachineLib.acot (n : ℝ) ^ 2⌉.toNat (10 * n))

end

end A145648.P8441837577580307312

/-! ## A145648.P8480604689320569335

`A209065(a(n-1)+n)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=0`
-/

namespace A145648.P8480604689320569335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0, 0] fun n a =>
  A209065 (a (n - 1) + (n : ℤ)).toNat

end

end A145648.P8480604689320569335

/-!
# A145649: Characteristic function of the lucky numbers.

The programs for A145649, there is no canonical definition to state claims against.
-/

/-! ## A145649.P11784793407282925708

`char[A377775(n)-1]`
-/

namespace A145649.P11784793407282925708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377775 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A145649.P11784793407282925708

/-! ## A145649.P13963281476415159964

`A068309(1+n)%2`
-/

namespace A145649.P13963281476415159964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A068309 (1 + n)) 2

end

end A145649.P13963281476415159964

/-! ## A145649.P8287988560173236109

`A257690(1+n)%2`
-/

namespace A145649.P8287988560173236109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257690 (1 + n)) 2

end

end A145649.P8287988560173236109

/-! ## A145649.P4856018860056843783

`A257725(1+n)%2`
-/

namespace A145649.P4856018860056843783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257725 (1 + n)) 2

end

end A145649.P4856018860056843783

/-! ## A145649.P8633335731597023224

`and(1, A068309(n+1))`
-/

namespace A145649.P8633335731597023224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A068309 (n + 1))

end

end A145649.P8633335731597023224

/-! ## A145649.P9544042746434583156

`and(1, A257725(n+1))`
-/

namespace A145649.P9544042746434583156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A257725 (n + 1))

end

end A145649.P9544042746434583156

/-! ## A145649.P4999037268494851879

`floor(acot(A260437(n+1)))`
-/

namespace A145649.P4999037268494851879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A260437 (n + 1) : ℝ)⌋

end

end A145649.P4999037268494851879

/-! ## A145649.P11140096788390030934

`floor(acot(A264940(n+1)))`
-/

namespace A145649.P11140096788390030934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A264940 (n + 1) : ℝ)⌋

end

end A145649.P11140096788390030934

/-! ## A145649.P2544765513656220188

`round(acot(A260429(n+1)))`
-/

namespace A145649.P2544765513656220188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (A260429 (n + 1) : ℝ))

end

end A145649.P2544765513656220188

/-! ## A145649.P16138316686926006824

`Δ[fp[A000959(n+1)]]`
-/

namespace A145649.P16138316686926006824
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A145649.P16138316686926006824

/-! ## A145649.P8063197197371215296

`char[fp[A260438(n+1)]]`
-/

namespace A145649.P8063197197371215296
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260438 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A145649.P8063197197371215296

/-! ## A145649.P11195729419875259343

`C(2, A265859(n+1)+2)`
-/

namespace A145649.P11195729419875259343
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A265859 (n + 1) + 2).toNat

end

end A145649.P11195729419875259343

/-! ## A145649.P3809157154303129275

`A000035(A068309(n+1))`
-/

namespace A145649.P3809157154303129275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A068309 (n + 1)).toNat

end

end A145649.P3809157154303129275

/-! ## A145649.P13796312261559886290

`A000007(A260437(n+1))`
-/

namespace A145649.P13796312261559886290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A260437 (n + 1)).toNat

end

end A145649.P13796312261559886290

/-! ## A145649.P8731467114339486720

`A096271(C(4, A264940(n+1)))`
-/

namespace A145649.P8731467114339486720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096271 (Nat.choose 4 (A264940 (n + 1)).toNat)

end

end A145649.P8731467114339486720

/-! ## A145649.P15965933727336316329

`and(A059841(n), A257690(n+1))`
-/

namespace A145649.P15965933727336316329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A059841 n) (A257690 (n + 1))

end

end A145649.P15965933727336316329

/-! ## A145649.P7255104706961455441

`A002850(n+1)+A002850(n+1)-A068309(n+1)`
-/

namespace A145649.P7255104706961455441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002850 (n + 1) + A002850 (n + 1) - A068309 (n + 1)

end

end A145649.P7255104706961455441

/-! ## A145649.P10798624304460442617

`(A260438(n+1)-A265859(n+1))/A260438(n+1)`
-/

namespace A145649.P10798624304460442617
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A260438 (n + 1) - A265859 (n + 1) : ℚ) / (A260438 (n + 1) : ℚ)

end

end A145649.P10798624304460442617

/-! ## A145649.P596120981028361070

`char[fp[A109497(n)]]`
-/

namespace A145649.P596120981028361070
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109497 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A145649.P596120981028361070

/-!
# A145650: Linking prime for the first and second member of maximal chains of primes that have at least three members.

The programs for A145650, there is no canonical definition to state claims against.
-/

/-! ## A145650.P16649597630707890040

`A119487(eq[A001511(n+2), A209628(n+1)])`
-/

namespace A145650.P16649597630707890040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209628 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119487 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A145650.P16649597630707890040

/-!
# A145652: a(1)=1. a(n) = the largest integer such that the finite sequence (a(n-1),a(n-2),...a(n-a(n))) occurs somewhere as a subsequence in the finite sequence (a(1),a(2),...,a(n-1)).

The programs for A145652, there is no canonical definition to state claims against.
-/

/-! ## A145652.P2478048238298064621

`A120221(A331595(n+1)+A002121(n))`
-/

namespace A145652.P2478048238298064621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120221 (A331595 (n + 1) + A002121 n).toNat

end

end A145652.P2478048238298064621

/-!
# A145653: a(n) = the length of the longest substring of digits that occurs both in the binary representation of the n-th prime and in the binary representation of the (n+1)th prime.

The programs for A145653, there is no canonical definition to state claims against.
-/

/-! ## A145653.P12640652444806416505

`A089643(A218138(n)+n)`
-/

namespace A145653.P12640652444806416505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089643 (A218138 n + (n : ℤ)).toNat

end

end A145653.P12640652444806416505

/-!
# A145654: Partial sums of A000918, starting from index 1.

The programs for A145654, the canonical program `A145654.P7427582297389313429` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145654 has offset 1).

The definition of A145654 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145654.P11904234728971820159

`ogf(2x/(1-4x+5x^2-2x^3))`
-/

namespace A145654.P11904234728971820159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -4, 5, -2] n

end

end A145654.P11904234728971820159

namespace A145654

/-- `ogf(2x/(1-4x+5x^2-2x^3))` -/
def P11904234728971820159.Spec : Prop :=
  ∀ n, P11904234728971820159.a n = A145654 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P11904234728971820159.correct : P11904234728971820159.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145654, Nat.add_sub_cancel, A145654.P11904234728971820159.a, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 2] [1, -4, 5, -2] [1] [1, -4, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A145654

/-! ## A145654.P7427582297389313429

`A005803(n+2)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A145654

/-- `A005803(n+2)` -/
def P7427582297389313429.Spec : Prop :=
  ∀ n, P7427582297389313429.a n = A145654 (n + 1)

theorem P7427582297389313429.correct : P7427582297389313429.Spec := by
  intro n
  simp only [A145654, Nat.add_sub_cancel]

end A145654

/-! ## A145654.P6411442926813957152

`2*A000295(n+1)`
-/

namespace A145654.P6411442926813957152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000295 (n + 1)

end

end A145654.P6411442926813957152

namespace A145654

/-- `2*A000295(n+1)` -/
def P6411442926813957152.Spec : Prop :=
  ∀ n, P6411442926813957152.a n = A145654 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6411442926813957152.correct : P6411442926813957152.Spec := by
  intro n
  simp only [A145654, Nat.add_sub_cancel, A145654.P6411442926813957152.a, A145654.P7427582297389313429.a, A000295, A000295.P9955939544913215267.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A145654

/-! ## A145654.P11956850819021328008

`∑[∑[2^n]-1]`
-/

namespace A145654.P11956850819021328008
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145654.P11956850819021328008

namespace A145654

/-- `∑[∑[2^n]-1]` -/
def P11956850819021328008.Spec : Prop :=
  ∀ n, P11956850819021328008.a n = A145654 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11956850819021328008.correct : P11956850819021328008.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145654] [A145654.P11956850819021328008.f2, A145654.P11956850819021328008.f1, A145654.P11956850819021328008.a, A145654.P7427582297389313429.a] [A005803, A005803.P14873078838690914956.a]

end A145654

/-! ## A145654.P4718534233268871913

`2*(a(n-1)+n)` with `a(0)=0`
-/

namespace A145654.P4718534233268871913
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  2 * (a (n - 1) + n)

end

end A145654.P4718534233268871913

namespace A145654

/-- `2*(a(n-1)+n)` -/
def P4718534233268871913.Spec : Prop :=
  ∀ n, (P4718534233268871913.a n : ℤ) = A145654 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P4718534233268871913.correct : P4718534233268871913.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A145654, Nat.add_sub_cancel, A145654.P4718534233268871913.a, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A145654, Nat.add_sub_cancel, A145654.P4718534233268871913.a, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A145654

/-! ## A145654.P17997787255158041928

`∑[lcm(2, a(n-1)+1)]` with `a(0)=0`
-/

namespace A145654.P17997787255158041928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.lcm 2 (f1 (n - 1) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145654.P17997787255158041928

namespace A145654

/-- `∑[lcm(2, a(n-1)+1)]` -/
def P17997787255158041928.Spec : Prop :=
  ∀ n, (P17997787255158041928.a n : ℤ) = A145654 (n + 1)

end A145654

/-! ## A145654.P13369822542753348392

`∑[2*or(1, a(n-1))]` with `a(0)=0`
-/

namespace A145654.P13369822542753348392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  2 * Nat.lor 1 (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145654.P13369822542753348392

namespace A145654

/-- `∑[2*or(1, a(n-1))]` -/
def P13369822542753348392.Spec : Prop :=
  ∀ n, (P13369822542753348392.a n : ℤ) = A145654 (n + 1)

end A145654

/-! ## A145654.P17446274454585715199

`∑[2*xor(1, a(n-1))]` with `a(0)=0`
-/

namespace A145654.P17446274454585715199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  2 * Nat.xor 1 (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145654.P17446274454585715199

namespace A145654

/-- `∑[2*xor(1, a(n-1))]` -/
def P17446274454585715199.Spec : Prop :=
  ∀ n, (P17446274454585715199.a n : ℤ) = A145654 (n + 1)

end A145654

/-! ## A145654.P8796274481911960337

`∑[∑[2*a(n-1)]]` with `a(0)=0, a(1)=2`
-/

namespace A145654.P8796274481911960337
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145654.P8796274481911960337

namespace A145654

/-- `∑[∑[2*a(n-1)]]` -/
def P8796274481911960337.Spec : Prop :=
  ∀ n, (P8796274481911960337.a n : ℤ) = A145654 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8796274481911960337.correct : P8796274481911960337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145654] [A145654.P8796274481911960337.f2, A145654.P8796274481911960337.f1, A145654.P8796274481911960337.a, A145654.P7427582297389313429.a] [A005803, A005803.P14873078838690914956.a]

end A145654

/-! ## A145654.P9145322774297309856

`2*xor(n+1, ∑[2^n])`
-/

namespace A145654.P9145322774297309856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.xor (n + 1) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A145654.P9145322774297309856

namespace A145654

/-- `2*xor(n+1, ∑[2^n])` -/
def P9145322774297309856.Spec : Prop :=
  ∀ n, (P9145322774297309856.a n : ℤ) = A145654 (n + 1)

end A145654

/-! ## A145654.P17946649568113475310

`2*(n-floor(-a(n-1)))` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A145654.P17946649568113475310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * ((n : ℤ) - (-a (n - 1)))

end

end A145654.P17946649568113475310

namespace A145654

/-- `2*(n-floor(-a(n-1)))` -/
def P17946649568113475310.Spec : Prop :=
  ∀ n, P17946649568113475310.a n = A145654 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P17946649568113475310.correct : P17946649568113475310.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A145654, Nat.add_sub_cancel, A145654.P17946649568113475310.a, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A145654, Nat.add_sub_cancel, A145654.P17946649568113475310.a, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A145654

/-! ## A145654.P11848023733309175737

`2*(n-ceil(-a(n-1)))` with `a(0)=0`

`ceil` is left out, it is the identity on integers.
-/

namespace A145654.P11848023733309175737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * ((n : ℤ) - (-a (n - 1)))

end

end A145654.P11848023733309175737

namespace A145654

/-- `2*(n-ceil(-a(n-1)))` -/
def P11848023733309175737.Spec : Prop :=
  ∀ n, P11848023733309175737.a n = A145654 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P11848023733309175737.correct : P11848023733309175737.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A145654, Nat.add_sub_cancel, A145654.P11848023733309175737.a, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A145654, Nat.add_sub_cancel, A145654.P11848023733309175737.a, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A145654

/-! ## A145654.P11415801855882673185

`2*(n-round(-a(n-1)))` with `a(0)=0`

`round` is left out, it is the identity on integers.
-/

namespace A145654.P11415801855882673185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * ((n : ℤ) - (-a (n - 1)))

end

end A145654.P11415801855882673185

namespace A145654

/-- `2*(n-round(-a(n-1)))` -/
def P11415801855882673185.Spec : Prop :=
  ∀ n, P11415801855882673185.a n = A145654 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P11415801855882673185.correct : P11415801855882673185.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A145654, Nat.add_sub_cancel, A145654.P11415801855882673185.a, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A145654, Nat.add_sub_cancel, A145654.P11415801855882673185.a, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A145654

/-! ## A145654.P4231111007597471723

`xor(n+2+n, ∑[2^(n+1)])`
-/

namespace A145654.P4231111007597471723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 2 + n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A145654.P4231111007597471723

namespace A145654

/-- `xor(n+2+n, ∑[2^(n+1)])` -/
def P4231111007597471723.Spec : Prop :=
  ∀ n, (P4231111007597471723.a n : ℤ) = A145654 (n + 1)

end A145654

/-! ## A145654.P7478048800908616652

`record[(-sqrt(2))^(n+2)-(n+2)]`
-/

namespace A145654.P7478048800908616652
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (-Real.sqrt (2 : ℝ)) ^ (n + 2) - (n + 2 : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145654.P7478048800908616652

namespace A145654

/-- `record[(-sqrt(2))^(n+2)-(n+2)]` -/
def P7478048800908616652.Spec : Prop :=
  ∀ n, P7478048800908616652.a n = (A145654 (n + 1) : ℝ)

end A145654

/-! ## A145654.P7989807249724986188

`2-2*(1-a(n-1)-n)` with `a(0)=0`
-/

namespace A145654.P7989807249724986188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 - 2 * (1 - a (n - 1) - (n : ℤ))

end

end A145654.P7989807249724986188

namespace A145654

/-- `2-2*(1-a(n-1)-n)` -/
def P7989807249724986188.Spec : Prop :=
  ∀ n, P7989807249724986188.a n = A145654 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P7989807249724986188.correct : P7989807249724986188.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A145654, Nat.add_sub_cancel, A145654.P7989807249724986188.a, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A145654, Nat.add_sub_cancel, A145654.P7989807249724986188.a, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A145654

/-! ## A145654.P17011986038303651774

`(a(n-1)+n)/(1-1/2)` with `a(0)=0`
-/

namespace A145654.P17011986038303651774
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (a (n - 1) + (n : ℚ)) / (1 - (1 : ℚ) / 2)

end

end A145654.P17011986038303651774

namespace A145654

/-- `(a(n-1)+n)/(1-1/2)` -/
def P17011986038303651774.Spec : Prop :=
  ∀ n, P17011986038303651774.a n = (A145654 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P17011986038303651774.correct : P17011986038303651774.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A145654, Nat.add_sub_cancel, A145654.P17011986038303651774.a, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A145654, Nat.add_sub_cancel, A145654.P17011986038303651774.a, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A145654

/-! ## A145654.P10765494509311263309

`a(n-1)+2^(n+1)-2` with `a(0)=0`
-/

namespace A145654.P10765494509311263309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (2 ^ (n + 1) : ℤ) - 2

end

end A145654.P10765494509311263309

namespace A145654

/-- `a(n-1)+2^(n+1)-2` -/
def P10765494509311263309.Spec : Prop :=
  ∀ n, P10765494509311263309.a n = A145654 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P10765494509311263309.correct : P10765494509311263309.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A145654, Nat.add_sub_cancel, A145654.P10765494509311263309.a, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A145654, Nat.add_sub_cancel, A145654.P10765494509311263309.a, A145654.P7427582297389313429.a, A005803, A005803.P14873078838690914956.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A145654

/-! ## A145654.P115199438043192238

`∑[or(a(n-1)+2, a(n-1))]` with `a(0)=0`
-/

namespace A145654.P115199438043192238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.lor (f1 (n - 1) + 2) (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145654.P115199438043192238

namespace A145654

/-- `∑[or(a(n-1)+2, a(n-1))]` -/
def P115199438043192238.Spec : Prop :=
  ∀ n, (P115199438043192238.a n : ℤ) = A145654 (n + 1)

end A145654

/-! ## A145654.P13229589651021634355

`∑[xor(a(n-1)+2, a(n-1))]` with `a(0)=0`
-/

namespace A145654.P13229589651021634355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.xor (f1 (n - 1) + 2) (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145654.P13229589651021634355

namespace A145654

/-- `∑[xor(a(n-1)+2, a(n-1))]` -/
def P13229589651021634355.Spec : Prop :=
  ∀ n, (P13229589651021634355.a n : ℤ) = A145654 (n + 1)

end A145654

/-!
# A145655: Partial sums of A080674.

The programs for A145655, the canonical program `A145655.P13085033977229560777` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145655 has offset 1).

The definition of A145655 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145655.P17847441497605318385

`ogf(4/(1-6x+9x^2-4x^3))`
-/

namespace A145655.P17847441497605318385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4] [1, -6, 9, -4] n

end

end A145655.P17847441497605318385

namespace A145655

/-- `ogf(4/(1-6x+9x^2-4x^3))` -/
def P17847441497605318385.Spec : Prop :=
  ∀ n, P17847441497605318385.a n = A145655 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17847441497605318385.correct : P17847441497605318385.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145655, Nat.add_sub_cancel, A145655.P17847441497605318385.a, A145655.P13085033977229560777.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A145655

/-! ## A145655.P13085033977229560777

`6*a(n-1)-9*a(n-2)+4*a(n-3)` with `a(0)=4, a(1)=24, a(2)=108`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145655

/-- `6*a(n-1)-9*a(n-2)+4*a(n-3)` -/
def P13085033977229560777.Spec : Prop :=
  ∀ n, P13085033977229560777.a n = A145655 (n + 1)

theorem P13085033977229560777.correct : P13085033977229560777.Spec := by
  intro n
  simp only [A145655, Nat.add_sub_cancel]

end A145655

/-! ## A145655.P6740372040816301045

`4*A014825(n+1)`
-/

namespace A145655.P6740372040816301045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A014825 (n + 1)

end

end A145655.P6740372040816301045

namespace A145655

/-- `4*A014825(n+1)` -/
def P6740372040816301045.Spec : Prop :=
  ∀ n, P6740372040816301045.a n = A145655 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6740372040816301045.correct : P6740372040816301045.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145655] [A145655.P6740372040816301045.a, A145655.P13085033977229560777.a] [A014825, A014825.P16985129911822375235.a]

end A145655

/-! ## A145655.P816874717753888165

`4*(4^(n+2)-3*(n+1)-4)/9`
-/

namespace A145655.P816874717753888165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * ((4 ^ (n + 2) : ℤ) - (3 * (n + 1) : ℤ) - 4) : ℚ) / 9

end

end A145655.P816874717753888165

namespace A145655

/-- `4*(4^(n+2)-3*(n+1)-4)/9` -/
def P816874717753888165.Spec : Prop :=
  ∀ n, P816874717753888165.a n = (A145655 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P816874717753888165.correct : P816874717753888165.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A145655, Nat.add_sub_cancel, A145655.P816874717753888165.a, A145655.P13085033977229560777.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A145655, Nat.add_sub_cancel, A145655.P816874717753888165.a, A145655.P13085033977229560777.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A145655

/-! ## A145655.P13479791004288907308

`∑[lcm(4, ∑[4^n])]`
-/

namespace A145655.P13479791004288907308
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145655.P13479791004288907308

namespace A145655

/-- `∑[lcm(4, ∑[4^n])]` -/
def P13479791004288907308.Spec : Prop :=
  ∀ n, (P13479791004288907308.a n : ℤ) = A145655 (n + 1)

end A145655

/-! ## A145655.P17832821288045824769

`∑[∑[record[4*T(n-1,k)]]]` with `a(0)=4`
-/

namespace A145655.P17832821288045824769
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [4] fun n f3 =>
  4 * SequenceMachineLib.triUp f3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145655.P17832821288045824769

namespace A145655

/-- `∑[∑[record[4*T(n-1,k)]]]` -/
def P17832821288045824769.Spec : Prop :=
  ∀ n, (P17832821288045824769.a n : ℤ) = A145655 (n + 1)

end A145655

/-! ## A145655.P10923086198229193746

`∑[ogf(4/(1-5x+4x^2))]`
-/

namespace A145655.P10923086198229193746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4] [1, -5, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145655.P10923086198229193746

namespace A145655

/-- `∑[ogf(4/(1-5x+4x^2))]` -/
def P10923086198229193746.Spec : Prop :=
  ∀ n, P10923086198229193746.a n = A145655 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10923086198229193746.correct : P10923086198229193746.Spec := by
  sequence_tactic Tactics.keepers_merged [A145655] [A145655.P10923086198229193746.f1, A145655.P10923086198229193746.a, A145655.P13085033977229560777.a] []

end A145655

/-! ## A145655.P11473643246200672054

`∑[∑[4*a(n-1)]]` with `a(0)=4`
-/

namespace A145655.P11473643246200672054
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [4] fun n f2 =>
  4 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145655.P11473643246200672054

namespace A145655

/-- `∑[∑[4*a(n-1)]]` -/
def P11473643246200672054.Spec : Prop :=
  ∀ n, (P11473643246200672054.a n : ℤ) = A145655 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11473643246200672054.correct : P11473643246200672054.Spec := by
  sequence_tactic Tactics.keepers_merged [A145655] [A145655.P11473643246200672054.f2, A145655.P11473643246200672054.f1, A145655.P11473643246200672054.a, A145655.P13085033977229560777.a] []

end A145655

/-! ## A145655.P8128491710829538169

`4*(a(n-1)+1+n)` with `a(0)=4`
-/

namespace A145655.P8128491710829538169
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  4 * (a (n - 1) + 1 + n)

end

end A145655.P8128491710829538169

namespace A145655

/-- `4*(a(n-1)+1+n)` -/
def P8128491710829538169.Spec : Prop :=
  ∀ n, (P8128491710829538169.a n : ℤ) = A145655 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8128491710829538169.correct : P8128491710829538169.Spec := by
  sequence_tactic Tactics.keepers_merged [A145655] [A145655.P8128491710829538169.a, A145655.P13085033977229560777.a] []

end A145655

/-! ## A145655.P11989840604450805249

`∑[∑[a(n-1)/(1/2)²]]` with `a(0)=4`
-/

namespace A145655.P11989840604450805249
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [4] fun n f2 =>
  f2 (n - 1) / ((1 : ℚ) / 2) ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145655.P11989840604450805249

namespace A145655

/-- `∑[∑[a(n-1)/(1/2)²]]` -/
def P11989840604450805249.Spec : Prop :=
  ∀ n, P11989840604450805249.a n = (A145655 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P11989840604450805249.correct : P11989840604450805249.Spec := by
  sequence_tactic Tactics.offset_window_closers [A145655] [A145655.P11989840604450805249.f2, A145655.P11989840604450805249.f1, A145655.P11989840604450805249.a, A145655.P13085033977229560777.a] []

end A145655

/-! ## A145655.P9527344920487052889

`(a(n-1)+n+1)/(1/2)²` with `a(0)=4`
-/

namespace A145655.P9527344920487052889
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4] fun n a =>
  (a (n - 1) + (n + 1 : ℚ)) / ((1 : ℚ) / 2) ^ 2

end

end A145655.P9527344920487052889

namespace A145655

/-- `(a(n-1)+n+1)/(1/2)²` -/
def P9527344920487052889.Spec : Prop :=
  ∀ n, P9527344920487052889.a n = (A145655 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9527344920487052889.correct : P9527344920487052889.Spec := by
  sequence_tactic Tactics.offset_window_closers [A145655] [A145655.P9527344920487052889.a, A145655.P13085033977229560777.a] []

end A145655

/-! ## A145655.P5715868634012468782

`4*(2-floor(1-a(n-1)-n))` with `a(0)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A145655.P5715868634012468782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  4 * (2 - (1 - a (n - 1) - (n : ℤ)))

end

end A145655.P5715868634012468782

namespace A145655

/-- `4*(2-floor(1-a(n-1)-n))` -/
def P5715868634012468782.Spec : Prop :=
  ∀ n, P5715868634012468782.a n = A145655 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5715868634012468782.correct : P5715868634012468782.Spec := by
  sequence_tactic Tactics.keepers_merged [A145655] [A145655.P5715868634012468782.a, A145655.P13085033977229560777.a] []

end A145655

/-! ## A145655.P12471191920425743075

`4*(2*n-(n-1-a(n-1)))` with `a(0)=4`
-/

namespace A145655.P12471191920425743075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  4 * ((2 * n : ℤ) - ((n : ℤ) - 1 - a (n - 1)))

end

end A145655.P12471191920425743075

namespace A145655

/-- `4*(2*n-(n-1-a(n-1)))` -/
def P12471191920425743075.Spec : Prop :=
  ∀ n, P12471191920425743075.a n = A145655 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12471191920425743075.correct : P12471191920425743075.Spec := by
  sequence_tactic Tactics.keepers_merged [A145655] [A145655.P12471191920425743075.a, A145655.P13085033977229560777.a] []

end A145655

/-! ## A145655.P8449575055868841709

`∑[∑[∑[a(n-1)+a(n-1)]²]]` with `a(0)=2, a(1)=2`
-/

namespace A145655.P8449575055868841709
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [2, 2] fun n f3 =>
  f3 (n - 1) + f3 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145655.P8449575055868841709

namespace A145655

/-- `∑[∑[∑[a(n-1)+a(n-1)]²]]` -/
def P8449575055868841709.Spec : Prop :=
  ∀ n, (P8449575055868841709.a n : ℤ) = A145655 (n + 1)

end A145655

/-! ## A145655.P10850878453354126649

`∑[A080674(n+1)]`
-/

namespace A145655.P10850878453354126649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080674 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145655.P10850878453354126649

namespace A145655

/-- `∑[A080674(n+1)]` -/
def P10850878453354126649.Spec : Prop :=
  ∀ n, P10850878453354126649.a n = A145655 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10850878453354126649.correct : P10850878453354126649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145655] [A145655.P10850878453354126649.f1, A145655.P10850878453354126649.a, A145655.P13085033977229560777.a] [A080674, A080674.P3645424719901119155.a]

end A145655

/-! ## A145655.P4825251551665780841

`2*A145766(n+1)`
-/

namespace A145655.P4825251551665780841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A145766 (n + 1)

end

end A145655.P4825251551665780841

namespace A145655

/-- `2*A145766(n+1)` -/
def P4825251551665780841.Spec : Prop :=
  ∀ n, P4825251551665780841.a n = A145655 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4825251551665780841.correct : P4825251551665780841.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145655] [A145655.P4825251551665780841.a, A145655.P13085033977229560777.a] [A145766, A145766.P1866095840308358861.a]

end A145655

/-! ## A145655.P4435100863462364154

`4*A091919(2*n)`
-/

namespace A145655.P4435100863462364154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A091919 (2 * n)

end

end A145655.P4435100863462364154

namespace A145655

/-- `4*A091919(2*n)` -/
def P4435100863462364154.Spec : Prop :=
  ∀ n, P4435100863462364154.a n = A145655 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4435100863462364154.correct : P4435100863462364154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145655] [A145655.P4435100863462364154.a, A145655.P13085033977229560777.a] [A091919, A091919.P14926463586089378147.a]

end A145655

/-! ## A145655.P11409512815057614420

`∑[abs(A084240(n+2))]`
-/

namespace A145655.P11409512815057614420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A084240 (n + 2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145655.P11409512815057614420

namespace A145655

/-- `∑[abs(A084240(n+2))]` -/
def P11409512815057614420.Spec : Prop :=
  ∀ n, P11409512815057614420.a n = A145655 (n + 1)

end A145655

/-! ## A145655.P6959585329631096941

`∑[∑[A000302(n+1)]]`
-/

namespace A145655.P6959585329631096941
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145655.P6959585329631096941

namespace A145655

/-- `∑[∑[A000302(n+1)]]` -/
def P6959585329631096941.Spec : Prop :=
  ∀ n, P6959585329631096941.a n = A145655 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6959585329631096941.correct : P6959585329631096941.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145655] [A145655.P6959585329631096941.f2, A145655.P6959585329631096941.f1, A145655.P6959585329631096941.a, A145655.P13085033977229560777.a] [A000302, A000302.P5166485833484575275.a]

end A145655

/-! ## A145655.P3578296077224949359

`∑[∑[A155543(n+1)]]`
-/

namespace A145655.P3578296077224949359
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155543 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145655.P3578296077224949359

namespace A145655

/-- `∑[∑[A155543(n+1)]]` -/
def P3578296077224949359.Spec : Prop :=
  ∀ n, P3578296077224949359.a n = A145655 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3578296077224949359.correct : P3578296077224949359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145655] [A145655.P3578296077224949359.f2, A145655.P3578296077224949359.f1, A145655.P3578296077224949359.a, A145655.P13085033977229560777.a] [A155543, A155543.P14544471182699445358.a, A081294, A081294.P14054507065107062197.a]

end A145655

/-!
# A145656: a(n) = numerator of polynomial of genus 1 and level n for m = 2.

The programs for A145656, there is no canonical definition to state claims against.
-/

/-! ## A145656.P7118908754725098305

`Δ[A002265(A151308(n))]-A002262(n)`
-/

namespace A145656.P7118908754725098305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A151308 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A002262 n

end

end A145656.P7118908754725098305

/-!
# A145657: Weight distribution of [74,37,14] binary extended quadratic-residue (or QR) code.

The programs for A145657, there is no canonical definition to state claims against.
-/

/-! ## A145657.P17412855366912894663

`A145982(record[abs(xor(1, n-2))])+A145982(2*n)`
-/

namespace A145657.P17412855366912894663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor 1 ((n : ℤ) - 2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145982 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat + A145982 (2 * n)

end

end A145657.P17412855366912894663

/-! ## A145657.P10379147175370139716

`A026741(floor(exp(A307310(n))))`
-/

namespace A145657.P10379147175370139716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 ⌊Real.exp (A307310 n : ℝ)⌋.toNat

end

end A145657.P10379147175370139716

/-! ## A145657.P9858254777722110728

`A193356(floor(exp(A042965(n+1))))`
-/

namespace A145657.P9858254777722110728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193356 ⌊Real.exp (A042965 (n + 1) : ℝ)⌋.toNat

end

end A145657.P9858254777722110728

/-! ## A145657.P12806566708167935305

`A218446(n!*A184965(n)+2)`
-/

namespace A145657.P12806566708167935305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218446 ((Nat.factorial n : ℤ) * A184965 n + 2).toNat

end

end A145657.P12806566708167935305

/-!
# A145658: a(n) = numerator of polynomial of genus 1 and level n for m = 3.

The programs for A145658, there is no canonical definition to state claims against.
-/

/-! ## A145658.P13782551141112886072

`A131016(3*a(n-1)+1)` with `a(0)=0, a(1)=3`
-/

namespace A145658.P13782551141112886072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n a =>
  A131016 (3 * a (n - 1) + 1).toNat

end

end A145658.P13782551141112886072

/-!
# A145659: Weight distribution of [80,40,16] binary extended quadratic-residue (or QR) code.

The programs for A145659, there is no canonical definition to state claims against.
-/

/-! ## A145659.P1566123129978162473

`(floor(n/4)-floor((n-1)/4))*A118363(A000182(n+1))`
-/

namespace A145659.P1566123129978162473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊(n : ℚ) / 4⌋ - ⌊((n : ℤ) - 1 : ℚ) / 4⌋) * A118363 (A000182 (n + 1)).toNat

end

end A145659.P1566123129978162473

/-!
# A145660: a(n) = numerator of polynomial of genus 1 and level n for m = 4 = A[1,n](4).

The programs for A145660, there is no canonical definition to state claims against.
-/

/-! ## A145660.P5738736160235142908

`A120919(A036569(n))*A174571(n)`
-/

namespace A145660.P5738736160235142908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120919 (A036569 n).toNat * A174571 n

end

end A145660.P5738736160235142908

/-!
# A145661: Triangle T(n,k) = (-1)^k * A119258(n,k) read by rows, 0 <= k <= n.

The programs for A145661, the canonical program `A145661.P17257899630299939207` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145661 has offset 0).

The definition of A145661 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A119258, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A145661.P17257899630299939207

`(-1)^col(n)*A119258(C(row(n)+1, 2)+col(n))`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A145661

/-- `(-1)^col(n)*A119258(C(row(n)+1, 2)+col(n))` -/
def P17257899630299939207.Spec : Prop :=
  ∀ n, P17257899630299939207.a n = A145661 n

theorem P17257899630299939207.correct : P17257899630299939207.Spec := by
  intro n
  simp only [A145661]

end A145661

/-! ## A145661.P11731040424169965911

`(Δ[row(n)]-2)*T(n-1,k-1)+T(n-1,k)` with `a(0)=1`
-/

namespace A145661.P11731040424169965911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - 2) * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A145661.P11731040424169965911

namespace A145661

/-- `(Δ[row(n)]-2)*T(n-1,k-1)+T(n-1,k)` -/
def P11731040424169965911.Spec : Prop :=
  ∀ n, P11731040424169965911.a n = A145661 n

end A145661

/-! ## A145661.P15387644474912863296

`xor(-2, Δ[row(n)])*T(n-1,k-1)+T(n-1,k)` with `a(0)=1`
-/

namespace A145661.P15387644474912863296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (-2) ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A145661.P15387644474912863296

namespace A145661

/-- `xor(-2, Δ[row(n)])*T(n-1,k-1)+T(n-1,k)` -/
def P15387644474912863296.Spec : Prop :=
  ∀ n, P15387644474912863296.a n = A145661 n

end A145661

/-! ## A145661.P4076580194387885674

`T(n-1,k)+(T(T(n-1,k+1), T(n-1,k))-2)*T(n-1,k-1)` with `a(0)=1`
-/

namespace A145661.P4076580194387885674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n) - 2) * SequenceMachineLib.triUpLeft a n

end

end A145661.P4076580194387885674

namespace A145661

/-- `T(n-1,k)+(T(T(n-1,k+1), T(n-1,k))-2)*T(n-1,k-1)` -/
def P4076580194387885674.Spec : Prop :=
  ∀ n, P4076580194387885674.a n = A145661 n

end A145661

/-! ## A145661.P8223548998382306318

`T(n-1,k)-(2-T(T(n-1,k+1), T(n-1,k)))*T(n-1,k-1)` with `a(0)=1`
-/

namespace A145661.P8223548998382306318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n - (2 - SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n)) * SequenceMachineLib.triUpLeft a n

end

end A145661.P8223548998382306318

namespace A145661

/-- `T(n-1,k)-(2-T(T(n-1,k+1), T(n-1,k)))*T(n-1,k-1)` -/
def P8223548998382306318.Spec : Prop :=
  ∀ n, P8223548998382306318.a n = A145661 n

end A145661

/-! ## A145661.P10888384416803494019

`or(T(n-1,k-1)+T(n-1,k), -2)*T(n-1,k-1)+T(n-1,k)` with `a(0)=1`
-/

namespace A145661.P10888384416803494019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) (-2) * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A145661.P10888384416803494019

namespace A145661

/-- `or(T(n-1,k-1)+T(n-1,k), -2)*T(n-1,k-1)+T(n-1,k)` -/
def P10888384416803494019.Spec : Prop :=
  ∀ n, P10888384416803494019.a n = A145661 n

end A145661

/-! ## A145661.P5529740868673902155

`T(n-1,k)+(T(1, 2*T(n-1,k))-2)*T(n-1,k-1)` with `a(0)=1`
-/

namespace A145661.P5529740868673902155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (SequenceMachineLib.triAt a 1 (2 * SequenceMachineLib.triUp a n) - 2) * SequenceMachineLib.triUpLeft a n

end

end A145661.P5529740868673902155

namespace A145661

/-- `T(n-1,k)+(T(1, 2*T(n-1,k))-2)*T(n-1,k-1)` -/
def P5529740868673902155.Spec : Prop :=
  ∀ n, P5529740868673902155.a n = A145661 n

end A145661

/-! ## A145661.P12513230076415433889

`T(n-1,k)-(2-T(1, 2*T(n-1,k)))*T(n-1,k-1)` with `a(0)=1`
-/

namespace A145661.P12513230076415433889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n - (2 - SequenceMachineLib.triAt a 1 (2 * SequenceMachineLib.triUp a n)) * SequenceMachineLib.triUpLeft a n

end

end A145661.P12513230076415433889

namespace A145661

/-- `T(n-1,k)-(2-T(1, 2*T(n-1,k)))*T(n-1,k-1)` -/
def P12513230076415433889.Spec : Prop :=
  ∀ n, P12513230076415433889.a n = A145661 n

end A145661

/-! ## A145661.P11818788587616298818

`A118801(n)%2*A119258(n)`
-/

namespace A145661.P11818788587616298818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A118801 n) 2 * A119258 n

end

end A145661.P11818788587616298818

namespace A145661

/-- `A118801(n)%2*A119258(n)` -/
def P11818788587616298818.Spec : Prop :=
  ∀ n, P11818788587616298818.a n = A145661 n

end A145661

/-! ## A145661.P9416161303428329713

`A014451(A002262(n))*A119258(n)`
-/

namespace A145661.P9416161303428329713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014451 (A002262 n).toNat * A119258 n

end

end A145661.P9416161303428329713

namespace A145661

/-- `A014451(A002262(n))*A119258(n)` -/
def P9416161303428329713.Spec : Prop :=
  ∀ n, P9416161303428329713.a n = A145661 n

end A145661

/-!
# A145664: a(n) = numerator of polynomial of genus 1 and level n for m = 6 = A[1,n](6).

The programs for A145664, there is no canonical definition to state claims against.
-/

/-! ## A145664.P14963855102338381948

`A106833(n*a(n-1)+1)` with `a(0)=0, a(1)=6`
-/

namespace A145664.P14963855102338381948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 6] fun n a =>
  A106833 ((n : ℤ) * a (n - 1) + 1).toNat

end

end A145664.P14963855102338381948

/-!
# A145669: a(n) = smallest member of the n-th term in S(2) (defined in Comments).

The programs for A145669, there is no canonical definition to state claims against.
-/

/-! ## A145669.P17445830604948516100

`p?[∑[A070402(A047920(n))]]`
-/

namespace A145669.P17445830604948516100
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070402 (A047920 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145669.P17445830604948516100

/-! ## A145669.P17357715168965597926

`p?[eq[A080586(n), A327104(n)]]`
-/

namespace A145669.P17357715168965597926
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080586 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327104 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A145669.P17357715168965597926

/-! ## A145669.P494937622190410926

`p?[∑[A335808(A351327(n+4))]]`
-/

namespace A145669.P494937622190410926
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335808 (A351327 (n + 4)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145669.P494937622190410926

/-! ## A145669.P15171288037870871701

`p?[∑[A200370(A194037(2*n+1))]]`
-/

namespace A145669.P15171288037870871701
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200370 (A194037 (2 * n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145669.P15171288037870871701

/-!
# A145670: a(n) = largest member of the n-th term in S(2) (defined in Comments).

The programs for A145670, there is no canonical definition to state claims against.
-/

/-! ## A145670.P5977001745168714811

`A342194(or(A008574(n), A342183(n+1)))`
-/

namespace A145670.P5977001745168714811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342194 (Int.lor (A008574 n) (A342183 (n + 1))).toNat

end

end A145670.P5977001745168714811

/-!
# A145672: a(n) = size of the n-th term in S(3) (defined in Comments).

The programs for A145672, there is no canonical definition to state claims against.
-/

/-! ## A145672.P6445773281448769742

`A121997(or(12, A343992(n+1)))`
-/

namespace A145672.P6445773281448769742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121997 (Int.lor 12 (A343992 (n + 1))).toNat

end

end A145672.P6445773281448769742

/-! ## A145672.P16494822687225833607

`A246359(A145515(3*n+4)+2^val(n+1, 2))`
-/

namespace A145672.P16494822687225833607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246359 (A145515 (3 * n + 4) + (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℤ)).toNat

end

end A145672.P16494822687225833607

/-! ## A145672.P16974623802128042911

`A101211(A070067(n+1)-A072093(n))`
-/

namespace A145672.P16974623802128042911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101211 (A070067 (n + 1) - A072093 n).toNat

end

end A145672.P16974623802128042911

/-! ## A145672.P7998407741147131028

`gcd(A007865(n), A338573(A050040(n+1)))`
-/

namespace A145672.P7998407741147131028
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007865 n) (A338573 (A050040 (n + 1)).toNat)

end

end A145672.P7998407741147131028

/-! ## A145672.P905213319483834336

`gcd(A175021(A053311(n)), A175022(n+1))`
-/

namespace A145672.P905213319483834336
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A175021 (A053311 n).toNat) (A175022 (n + 1))

end

end A145672.P905213319483834336

/-!
# A145673: a(n) = smallest member of the n-th term in S(3) (defined in Comments).

The programs for A145673, there is no canonical definition to state claims against.
-/

/-! ## A145673.P15206683095475188276

`A000040(lt[A030427(n+1), A329429(2*(n+2))])`
-/

namespace A145673.P15206683095475188276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030427 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329429 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A145673.P15206683095475188276

/-! ## A145673.P14387703999043956984

`record[A000040(A241568(3*n+2)+1)]`
-/

namespace A145673.P14387703999043956984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A241568 (3 * n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145673.P14387703999043956984

/-! ## A145673.P5278875607096480594

`A000040(lt[A389094(n+1), A215732(n+1)])`
-/

namespace A145673.P5278875607096480594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389094 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215732 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A145673.P5278875607096480594

/-! ## A145673.P1205176027487121219

`sqrt(A001248(comp[a(n-1)^3+n]+1))` with `a(0)=2, a(1)=-2, a(2)=6, a(3)=-6, a(4)=2`
-/

namespace A145673.P1205176027487121219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, -2, 6, -6, 2] fun n f1 =>
  f1 (n - 1) ^ 3 + (n : ℤ)

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1) : ℝ)

end

end A145673.P1205176027487121219

/-! ## A145673.P744568204122668913

`A180101(A031215(n+1))`
-/

namespace A145673.P744568204122668913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180101 (A031215 (n + 1)).toNat

end

end A145673.P744568204122668913

/-!
# A145677: Triangle T(n, k) read by rows: T(n, 0) = 1, T(n, n) = n, n>0, T(n,k) = 0, 0 < k < n-1.

The programs for A145677, the canonical program `A145677.P13856597997290183781` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145677 has offset 0).

The definition of A145677 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A158821, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A145677.P13856597997290183781

`A158821(C(row(n)+1, 2)+row(n)-col(n))`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A145677

/-- `A158821(C(row(n)+1, 2)+row(n)-col(n))` -/
def P13856597997290183781.Spec : Prop :=
  ∀ n, P13856597997290183781.a n = A145677 n

theorem P13856597997290183781.correct : P13856597997290183781.Spec := by
  intro n
  simp only [A145677]

end A145677

/-! ## A145677.P14829830182757803268

`1-Δ[gcd(col(n), T(n-1,k))]` with `a(0)=1`
-/

namespace A145677.P14829830182757803268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.gcd (SequenceMachineLib.triCol n) (SequenceMachineLib.triUp f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A145677.P14829830182757803268

namespace A145677

/-- `1-Δ[gcd(col(n), T(n-1,k))]` -/
def P14829830182757803268.Spec : Prop :=
  ∀ n, P14829830182757803268.a n = A145677 n

end A145677

/-! ## A145677.P574657177754092614

`1-Δ[C(col(n), T(n-1,k-1))]` with `a(0)=1`
-/

namespace A145677.P574657177754092614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.choose (SequenceMachineLib.triCol n) (SequenceMachineLib.triUpLeft f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A145677.P574657177754092614

namespace A145677

/-- `1-Δ[C(col(n), T(n-1,k-1))]` -/
def P574657177754092614.Spec : Prop :=
  ∀ n, P574657177754092614.a n = A145677 n

end A145677

/-! ## A145677.P3534333345714860192

`1-Δ[or(col(n), T(n-1,k))]` with `a(0)=1`
-/

namespace A145677.P3534333345714860192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.lor (SequenceMachineLib.triCol n) (SequenceMachineLib.triUp f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A145677.P3534333345714860192

namespace A145677

/-- `1-Δ[or(col(n), T(n-1,k))]` -/
def P3534333345714860192.Spec : Prop :=
  ∀ n, P3534333345714860192.a n = A145677 n

end A145677

/-! ## A145677.P5468438005066659432

`1-Δ[C(col(n), T(n,k-1))]` with `a(0)=1`
-/

namespace A145677.P5468438005066659432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.choose (SequenceMachineLib.triCol n) (SequenceMachineLib.triLeft f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A145677.P5468438005066659432

namespace A145677

/-- `1-Δ[C(col(n), T(n,k-1))]` -/
def P5468438005066659432.Spec : Prop :=
  ∀ n, P5468438005066659432.a n = A145677 n

end A145677

/-! ## A145677.P18325937678018156841

`1-Δ[1-(T(n-1,k-1)-col(n))*T(n-1,k-1)]` with `a(0)=1`
-/

namespace A145677.P18325937678018156841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  1 - (SequenceMachineLib.triUpLeft f1 n - (SequenceMachineLib.triCol n : ℤ)) * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A145677.P18325937678018156841

namespace A145677

/-- `1-Δ[1-(T(n-1,k-1)-col(n))*T(n-1,k-1)]` -/
def P18325937678018156841.Spec : Prop :=
  ∀ n, P18325937678018156841.a n = A145677 n

end A145677

/-! ## A145677.P14332998868939710692

`1-Δ[col(n)^(1-C(2, col(n)²))]`
-/

namespace A145677.P14332998868939710692
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℚ) ^ (1 - (Nat.choose 2 (SequenceMachineLib.triCol n ^ 2) : ℤ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A145677.P14332998868939710692

namespace A145677

/-- `1-Δ[col(n)^(1-C(2, col(n)²))]` -/
def P14332998868939710692.Spec : Prop :=
  ∀ n, P14332998868939710692.a n = (A145677 n : ℚ)

end A145677

/-! ## A145677.P15211531018097000257

`(col(n)-T(n-1,k))*(T(1, col(n)-row(n))-T(n-1,k))` with `a(0)=1`
-/

namespace A145677.P15211531018097000257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((SequenceMachineLib.triCol n : ℤ) - SequenceMachineLib.triUp a n) * (SequenceMachineLib.triAt a 1 ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) - SequenceMachineLib.triUp a n)

end

end A145677.P15211531018097000257

namespace A145677

/-- `(col(n)-T(n-1,k))*(T(1, col(n)-row(n))-T(n-1,k))` -/
def P15211531018097000257.Spec : Prop :=
  ∀ n, P15211531018097000257.a n = A145677 n

end A145677

/-! ## A145677.P9804143915051746590

`T(T(n-1,k+1), col(n))+col(n)*T(1, col(n)-row(n))` with `a(0)=1`
-/

namespace A145677.P9804143915051746590
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triCol n * SequenceMachineLib.triAt a 1 ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ))

end

end A145677.P9804143915051746590

namespace A145677

/-- `T(T(n-1,k+1), col(n))+col(n)*T(1, col(n)-row(n))` -/
def P9804143915051746590.Spec : Prop :=
  ∀ n, (P9804143915051746590.a n : ℤ) = A145677 n

end A145677

/-! ## A145677.P4837885424705967050

`abs(A132013(abs(1-n)))`
-/

namespace A145677.P4837885424705967050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(A132013 |1 - (n : ℤ)|.toNat)|

end

end A145677.P4837885424705967050

namespace A145677

/-- `abs(A132013(abs(1-n)))` -/
def P4837885424705967050.Spec : Prop :=
  ∀ n, P4837885424705967050.a n = A145677 n

end A145677

/-! ## A145677.P9594414368739601584

`Δ[fp[A057027(n+1)]]`
-/

namespace A145677.P9594414368739601584
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057027 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A145677.P9594414368739601584

namespace A145677

/-- `Δ[fp[A057027(n+1)]]` -/
def P9594414368739601584.Spec : Prop :=
  ∀ n, P9594414368739601584.a n = A145677 n

end A145677

/-! ## A145677.P1375679561004604562

`A128229(abs(1-n)+1)`
-/

namespace A145677.P1375679561004604562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128229 (|1 - (n : ℤ)| + 1).toNat

end

end A145677.P1375679561004604562

namespace A145677

/-- `A128229(abs(1-n)+1)` -/
def P1375679561004604562.Spec : Prop :=
  ∀ n, P1375679561004604562.a n = A145677 n

end A145677

/-! ## A145677.P14994860186987749083

`1-Δ[A128227(abs(1-n))]`
-/

namespace A145677.P14994860186987749083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128227 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A145677.P14994860186987749083

namespace A145677

/-- `1-Δ[A128227(abs(1-n))]` -/
def P14994860186987749083.Spec : Prop :=
  ∀ n, P14994860186987749083.a n = A145677 n

end A145677

/-! ## A145677.P5904003032911647027

`A134402(n)+A073424(n)`
-/

namespace A145677.P5904003032911647027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134402 n + A073424 n

end

end A145677.P5904003032911647027

namespace A145677

/-- `A134402(n)+A073424(n)` -/
def P5904003032911647027.Spec : Prop :=
  ∀ n, P5904003032911647027.a n = A145677 n

end A145677

/-! ## A145677.P4661848731527938445

`A103451(n)*A134399(n)`
-/

namespace A145677.P4661848731527938445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 n * A134399 n

end

end A145677.P4661848731527938445

namespace A145677

/-- `A103451(n)*A134399(n)` -/
def P4661848731527938445.Spec : Prop :=
  ∀ n, P4661848731527938445.a n = A145677 n

end A145677

/-! ## A145677.P11455104086369463501

`A103451(n)*A193738(n)`
-/

namespace A145677.P11455104086369463501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 n * A193738 n

end

end A145677.P11455104086369463501

namespace A145677

/-- `A103451(n)*A193738(n)` -/
def P11455104086369463501.Spec : Prop :=
  ∀ n, P11455104086369463501.a n = A145677 n

end A145677

/-! ## A145677.P561943543909430842

`A103451(n)*A193815(n)`
-/

namespace A145677.P561943543909430842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 n * A193815 n

end

end A145677.P561943543909430842

namespace A145677

/-- `A103451(n)*A193815(n)` -/
def P561943543909430842.Spec : Prop :=
  ∀ n, P561943543909430842.a n = A145677 n

end A145677

/-! ## A145677.P8488397946510012517

`A103451(n)*A247286(n)`
-/

namespace A145677.P8488397946510012517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 n * A247286 n

end

end A145677.P8488397946510012517

namespace A145677

/-- `A103451(n)*A247286(n)` -/
def P8488397946510012517.Spec : Prop :=
  ∀ n, P8488397946510012517.a n = A145677 n

end A145677

/-! ## A145677.P10958615676188079166

`A103451(n)*A389101(n)`
-/

namespace A145677.P10958615676188079166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 n * A389101 n

end

end A145677.P10958615676188079166

namespace A145677

/-- `A103451(n)*A389101(n)` -/
def P10958615676188079166.Spec : Prop :=
  ∀ n, P10958615676188079166.a n = A145677 n

end A145677

/-! ## A145677.P17384860734918994797

`gcd(A073423(n), A134402(n))`
-/

namespace A145677.P17384860734918994797
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A073423 n) (A134402 n)

end

end A145677.P17384860734918994797

namespace A145677

/-- `gcd(A073423(n), A134402(n))` -/
def P17384860734918994797.Spec : Prop :=
  ∀ n, (P17384860734918994797.a n : ℤ) = A145677 n

end A145677

/-!
# A145678: a(n) = 441*n^2 - 21.

The programs for A145678, the canonical program `A145678.P4256212964486996985` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145678 has offset 1).

The definition of A145678 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `441*(n+1)²-21` (program `A145678.P4256212964486996985`, by `A145678.P4256212964486996985.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A145678.P4256212964486996985

`441*(n+1)²-21`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145678

/-- `441*(n+1)²-21` -/
def P4256212964486996985.Spec : Prop :=
  ∀ n, P4256212964486996985.a n = A145678 (n + 1)

theorem P4256212964486996985.correct : P4256212964486996985.Spec := by
  intro n
  simp only [A145678, Nat.add_sub_cancel]

end A145678

/-! ## A145678.P8784068025474046657

`ogf((420+483x-21x^2)/(1-3x+3x^2-x^3))`
-/

namespace A145678.P8784068025474046657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [420, 483, -21] [1, -3, 3, -1] n

end

end A145678.P8784068025474046657

namespace A145678

/-- `ogf((420+483x-21x^2)/(1-3x+3x^2-x^3))` -/
def P8784068025474046657.Spec : Prop :=
  ∀ n, P8784068025474046657.a n = A145678 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8784068025474046657.correct : P8784068025474046657.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145678, Nat.add_sub_cancel, A145678.P8784068025474046657.a, A145678.P4256212964486996985.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A145678

/-! ## A145678.P7566372342276557507

`21*(21*A000290(n+1)-1)`
-/

namespace A145678.P7566372342276557507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  21 * (21 * A000290 (n + 1) - 1)

end

end A145678.P7566372342276557507

namespace A145678

/-- `21*(21*A000290(n+1)-1)` -/
def P7566372342276557507.Spec : Prop :=
  ∀ n, P7566372342276557507.a n = A145678 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7566372342276557507.correct : P7566372342276557507.Spec := by
  intro n
  simp only [A145678, Nat.add_sub_cancel, A145678.P7566372342276557507.a, A145678.P4256212964486996985.a, A000290, A000290.P12206242496348924484.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A145678

/-! ## A145678.P6486072306057308817

`3*(A158553(n+1)-A158484(n+1))`
-/

namespace A145678.P6486072306057308817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A158553 (n + 1) - A158484 (n + 1))

end

end A145678.P6486072306057308817

namespace A145678

/-- `3*(A158553(n+1)-A158484(n+1))` -/
def P6486072306057308817.Spec : Prop :=
  ∀ n, P6486072306057308817.a n = A145678 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6486072306057308817.correct : P6486072306057308817.Spec := by
  intro n
  simp only [A145678, Nat.add_sub_cancel, A145678.P6486072306057308817.a, A145678.P4256212964486996985.a, A158484, A158484.P7993456837970142823.a, A158553, A158553.P6895713599370082387.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A145678

/-! ## A145678.P16910676112275501666

`7*(7*A016766(n+1)-3)`
-/

namespace A145678.P16910676112275501666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * (7 * A016766 (n + 1) - 3)

end

end A145678.P16910676112275501666

namespace A145678

/-- `7*(7*A016766(n+1)-3)` -/
def P16910676112275501666.Spec : Prop :=
  ∀ n, P16910676112275501666.a n = A145678 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16910676112275501666.correct : P16910676112275501666.Spec := by
  intro n
  simp only [A145678, Nat.add_sub_cancel, A145678.P16910676112275501666.a, A145678.P4256212964486996985.a, A016766, A016766.P3834823630241441293.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A145678

/-! ## A145678.P16989710372548818772

`3*(A033428(7*(n+1))-7)`
-/

namespace A145678.P16989710372548818772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A033428 (7 * (n + 1)) - 7)

end

end A145678.P16989710372548818772

namespace A145678

/-- `3*(A033428(7*(n+1))-7)` -/
def P16989710372548818772.Spec : Prop :=
  ∀ n, P16989710372548818772.a n = A145678 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16989710372548818772.correct : P16989710372548818772.Spec := by
  intro n
  simp only [A145678, Nat.add_sub_cancel, A145678.P16989710372548818772.a, A145678.P4256212964486996985.a, A033428, A033428.P10473664201403486648.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A145678

/-!
# A145679: Lower limit of backward value of 2^n and n!.

The programs for A145679, there is no canonical definition to state claims against.
-/

/-! ## A145679.P8013660448719263334

`log2(a(A023405(n)%2))` with `a(0)=2`
-/

namespace A145679.P8013660448719263334
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [2] fun n a =>
  Real.logb 2 (a (Int.tmod (A023405 n) 2).toNat)

end

end A145679.P8013660448719263334

/-! ## A145679.P1299837064594556481

`a(A023415(1+n)-8)-1` with `a(0)=2`
-/

namespace A145679.P1299837064594556481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (A023415 (1 + n) - 8).toNat - 1

end

end A145679.P1299837064594556481

/-! ## A145679.P16171589400376965297

`A000720(a(A023415(n+1)-8))` with `a(0)=2`
-/

namespace A145679.P16171589400376965297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A000720 (a (A023415 (n + 1) - 8).toNat).toNat

end

end A145679.P16171589400376965297

/-! ## A145679.P5336806330492506398

`A002415(a(A023415(n+1)-8))` with `a(0)=2`
-/

namespace A145679.P5336806330492506398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A002415 (a (A023415 (n + 1) - 8).toNat).toNat

end

end A145679.P5336806330492506398

/-! ## A145679.P8351582901323613070

`A008466(a(A023415(n+1)-8))` with `a(0)=2`
-/

namespace A145679.P8351582901323613070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A008466 (a (A023415 (n + 1) - 8).toNat).toNat

end

end A145679.P8351582901323613070

/-! ## A145679.P10476510142661269331

`A021913(a(A023415(n+1)-8))` with `a(0)=2`
-/

namespace A145679.P10476510142661269331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A021913 (a (A023415 (n + 1) - 8).toNat).toNat

end

end A145679.P10476510142661269331

/-! ## A145679.P5216701285752538793

`A029992(a(A023415(n+1)-8))` with `a(0)=2`
-/

namespace A145679.P5216701285752538793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A029992 (a (A023415 (n + 1) - 8).toNat).toNat

end

end A145679.P5216701285752538793

/-! ## A145679.P14826908678851281947

`A056169(a(A023415(n+1)-8))` with `a(0)=2`
-/

namespace A145679.P14826908678851281947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A056169 (a (A023415 (n + 1) - 8).toNat).toNat

end

end A145679.P14826908678851281947

/-! ## A145679.P9642826898729413600

`A060576(a(A023415(n+1)-8))` with `a(0)=2`
-/

namespace A145679.P9642826898729413600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A060576 (a (A023415 (n + 1) - 8).toNat).toNat

end

end A145679.P9642826898729413600

/-! ## A145679.P11688426342199572654

`A103919(a(A023415(n+1)-8))` with `a(0)=2`
-/

namespace A145679.P11688426342199572654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A103919 (a (A023415 (n + 1) - 8).toNat).toNat

end

end A145679.P11688426342199572654

/-! ## A145679.P13136310412338790948

`A023396(n+1)+A023414(n+1)-A023415(n+1)`
-/

namespace A145679.P13136310412338790948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023396 (n + 1) + (A023414 (n + 1) - A023415 (n + 1))

end

end A145679.P13136310412338790948

/-!
# A145680: a(n) = smallest number m such that UnitarySigma(m) = n*m/(n-1).

The programs for A145680, there is no canonical definition to state claims against.
-/

/-! ## A145680.P5713028448752196477

`(n+1)^((7^∑[n])%a(n-1))` with `a(0)=6`
-/

namespace A145680.P5713028448752196477
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [6] fun n a =>
  (n + 1) ^ (7 ^ (∑ j ∈ Finset.range (n + 1), f1 j) % a (n - 1))

end

end A145680.P5713028448752196477

/-! ## A145680.P9127027347320594383

`A150050(a(n-1))` with `a(0)=6, a(1)=2, a(2)=3, a(3)=4, a(4)=5`
-/

namespace A145680.P9127027347320594383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 2, 3, 4, 5] fun n a =>
  A150050 (a (n - 1)).toNat

end

end A145680.P9127027347320594383

/-!
# A145681: Numbers m such that A034448(m) = 3m/2, where A034448 = unitary sigma = sum of divisors d with gcd(d,m/d)=1.

The programs for A145681, there is no canonical definition to state claims against.
-/

/-! ## A145681.P14588035689780213736

`A144673(∑[2^∑{digits}[n, #%C(n, #)]])`
-/

namespace A145681.P14588035689780213736
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x % Nat.choose n x).sum

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144673 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A145681.P14588035689780213736

/-! ## A145681.P17227684007716787455

`A144672(∑[A025793(n)])`
-/

namespace A145681.P17227684007716787455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025793 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144672 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A145681.P17227684007716787455

/-!
# A145682: The value of the sum shown in the display appears to 2, 8, 32 - sqrt(2), 113, 382, 833, 1822, 3713, 7582, ... for n = 1, ..., 9.

The programs for A145682, there is no canonical definition to state claims against.
-/

/-! ## A145682.P3233704393208232121

`A054041(A047860(n))`
-/

namespace A145682.P3233704393208232121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054041 (A047860 n).toNat

end

end A145682.P3233704393208232121

/-!
# A145683: Weight distribution of [98,49,16] binary extended quadratic-residue (or QR) code.

The programs for A145683, there is no canonical definition to state claims against.
-/

/-! ## A145683.P13517717477724035964

`A154638(3*n+1)%A150143(A309861(n))`
-/

namespace A145683.P13517717477724035964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A154638 (3 * n + 1)) (A150143 (A309861 n).toNat)

end

end A145683.P13517717477724035964

/-! ## A145683.P5706577285844219668

`A235706(A265764(2*n+3)+A258060(n+1))`
-/

namespace A145683.P5706577285844219668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235706 (A265764 (2 * n + 3) + A258060 (n + 1)).toNat

end

end A145683.P5706577285844219668

/-!
# A145684: Triangle T(n,k) = 2^(1 + floor((n-1)/2)) * A158893(n,k+1).

The programs for A145684, the canonical program `A145684.P6576817464971014855` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145684 has offset 1).

The definition of A145684 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A158893, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A145684.P6576817464971014855

`2^(1+floor(row(n)/2))*A158893(C(row(n)+1, 2)+col(n)+1)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A145684

/-- `2^(1+floor(row(n)/2))*A158893(C(row(n)+1, 2)+col(n)+1)` -/
def P6576817464971014855.Spec : Prop :=
  ∀ n, P6576817464971014855.a n = (A145684 (n + 1) : ℚ)

end A145684

/-!
# A145685: Weight distribution of [120,60,20] binary extended quadratic-residue (or QR) code.

The programs for A145685, there is no canonical definition to state claims against.
-/

/-! ## A145685.P17475943078748769359

`Δ[or(30, p?[A202979(n+1)])]`
-/

namespace A145685.P17475943078748769359
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202979 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 30 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A145685.P17475943078748769359

/-! ## A145685.P8551677369445136232

`∑{d}[A034624(A001190(n)), #]`
-/

namespace A145685.P8551677369445136232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034624 (A001190 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A145685.P8551677369445136232

/-!
# A145686: Weight distribution of [152,76,20] binary extended quadratic-residue (or QR) code.

The programs for A145686, there is no canonical definition to state claims against.
-/

/-! ## A145686.P12405828298225426822

`A113935((a(floor(n/2))+n)^n)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=0`
-/

namespace A145686.P12405828298225426822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0, 0] fun n a =>
  A113935 ((a ⌊(n : ℚ) / 2⌋.toNat + (n : ℤ)) ^ n).toNat

end

end A145686.P12405828298225426822

/-! ## A145686.P9808978205085206440

`and(A051160(n), A113935(5^n))`
-/

namespace A145686.P9808978205085206440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A051160 n) (A113935 (5 ^ n))

end

end A145686.P9808978205085206440

/-!
# A145687: Weight distribution of [168,84,24] binary extended quadratic-residue (or QR) code.

The programs for A145687, there is no canonical definition to state claims against.
-/

/-! ## A145687.P15658676974320741578

`C(A141214(C(n, 4)), ∑[n]+(2*n)²)`
-/

namespace A145687.P15658676974320741578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A141214 (Nat.choose n 4)).toNat (∑ j ∈ Finset.range (n + 1), f1 j + (2 * n) ^ 2)

end

end A145687.P15658676974320741578

/-! ## A145687.P1216389991722388298

`C(∑[3^(n-2)+3*a(n-2)], A036301(n+1))` with `a(0)=2, a(1)=1, a(2)=1, a(3)=2`
-/

namespace A145687.P1216389991722388298
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [2, 1, 1, 2] fun n f1 =>
  (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ) + 3 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat (A036301 (n + 1)).toNat

end

end A145687.P1216389991722388298

/-! ## A145687.P12089247179708073752

`C(A051656(n), A022267(n))`
-/

namespace A145687.P12089247179708073752
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A051656 n).toNat (A022267 n).toNat

end

end A145687.P12089247179708073752

/-!
# A145688: Primitive prime factors of the sequence 2k^2 + 1 in the order that they are found.

The programs for A145688, there is no canonical definition to state claims against.
-/

/-! ## A145688.P14944233822777970861

`p?[A354933(A005899(n))]`
-/

namespace A145688.P14944233822777970861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354933 (A005899 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145688.P14944233822777970861

/-! ## A145688.P13457996026035372735

`p?[A033677(Δ[A001845(n)])]`
-/

namespace A145688.P13457996026035372735
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001845 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145688.P13457996026035372735

/-! ## A145688.P6821378287282869538

`p?[A033677(Δ[A100504(n)])]`
-/

namespace A145688.P6821378287282869538
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145688.P6821378287282869538

/-! ## A145688.P3105200849583530521

`p?[A140271(Δ[A001845(n)])]`
-/

namespace A145688.P3105200849583530521
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001845 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140271 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145688.P3105200849583530521

/-! ## A145688.P10612376518798865675

`p?[A348582(Δ[A001845(n)])]`
-/

namespace A145688.P10612376518798865675
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001845 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348582 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145688.P10612376518798865675

/-!
# A145689: Primitive prime factors of the sequence 4k^2 + 1 in the order that they are found.

The programs for A145689, there is no canonical definition to state claims against.
-/

/-! ## A145689.P17114142728031664729

`p?[A259036(2*n)]`
-/

namespace A145689.P17114142728031664729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259036 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145689.P17114142728031664729

/-! ## A145689.P1316668802589015633

`p?[A259036(n)-n%2]`
-/

namespace A145689.P1316668802589015633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259036 n - ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145689.P1316668802589015633

/-! ## A145689.P5327335530819001916

`p?[A354933((2*n)²+1)]`
-/

namespace A145689.P5327335530819001916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354933 ((2 * n) ^ 2 + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145689.P5327335530819001916

/-! ## A145689.P13412392610700945299

`p?[A259036(n+1)^and(1, n)]`
-/

namespace A145689.P13412392610700945299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259036 (n + 1) ^ Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145689.P13412392610700945299

/-! ## A145689.P8755218581912348716

`p?[A259036(n)-A000035(n)]`
-/

namespace A145689.P8755218581912348716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259036 n - A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145689.P8755218581912348716

/-! ## A145689.P10360731590636407395

`p?[A259036(n)-A270010(n)]`
-/

namespace A145689.P10360731590636407395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259036 n - A270010 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145689.P10360731590636407395

/-! ## A145689.P626355922959898500

`p?[gcd(A010674(n), A259036(n))]`
-/

namespace A145689.P626355922959898500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010674 n) (A259036 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A145689.P626355922959898500

/-! ## A145689.P10633504120412864855

`p?[lcm(A010689(n), A259036(n))]`
-/

namespace A145689.P10633504120412864855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010689 n) (A259036 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A145689.P10633504120412864855

/-!
# A145692: Number of distinct vertex-magic total labelings on cycle C_n.

The programs for A145692, there is no canonical definition to state claims against.
-/

/-! ## A145692.P3890379701166686259

`A130141(2^n)+or(1, n)`
-/

namespace A145692.P3890379701166686259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130141 (2 ^ n) + (Nat.lor 1 n : ℤ)

end

end A145692.P3890379701166686259

/-!
# A145693: Numbers X such that there exists Y in N with X^2=21*Y^2+7.

The programs for A145693, the canonical program `A145693.P5744675534253061983` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145693 has offset 1).

The definition of A145693 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145693.P5744675534253061983

`ogf((14-14x)/(1-110x+x^2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145693

/-- `ogf((14-14x)/(1-110x+x^2))` -/
def P5744675534253061983.Spec : Prop :=
  ∀ n, P5744675534253061983.a n = A145693 (n + 1)

theorem P5744675534253061983.correct : P5744675534253061983.Spec := by
  intro n
  simp only [A145693, Nat.add_sub_cancel]

end A145693

/-! ## A145693.P9609937067412433924

`A041350(1+4*n)`
-/

namespace A145693.P9609937067412433924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041350 (1 + 4 * n)

end

end A145693.P9609937067412433924

namespace A145693

/-- `A041350(1+4*n)` -/
def P9609937067412433924.Spec : Prop :=
  ∀ n, P9609937067412433924.a n = A145693 (n + 1)

end A145693

/-! ## A145693.P16244496075740069457

`14*A144930(n+1)`
-/

namespace A145693.P16244496075740069457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  14 * A144930 (n + 1)

end

end A145693.P16244496075740069457

namespace A145693

/-- `14*A144930(n+1)` -/
def P16244496075740069457.Spec : Prop :=
  ∀ n, P16244496075740069457.a n = A145693 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16244496075740069457.correct : P16244496075740069457.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145693, Nat.add_sub_cancel, A145693.P16244496075740069457.a, A145693.P5744675534253061983.a, A144930, A144930.P6669911157722702652.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [14, -14] [1, -110, 1] [1] [1, -110, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, -1] [1, -110, 1] [1] [1, -110, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A145693

/-! ## A145693.P11953305088113999738

`14*A042457(2*n)`
-/

namespace A145693.P11953305088113999738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  14 * A042457 (2 * n)

end

end A145693.P11953305088113999738

namespace A145693

/-- `14*A042457(2*n)` -/
def P11953305088113999738.Spec : Prop :=
  ∀ n, P11953305088113999738.a n = A145693 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11953305088113999738.correct : P11953305088113999738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145693] [A145693.P11953305088113999738.a, A145693.P5744675534253061983.a] [A042457, A042457.P1080881093190212481.a]

end A145693

/-! ## A145693.P6025647407937733108

`2/7*A144928(n+1)`
-/

namespace A145693.P6025647407937733108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 7 * (A144928 (n + 1) : ℚ)

end

end A145693.P6025647407937733108

namespace A145693

/-- `2/7*A144928(n+1)` -/
def P6025647407937733108.Spec : Prop :=
  ∀ n, P6025647407937733108.a n = (A145693 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P6025647407937733108.correct : P6025647407937733108.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145693, Nat.add_sub_cancel, A145693.P6025647407937733108.a, A145693.P5744675534253061983.a, A144928, A144928.P164211777811671899.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [14, -14] [1, -110, 1] [1] [1, -110, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [49, -49] [1, -110, 1] [1] [1, -110, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A145693

/-!
# A145694: Numbers Y such that 57*Y^2+19 is a square.

The programs for A145694, the canonical program `A145694.P17249396177939688025` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145694 has offset 1).

The definition of A145694 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145694.P17249396177939688025

`ogf((5+5x)/(1-302x+x^2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145694

/-- `ogf((5+5x)/(1-302x+x^2))` -/
def P17249396177939688025.Spec : Prop :=
  ∀ n, P17249396177939688025.a n = A145694 (n + 1)

theorem P17249396177939688025.correct : P17249396177939688025.Spec := by
  intro n
  simp only [A145694, Nat.add_sub_cancel]

end A145694

/-! ## A145694.P13789116084959809639

`2*A145124(n+1)+1`
-/

namespace A145694.P13789116084959809639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A145124 (n + 1) + 1

end

end A145694.P13789116084959809639

namespace A145694

/-- `2*A145124(n+1)+1` -/
def P13789116084959809639.Spec : Prop :=
  ∀ n, P13789116084959809639.a n = A145694 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13789116084959809639.correct : P13789116084959809639.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145694, Nat.add_sub_cancel, A145694.P13789116084959809639.a, A145694.P17249396177939688025.a, A145124, A145124.P14551519255773789684.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 5] [1, -302, 1] [1, -303, 303, -1] [1, -605, 91810, -91810, 605, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, 151, -3] [1, -303, 303, -1] [1, -302, 1] [1, -605, 91810, -91810, 605, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A145694

/-! ## A145694.P18352457637202541045

`A041424(2*n)/3`
-/

namespace A145694.P18352457637202541045
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041424 (2 * n) : ℚ) / 3

end

end A145694.P18352457637202541045

namespace A145694

/-- `A041424(2*n)/3` -/
def P18352457637202541045.Spec : Prop :=
  ∀ n, P18352457637202541045.a n = (A145694 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18352457637202541045.correct : P18352457637202541045.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145694] [A145694.P18352457637202541045.a, A145694.P17249396177939688025.a] [A041424, A041424.P18076118130575919376.a]

end A145694

/-! ## A145694.P6248552547206494509

`A042762(2*n)/6`
-/

namespace A145694.P6248552547206494509
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A042762 (2 * n) : ℚ) / 6

end

end A145694.P6248552547206494509

namespace A145694

/-- `A042762(2*n)/6` -/
def P6248552547206494509.Spec : Prop :=
  ∀ n, P6248552547206494509.a n = (A145694 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6248552547206494509.correct : P6248552547206494509.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145694] [A145694.P6248552547206494509.a, A145694.P17249396177939688025.a] [A042762, A042762.P4576092505031740076.a]

end A145694

/-! ## A145694.P1594526732354329787

`Δ[A174759(n+1)/30]`
-/

namespace A145694.P1594526732354329787
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174759 (n + 1) : ℚ) / 30

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A145694.P1594526732354329787

namespace A145694

/-- `Δ[A174759(n+1)/30]` -/
def P1594526732354329787.Spec : Prop :=
  ∀ n, P1594526732354329787.a n = (A145694 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P1594526732354329787.correct : P1594526732354329787.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145694, Nat.add_sub_cancel, A145694.P1594526732354329787.f1, A145694.P1594526732354329787.a, A145694.P17249396177939688025.a, A174759, A174759.P9409347579527373802.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [5, 5] [1, -302, 1] [1] [1, -302, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A145694

/-!
# A145695: Numbers X such that there exists Y in N with X^2=111*Y^2+37.

The programs for A145695, the canonical program `A145695.P5202138099729764423` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145695 has offset 1).

The definition of A145695 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145695.P5202138099729764423

`ogf((74-74x)/(1-590x+x^2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145695

/-- `ogf((74-74x)/(1-590x+x^2))` -/
def P5202138099729764423.Spec : Prop :=
  ∀ n, P5202138099729764423.a n = A145695 (n + 1)

theorem P5202138099729764423.correct : P5202138099729764423.Spec := by
  intro n
  simp only [A145695, Nat.add_sub_cancel]

end A145695

/-! ## A145695.P14735634777751482892

`74*A145699(n+1)`
-/

namespace A145695.P14735634777751482892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  74 * A145699 (n + 1)

end

end A145695.P14735634777751482892

namespace A145695

/-- `74*A145699(n+1)` -/
def P14735634777751482892.Spec : Prop :=
  ∀ n, P14735634777751482892.a n = A145695 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P14735634777751482892.correct : P14735634777751482892.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145695, Nat.add_sub_cancel, A145695.P14735634777751482892.a, A145695.P5202138099729764423.a, A145699, A145699.P1560562462795239024.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [74, -74] [1, -590, 1] [1] [1, -590, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, -1] [1, -590, 1] [1] [1, -590, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A145695

/-!
# A145696: Numbers Y such that 111*Y^2+37 is a square.

The programs for A145696, the canonical program `A145696.P15471830216691261469` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145696 has offset 1).

The definition of A145696 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145696.P15471830216691261469

`ogf((7+7x)/(1-590x+x^2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145696

/-- `ogf((7+7x)/(1-590x+x^2))` -/
def P15471830216691261469.Spec : Prop :=
  ∀ n, P15471830216691261469.a n = A145696 (n + 1)

theorem P15471830216691261469.correct : P15471830216691261469.Spec := by
  intro n
  simp only [A145696, Nat.add_sub_cancel]

end A145696

/-! ## A145696.P13190840657527961786

`A041844(2*n)/3`
-/

namespace A145696.P13190840657527961786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041844 (2 * n) : ℚ) / 3

end

end A145696.P13190840657527961786

namespace A145696

/-- `A041844(2*n)/3` -/
def P13190840657527961786.Spec : Prop :=
  ∀ n, P13190840657527961786.a n = (A145696 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13190840657527961786.correct : P13190840657527961786.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145696] [A145696.P13190840657527961786.a, A145696.P15471830216691261469.a] [A041844, A041844.P1556153392562896839.a]

end A145696

/-! ## A145696.P1962609215311560395

`2*A145700(n+1)+1`
-/

namespace A145696.P1962609215311560395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A145700 (n + 1) + 1

end

end A145696.P1962609215311560395

namespace A145696

/-- `2*A145700(n+1)+1` -/
def P1962609215311560395.Spec : Prop :=
  ∀ n, P1962609215311560395.a n = A145696 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P1962609215311560395.correct : P1962609215311560395.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145696, Nat.add_sub_cancel, A145696.P1962609215311560395.a, A145696.P15471830216691261469.a, A145700, A145700.P2655779823121225595.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [7, 7] [1, -590, 1] [1, -591, 591, -1] [1, -1181, 349282, -349282, 1181, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [3, 295, -4] [1, -591, 591, -1] [1, -590, 1] [1, -1181, 349282, -349282, 1181, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A145696

/-!
# A145697: Numbers n such that there exists x in N with (x+37)^3-x^3=n^2.

The programs for A145697, there is no canonical definition to state claims against.
-/

/-! ## A145697.P18072798817675729459

`74*A145695(n+1)/4`
-/

namespace A145697.P18072798817675729459
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (74 * A145695 (n + 1) : ℚ) / 4

end

end A145697.P18072798817675729459

/-!
# A145698: Numbers x such that (x+37)^3 - x^3 is a square.

The programs for A145698, the canonical program `A145698.P11493878455126740663` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145698 has offset 1).

The definition of A145698 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145698.P11493878455126740663

`37*A145700(n+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A145698

/-- `37*A145700(n+1)` -/
def P11493878455126740663.Spec : Prop :=
  ∀ n, P11493878455126740663.a n = A145698 (n + 1)

theorem P11493878455126740663.correct : P11493878455126740663.Spec := by
  intro n
  simp only [A145698, Nat.add_sub_cancel]

end A145698

/-!
# A145699: Numbers k such that there exists x in N with (x+1)^3-x^3 = 37*k^2.

The programs for A145699, the canonical program `A145699.P1560562462795239024` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145699 has offset 1).

The definition of A145699 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145699.P1560562462795239024

`ogf((1-x)/(1-590x+x^2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145699

/-- `ogf((1-x)/(1-590x+x^2))` -/
def P1560562462795239024.Spec : Prop :=
  ∀ n, P1560562462795239024.a n = A145699 (n + 1)

theorem P1560562462795239024.correct : P1560562462795239024.Spec := by
  intro n
  simp only [A145699, Nat.add_sub_cancel]

end A145699

/-! ## A145699.P17522639235029532400

`A041845(2*n)`
-/

namespace A145699.P17522639235029532400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041845 (2 * n)

end

end A145699.P17522639235029532400

namespace A145699

/-- `A041845(2*n)` -/
def P17522639235029532400.Spec : Prop :=
  ∀ n, P17522639235029532400.a n = A145699 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17522639235029532400.correct : P17522639235029532400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145699] [A145699.P17522639235029532400.a, A145699.P1560562462795239024.a] [A041845, A041845.P10100100203651361603.a]

end A145699

/-! ## A145699.P1235745396724295169

`record[A041845(A078458(n+1))]`
-/

namespace A145699.P1235745396724295169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041845 (A078458 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145699.P1235745396724295169

namespace A145699

/-- `record[A041845(A078458(n+1))]` -/
def P1235745396724295169.Spec : Prop :=
  ∀ n, P1235745396724295169.a n = A145699 (n + 1)

end A145699

