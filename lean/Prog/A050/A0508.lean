import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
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
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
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
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.unfold_grind
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.unfold_ring
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A050800: Values of n^2 + 1 resulting from A050796.

The programs for A050800, the canonical program `A050800.P14509199152736796406` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050800 has offset 1).

The definition of A050800 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A050800.P14509199152736796406

`1+A050796(1+n)²`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A050800

/-- `1+A050796(1+n)²` -/
def P14509199152736796406.Spec : Prop :=
  ∀ n, P14509199152736796406.a n = A050800 (n + 1)

theorem P14509199152736796406.correct : P14509199152736796406.Spec := by
  intro n
  simp only [A050800, Nat.add_sub_cancel]

end A050800

/-! ## A050800.P13186440795381815695

`A050796(n+1)^2+1`
-/

namespace A050800.P13186440795381815695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050796 (n + 1) ^ 2 + 1

end

end A050800.P13186440795381815695

namespace A050800

/-- `A050796(n+1)^2+1` -/
def P13186440795381815695.Spec : Prop :=
  ∀ n, P13186440795381815695.a n = A050800 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P13186440795381815695.correct : P13186440795381815695.Spec := by
  sequence_tactic Tactics.unfold_ring [A050800] [A050800.P13186440795381815695.a, A050800.P14509199152736796406.a] []

end A050800

/-! ## A050800.P9569792407779882195

`A000290(A050796(n+1))+1`
-/

namespace A050800.P9569792407779882195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A050796 (n + 1)).toNat + 1

end

end A050800.P9569792407779882195

namespace A050800

/-- `A000290(A050796(n+1))+1` -/
def P9569792407779882195.Spec : Prop :=
  ∀ n, P9569792407779882195.a n = A050800 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9569792407779882195.correct : P9569792407779882195.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A050800] [A050800.P9569792407779882195.a, A050800.P14509199152736796406.a] [A000290, A000290.P12206242496348924484.a, A050796, A050796.P11538834227986178576.f1, A050796.P11538834227986178576.f2, A050796.P11538834227986178576.a, A000038, A000038.P13734959004655594922.a, A156297, A156297.P17455290593663372909.a, A333167, A333167.P10985996458960696241.a, A000007, A000007.P6599383543502402472.a, A001105, A001105.P6098599260439307493.a, A002260, A002260.P9170571874073898642.a, A092283, A092283.P6504931409094678130.a, A193432, A193432.P8452424332635996808.a, A000005, A000005.P16091521709108585461.a]

end A050800

/-! ## A050800.P4097314316403763723

`A002522(A050796(1+n))`
-/

namespace A050800.P4097314316403763723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 (A050796 (1 + n)).toNat

end

end A050800.P4097314316403763723

namespace A050800

/-- `A002522(A050796(1+n))` -/
def P4097314316403763723.Spec : Prop :=
  ∀ n, P4097314316403763723.a n = A050800 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4097314316403763723.correct : P4097314316403763723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A050800] [A050800.P4097314316403763723.a, A050800.P14509199152736796406.a] [A002522, A002522.P3778392011853271743.a, A050796, A050796.P11538834227986178576.f1, A050796.P11538834227986178576.f2, A050796.P11538834227986178576.a, A000038, A000038.P13734959004655594922.a, A156297, A156297.P17455290593663372909.a, A333167, A333167.P10985996458960696241.a, A000007, A000007.P6599383543502402472.a, A001105, A001105.P6098599260439307493.a, A002260, A002260.P9170571874073898642.a, A092283, A092283.P6504931409094678130.a, A193432, A193432.P8452424332635996808.a, A000005, A000005.P16091521709108585461.a]

end A050800

/-! ## A050800.P7874645906459300041

`A033638(2*A050796(n+1))`
-/

namespace A050800.P7874645906459300041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033638 (2 * A050796 (n + 1)).toNat

end

end A050800.P7874645906459300041

namespace A050800

/-- `A033638(2*A050796(n+1))` -/
def P7874645906459300041.Spec : Prop :=
  ∀ n, P7874645906459300041.a n = A050800 (n + 1)

end A050800

/-!
# A050801: Numbers k such that k^2 is expressible as the sum of two positive cubes in at least one way.

The programs for A050801, there is no canonical definition to state claims against.
-/

/-! ## A050801.P9597974101050403220

`sqrt(A050802(n+1))`
-/

namespace A050801.P9597974101050403220
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A050802 (n + 1) : ℝ)

end

end A050801.P9597974101050403220

/-! ## A050801.P2072861515583349747

`∩[A051394(n+1), A217248(n+1)]`
-/

namespace A050801.P2072861515583349747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051394 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217248 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A050801.P2072861515583349747

/-! ## A050801.P13386267011636189236

`∩[A022555(n+1), A217248(n+1)]`
-/

namespace A050801.P13386267011636189236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022555 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217248 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A050801.P13386267011636189236

/-! ## A050801.P16341196923714363046

`∩[A007412(n+1), A217248(n+1)]`
-/

namespace A050801.P16341196923714363046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007412 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217248 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A050801.P16341196923714363046

/-!
# A050802: Squares expressible as the sum of two positive cubes in at least one way.

The programs for A050802, there is no canonical definition to state claims against.
-/

/-! ## A050802.P2242091703621811767

`A050801(n+1)²`
-/

namespace A050802.P2242091703621811767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050801 (n + 1) ^ 2

end

end A050802.P2242091703621811767

/-! ## A050802.P11282967069835018012

`record[A050801(A158416(n))²]`
-/

namespace A050802.P11282967069835018012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050801 (A158416 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A050802.P11282967069835018012

/-! ## A050802.P15315991612634691868

`A050801(A000027(n+1))^2`
-/

namespace A050802.P15315991612634691868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050801 (A000027 (n + 1)).toNat ^ 2

end

end A050802.P15315991612634691868

/-! ## A050802.P15888806436420240791

`A050801(A023444(n+3))^2`
-/

namespace A050802.P15888806436420240791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050801 (A023444 (n + 3)).toNat ^ 2

end

end A050802.P15888806436420240791

/-! ## A050802.P4410262418768789529

`record[A050801(A003602(n+1))^2]`
-/

namespace A050802.P4410262418768789529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050801 (A003602 (n + 1)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A050802.P4410262418768789529

/-! ## A050802.P357399480399670928

`A050801(A003602(1+2*n))^2`
-/

namespace A050802.P357399480399670928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050801 (A003602 (1 + 2 * n)).toNat ^ 2

end

end A050802.P357399480399670928

/-! ## A050802.P3599608241455411723

`A050801(A004526(2*(n+1)))^2`
-/

namespace A050802.P3599608241455411723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050801 (A004526 (2 * (n + 1))).toNat ^ 2

end

end A050802.P3599608241455411723

/-! ## A050802.P9870775671349150048

`A050801(or(n+1, char[2]))*A050801(n+1)`
-/

namespace A050802.P9870775671349150048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050801 (Nat.lor (n + 1) (if ∃ j, f1 j = n then 1 else 0)) * A050801 (n + 1)

end

end A050802.P9870775671349150048

/-! ## A050802.P12588673743196211302

`record[A050801(A158416(n))]*A050801(n+1)`
-/

namespace A050802.P12588673743196211302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050801 (A158416 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A050801 (n + 1)

end

end A050802.P12588673743196211302

/-! ## A050802.P1041612166969621861

`A050801(A028310(n+1))*A050801(n+1)`
-/

namespace A050802.P1041612166969621861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050801 (A028310 (n + 1)).toNat * A050801 (n + 1)

end

end A050802.P1041612166969621861

/-! ## A050802.P16499604580161920995

`∩[A051394(n+1), A217248(n+1)]²`
-/

namespace A050802.P16499604580161920995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051394 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217248 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A050802.P16499604580161920995

/-!
# A050803: Cubes expressible as the sum of two nonzero squares in at least one way.

The programs for A050803, the canonical program `A050803.P14155091074571943170` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050803 has offset 1).

The definition of A050803 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1427 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A050803.P8195406094894997218

`sqrt(A135788(n+1))`
-/

namespace A050803.P8195406094894997218
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A135788 (n + 1) : ℝ)

end

end A050803.P8195406094894997218

namespace A050803

/-- `sqrt(A135788(n+1))` -/
def P8195406094894997218.Spec : Prop :=
  ∀ n, P8195406094894997218.a n = (A050803 (n + 1) : ℝ)

end A050803

/-! ## A050803.P5048884172815713757

`A000404(1+n)^3`
-/

namespace A050803.P5048884172815713757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (1 + n) ^ 3

end

end A050803.P5048884172815713757

namespace A050803

/-- `A000404(1+n)^3` -/
def P5048884172815713757.Spec : Prop :=
  ∀ n, P5048884172815713757.a n = A050803 (n + 1)

end A050803

/-! ## A050803.P14155091074571943170

`lt[0, A025426(n)]^3`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A050803

/-- `lt[0, A025426(n)]^3` -/
def P14155091074571943170.Spec : Prop :=
  ∀ n, (P14155091074571943170.a n : ℤ) = A050803 (n + 1)

theorem P14155091074571943170.correct : P14155091074571943170.Spec := by
  intro n
  simp only [A050803, Nat.add_sub_cancel]

end A050803

/-! ## A050803.P12203637833890961255

`lt[0, A063725(n)]^3`
-/

namespace A050803.P12203637833890961255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063725 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n ^ 3

end

end A050803.P12203637833890961255

namespace A050803

/-- `lt[0, A063725(n)]^3` -/
def P12203637833890961255.Spec : Prop :=
  ∀ n, (P12203637833890961255.a n : ℤ) = A050803 (n + 1)

end A050803

/-! ## A050803.P14673819454791654666

`∑[runs[A237526(n)]]^3`
-/

namespace A050803.P14673819454791654666
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237526 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 3

end

end A050803.P14673819454791654666

namespace A050803

/-- `∑[runs[A237526(n)]]^3` -/
def P14673819454791654666.Spec : Prop :=
  ∀ n, (P14673819454791654666.a n : ℤ) = A050803 (n + 1)

end A050803

/-! ## A050803.P6733381031443848552

`sqrt(A135784(n+1)^3)`
-/

namespace A050803.P6733381031443848552
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A135784 (n + 1) ^ 3 : ℝ)

end

end A050803.P6733381031443848552

namespace A050803

/-- `sqrt(A135784(n+1)^3)` -/
def P6733381031443848552.Spec : Prop :=
  ∀ n, P6733381031443848552.a n = (A050803 (n + 1) : ℝ)

end A050803

/-! ## A050803.P13820749949839790439

`(A166265(n+1)-1)^3`
-/

namespace A050803.P13820749949839790439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A166265 (n + 1) - 1) ^ 3

end

end A050803.P13820749949839790439

namespace A050803

/-- `(A166265(n+1)-1)^3` -/
def P13820749949839790439.Spec : Prop :=
  ∀ n, P13820749949839790439.a n = A050803 (n + 1)

end A050803

/-! ## A050803.P15991992342031210073

`A000578(A000404(n+1))`
-/

namespace A050803.P15991992342031210073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A000404 (n + 1)).toNat

end

end A050803.P15991992342031210073

namespace A050803

/-- `A000578(A000404(n+1))` -/
def P15991992342031210073.Spec : Prop :=
  ∀ n, P15991992342031210073.a n = A050803 (n + 1)

end A050803

/-! ## A050803.P17950766814019889875

`A000404(n+1)*A135784(n+1)`
-/

namespace A050803.P17950766814019889875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1) * A135784 (n + 1)

end

end A050803.P17950766814019889875

namespace A050803

/-- `A000404(n+1)*A135784(n+1)` -/
def P17950766814019889875.Spec : Prop :=
  ∀ n, P17950766814019889875.a n = A050803 (n + 1)

end A050803

/-! ## A050803.P12554684704837898979

`A135786(n+1)/A000404(n+1)`
-/

namespace A050803.P12554684704837898979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135786 (n + 1) : ℚ) / (A000404 (n + 1) : ℚ)

end

end A050803.P12554684704837898979

namespace A050803

/-- `A135786(n+1)/A000404(n+1)` -/
def P12554684704837898979.Spec : Prop :=
  ∀ n, P12554684704837898979.a n = (A050803 (n + 1) : ℚ)

end A050803

/-! ## A050803.P10150147938770469565

`A135787(n+1)/A135784(n+1)`
-/

namespace A050803.P10150147938770469565
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135787 (n + 1) : ℚ) / (A135784 (n + 1) : ℚ)

end

end A050803.P10150147938770469565

namespace A050803

/-- `A135787(n+1)/A135784(n+1)` -/
def P10150147938770469565.Spec : Prop :=
  ∀ n, P10150147938770469565.a n = (A050803 (n + 1) : ℚ)

end A050803

/-! ## A050803.P7894102588523383778

`A135787(n+1)/A000404(n+1)²`
-/

namespace A050803.P7894102588523383778
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135787 (n + 1) : ℚ) / (A000404 (n + 1) ^ 2 : ℚ)

end

end A050803.P7894102588523383778

namespace A050803

/-- `A135787(n+1)/A000404(n+1)²` -/
def P7894102588523383778.Spec : Prop :=
  ∀ n, P7894102588523383778.a n = (A050803 (n + 1) : ℚ)

end A050803

/-! ## A050803.P7182779859866000950

`sqrt(A135784(n+1)*A135786(n+1))`
-/

namespace A050803.P7182779859866000950
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A135784 (n + 1) * A135786 (n + 1) : ℝ)

end

end A050803.P7182779859866000950

namespace A050803

/-- `sqrt(A135784(n+1)*A135786(n+1))` -/
def P7182779859866000950.Spec : Prop :=
  ∀ n, P7182779859866000950.a n = (A050803 (n + 1) : ℝ)

end A050803

/-! ## A050803.P15671105353289593458

`A135786(n+1)²/A135787(n+1)`
-/

namespace A050803.P15671105353289593458
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135786 (n + 1) ^ 2 : ℚ) / (A135787 (n + 1) : ℚ)

end

end A050803.P15671105353289593458

namespace A050803

/-- `A135786(n+1)²/A135787(n+1)` -/
def P15671105353289593458.Spec : Prop :=
  ∀ n, P15671105353289593458.a n = (A050803 (n + 1) : ℚ)

end A050803

/-! ## A050803.P4301537092191698804

`A000404(A000027(n+1))²²/A000404(n+1)`
-/

namespace A050803.P4301537092191698804
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A000404 (A000027 (n + 1)).toNat ^ 2) ^ 2 : ℚ) / (A000404 (n + 1) : ℚ)

end

end A050803.P4301537092191698804

namespace A050803

/-- `A000404(A000027(n+1))²²/A000404(n+1)` -/
def P4301537092191698804.Spec : Prop :=
  ∀ n, P4301537092191698804.a n = (A050803 (n + 1) : ℚ)

end A050803

/-! ## A050803.P4024616847222037127

`A135786(n+1)*A135787(n+1)/A135788(n+1)`
-/

namespace A050803.P4024616847222037127
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135786 (n + 1) * A135787 (n + 1) : ℚ) / (A135788 (n + 1) : ℚ)

end

end A050803.P4024616847222037127

namespace A050803

/-- `A135786(n+1)*A135787(n+1)/A135788(n+1)` -/
def P4024616847222037127.Spec : Prop :=
  ∀ n, P4024616847222037127.a n = (A050803 (n + 1) : ℚ)

end A050803

/-! ## A050803.P4908520529089144659

`A135787(n+1)/A000290(A135787(n+1)/A135786(n+1))`
-/

namespace A050803.P4908520529089144659
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135787 (n + 1) : ℚ) / (A000290 (SequenceMachineLib.roundAway ((A135787 (n + 1) : ℚ) / (A135786 (n + 1) : ℚ))).toNat : ℚ)

end

end A050803.P4908520529089144659

namespace A050803

/-- `A135787(n+1)/A000290(A135787(n+1)/A135786(n+1))` -/
def P4908520529089144659.Spec : Prop :=
  ∀ n, P4908520529089144659.a n = (A050803 (n + 1) : ℚ)

end A050803

/-! ## A050803.P12495700241945875853

`A008218(A339273(n+1))`
-/

namespace A050803.P12495700241945875853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008218 (A339273 (n + 1)).toNat

end

end A050803.P12495700241945875853

namespace A050803

/-- `A008218(A339273(n+1))` -/
def P12495700241945875853.Spec : Prop :=
  ∀ n, P12495700241945875853.a n = A050803 (n + 1)

end A050803

/-! ## A050803.P14252472029256332709

`∩[A000578(n), A266927(n+1)]`
-/

namespace A050803.P14252472029256332709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266927 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A050803.P14252472029256332709

namespace A050803

/-- `∩[A000578(n), A266927(n+1)]` -/
def P14252472029256332709.Spec : Prop :=
  ∀ n, (P14252472029256332709.a n : ℤ) = A050803 (n + 1)

end A050803

/-! ## A050803.P4171672224769556548

`∩[A109900(n), A266927(n+1)]`
-/

namespace A050803.P4171672224769556548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109900 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266927 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A050803.P4171672224769556548

namespace A050803

/-- `∩[A109900(n), A266927(n+1)]` -/
def P4171672224769556548.Spec : Prop :=
  ∀ n, (P4171672224769556548.a n : ℤ) = A050803 (n + 1)

end A050803

/-!
# A050804: Numbers n such that n^3 is the sum of two nonzero squares in exactly one way.

The programs for A050804, the canonical program `A050804.P602634809057237247` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050804 has offset 1).

The definition of A050804 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A050804.P602634809057237247

`A081324(n+2)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A050804

/-- `A081324(n+2)` -/
def P602634809057237247.Spec : Prop :=
  ∀ n, P602634809057237247.a n = A050804 (n + 1)

theorem P602634809057237247.correct : P602634809057237247.Spec := by
  intro n
  simp only [A050804, Nat.add_sub_cancel]

end A050804

/-! ## A050804.P8247120289795397001

`2*A004144(1+n)²`
-/

namespace A050804.P8247120289795397001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004144 (1 + n) ^ 2

end

end A050804.P8247120289795397001

namespace A050804

/-- `2*A004144(1+n)²` -/
def P8247120289795397001.Spec : Prop :=
  ∀ n, P8247120289795397001.a n = A050804 (n + 1)

end A050804

/-! ## A050804.P5194578311663840994

`2*A004144(n+1)^2`
-/

namespace A050804.P5194578311663840994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004144 (n + 1) ^ 2

end

end A050804.P5194578311663840994

namespace A050804

/-- `2*A004144(n+1)^2` -/
def P5194578311663840994.Spec : Prop :=
  ∀ n, P5194578311663840994.a n = A050804 (n + 1)

end A050804

/-! ## A050804.P178141452606159273

`2*A004144(A000027(n+1))*A004144(n+1)`
-/

namespace A050804.P178141452606159273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A004144 (A000027 (n + 1)).toNat * A004144 (n + 1))

end

end A050804.P178141452606159273

namespace A050804

/-- `2*A004144(A000027(n+1))*A004144(n+1)` -/
def P178141452606159273.Spec : Prop :=
  ∀ n, P178141452606159273.a n = A050804 (n + 1)

end A050804

/-! ## A050804.P17151827641797696239

`2*A000548(n+1)`
-/

namespace A050804.P17151827641797696239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000548 (n + 1)

end

end A050804.P17151827641797696239

namespace A050804

/-- `2*A000548(n+1)` -/
def P17151827641797696239.Spec : Prop :=
  ∀ n, P17151827641797696239.a n = A050804 (n + 1)

end A050804

/-! ## A050804.P7749063201201569394

`A000548(n+1)+A004144(n+1)²`
-/

namespace A050804.P7749063201201569394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000548 (n + 1) + A004144 (n + 1) ^ 2

end

end A050804.P7749063201201569394

namespace A050804

/-- `A000548(n+1)+A004144(n+1)²` -/
def P7749063201201569394.Spec : Prop :=
  ∀ n, P7749063201201569394.a n = A050804 (n + 1)

end A050804

/-! ## A050804.P11129906466485167949

`A000548(A000027(n+1))+A000548(n+1)`
-/

namespace A050804.P11129906466485167949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000548 (A000027 (n + 1)).toNat + A000548 (n + 1)

end

end A050804.P11129906466485167949

namespace A050804

/-- `A000548(A000027(n+1))+A000548(n+1)` -/
def P11129906466485167949.Spec : Prop :=
  ∀ n, P11129906466485167949.a n = A050804 (n + 1)

end A050804

/-! ## A050804.P8599605676068496667

`2*eq[4, A046109(n)]²`
-/

namespace A050804.P8599605676068496667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046109 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A050804.P8599605676068496667

namespace A050804

/-- `2*eq[4, A046109(n)]²` -/
def P8599605676068496667.Spec : Prop :=
  ∀ n, (P8599605676068496667.a n : ℤ) = A050804 (n + 1)

end A050804

/-! ## A050804.P17112747937205995928

`record[2*A072438(n+1)²]`
-/

namespace A050804.P17112747937205995928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A072438 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A050804.P17112747937205995928

namespace A050804

/-- `record[2*A072438(n+1)²]` -/
def P17112747937205995928.Spec : Prop :=
  ∀ n, P17112747937205995928.a n = A050804 (n + 1)

end A050804

/-! ## A050804.P12297849112432813809

`record[(3-A286361(n+1))*(n+1)²]`
-/

namespace A050804.P12297849112432813809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - A286361 (n + 1)) * ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A050804.P12297849112432813809

namespace A050804

/-- `record[(3-A286361(n+1))*(n+1)²]` -/
def P12297849112432813809.Spec : Prop :=
  ∀ n, P12297849112432813809.a n = A050804 (n + 1)

end A050804

/-! ## A050804.P4285543586405495628

`A001105(A004144(n+1))`
-/

namespace A050804.P4285543586405495628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001105 (A004144 (n + 1)).toNat

end

end A050804.P4285543586405495628

namespace A050804

/-- `A001105(A004144(n+1))` -/
def P4285543586405495628.Spec : Prop :=
  ∀ n, P4285543586405495628.a n = A050804 (n + 1)

end A050804

/-! ## A050804.P10242503528571075653

`record[A139098(n+1)/A046109(n+1)]`
-/

namespace A050804.P10242503528571075653
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139098 (n + 1) : ℚ) / (A046109 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A050804.P10242503528571075653

namespace A050804

/-- `record[A139098(n+1)/A046109(n+1)]` -/
def P10242503528571075653.Spec : Prop :=
  ∀ n, P10242503528571075653.a n = (A050804 (n + 1) : ℚ)

end A050804

/-! ## A050804.P10812782552094242348

`A000548(n+1)+A000290(A000548(n+1)/A004144(n+1))`
-/

namespace A050804.P10812782552094242348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000548 (n + 1) + A000290 (SequenceMachineLib.roundAway ((A000548 (n + 1) : ℚ) / (A004144 (n + 1) : ℚ))).toNat

end

end A050804.P10812782552094242348

namespace A050804

/-- `A000548(n+1)+A000290(A000548(n+1)/A004144(n+1))` -/
def P10812782552094242348.Spec : Prop :=
  ∀ n, P10812782552094242348.a n = A050804 (n + 1)

end A050804

/-! ## A050804.P16628130910396035399

`record[(n+1)*A072438(2*(n+1))]`
-/

namespace A050804.P16628130910396035399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A072438 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A050804.P16628130910396035399

namespace A050804

/-- `record[(n+1)*A072438(2*(n+1))]` -/
def P16628130910396035399.Spec : Prop :=
  ∀ n, P16628130910396035399.a n = A050804 (n + 1)

end A050804

/-! ## A050804.P5874186577932709369

`A000290(2*A004144(n+1))/2`
-/

namespace A050804.P5874186577932709369
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000290 (2 * A004144 (n + 1)).toNat : ℚ) / 2

end

end A050804.P5874186577932709369

namespace A050804

/-- `A000290(2*A004144(n+1))/2` -/
def P5874186577932709369.Spec : Prop :=
  ∀ n, P5874186577932709369.a n = (A050804 (n + 1) : ℚ)

end A050804

/-! ## A050804.P5593799814753097674

`record[A072438(n+2)*A260437(n+2)]`
-/

namespace A050804.P5593799814753097674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072438 (n + 2) * A260437 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A050804.P5593799814753097674

namespace A050804

/-- `record[A072438(n+2)*A260437(n+2)]` -/
def P5593799814753097674.Spec : Prop :=
  ∀ n, P5593799814753097674.a n = A050804 (n + 1)

end A050804

/-! ## A050804.P18357566253664968040

`record[A072438(n+2)*A278529(n+2)]`
-/

namespace A050804.P18357566253664968040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072438 (n + 2) * A278529 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A050804.P18357566253664968040

namespace A050804

/-- `record[A072438(n+2)*A278529(n+2)]` -/
def P18357566253664968040.Spec : Prop :=
  ∀ n, P18357566253664968040.a n = A050804 (n + 1)

end A050804

/-! ## A050804.P252236475752080680

`∩[A001105(n), A125853(n+1)]`
-/

namespace A050804.P252236475752080680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001105 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125853 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A050804.P252236475752080680

namespace A050804

/-- `∩[A001105(n), A125853(n+1)]` -/
def P252236475752080680.Spec : Prop :=
  ∀ n, (P252236475752080680.a n : ℤ) = A050804 (n + 1)

end A050804

/-! ## A050804.P18301065248657852994

`∩[A094147(n+1), A125853(n+1)]`
-/

namespace A050804.P18301065248657852994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094147 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125853 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A050804.P18301065248657852994

namespace A050804

/-- `∩[A094147(n+1), A125853(n+1)]` -/
def P18301065248657852994.Spec : Prop :=
  ∀ n, (P18301065248657852994.a n : ℤ) = A050804 (n + 1)

end A050804

/-! ## A050804.P16387516622919497336

`∩[A125853(n+1), A249096(n+1)]`
-/

namespace A050804.P16387516622919497336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125853 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249096 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A050804.P16387516622919497336

namespace A050804

/-- `∩[A125853(n+1), A249096(n+1)]` -/
def P16387516622919497336.Spec : Prop :=
  ∀ n, (P16387516622919497336.a n : ℤ) = A050804 (n + 1)

end A050804

/-!
# A050806: Inserting any digit between adjacent digits of prime p produces exactly 1 new prime.

The programs for A050806, there is no canonical definition to state claims against.
-/

/-! ## A050806.P5823040145252790424

`A330696(A082130(n+1)+1)`
-/

namespace A050806.P5823040145252790424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330696 (A082130 (n + 1) + 1).toNat

end

end A050806.P5823040145252790424

/-!
# A050808: Numbers k such that floor(exp(k)) is prime.

The programs for A050808, there is no canonical definition to state claims against.
-/

/-! ## A050808.P17540451156651235675

`ceil(log(A050809(n+1)))`
-/

namespace A050808.P17540451156651235675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log (A050809 (n + 1) : ℝ)⌉

end

end A050808.P17540451156651235675

/-!
# A050809: Primes of the form floor( exp(k) ).

The programs for A050809, there is no canonical definition to state claims against.
-/

/-! ## A050809.P4409000293638659520

`A000149(A050808(n+1))`
-/

namespace A050809.P4409000293638659520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000149 (A050808 (n + 1)).toNat

end

end A050809.P4409000293638659520

/-!
# A050811: Partition numbers rounded to nearest integer given by the Hardy-Ramanujan approximate formula.

The programs for A050811, the canonical program `A050811.P12694469059268213063` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050811 has offset 1).

The definition of A050811 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A050811.P12694469059268213063

`round(exp(π*sqrt(2*(n+1)/3))/(4*(n+1)*sqrt(3)))`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A050811

/-- `round(exp(π*sqrt(2*(n+1)/3))/(4*(n+1)*sqrt(3)))` -/
def P12694469059268213063.Spec : Prop :=
  ∀ n, P12694469059268213063.a n = A050811 (n + 1)

theorem P12694469059268213063.correct : P12694469059268213063.Spec := by
  intro n
  simp only [A050811, Nat.add_sub_cancel]

end A050811

/-! ## A050811.P819816277058720000

`A067661(2*(n+2))+A055642(A000079(n))`
-/

namespace A050811.P819816277058720000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067661 (2 * (n + 2)) + A055642 (A000079 n).toNat

end

end A050811.P819816277058720000

namespace A050811

/-- `A067661(2*(n+2))+A055642(A000079(n))` -/
def P819816277058720000.Spec : Prop :=
  ∀ n, P819816277058720000.a n = A050811 (n + 1)

end A050811

/-! ## A050811.P5753685502506351808

`A067661(2*(n+2))+A055642(A000325(n))`
-/

namespace A050811.P5753685502506351808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067661 (2 * (n + 2)) + A055642 (A000325 n).toNat

end

end A050811.P5753685502506351808

namespace A050811

/-- `A067661(2*(n+2))+A055642(A000325(n))` -/
def P5753685502506351808.Spec : Prop :=
  ∀ n, P5753685502506351808.a n = A050811 (n + 1)

end A050811

/-! ## A050811.P16734812545512203791

`A352131(A042965(3*n+2)+10)+1`
-/

namespace A050811.P16734812545512203791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352131 (A042965 (3 * n + 2) + 10).toNat + 1

end

end A050811.P16734812545512203791

namespace A050811

/-- `A352131(A042965(3*n+2)+10)+1` -/
def P16734812545512203791.Spec : Prop :=
  ∀ n, P16734812545512203791.a n = A050811 (n + 1)

end A050811

/-! ## A050811.P106428899656966863

`A088141(A222083(n)+A000040(n+1))`
-/

namespace A050811.P106428899656966863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088141 (A222083 n + A000040 (n + 1)).toNat

end

end A050811.P106428899656966863

namespace A050811

/-- `A088141(A222083(n)+A000040(n+1))` -/
def P106428899656966863.Spec : Prop :=
  ∀ n, P106428899656966863.a n = A050811 (n + 1)

end A050811

/-!
# A050813: Numbers n not palindromic in any base b, 2 <= b <= 10.

The programs for A050813, there is no canonical definition to state claims against.
-/

/-! ## A050813.P9204670020984941668

`eq[0, A050812(n)]`
-/

namespace A050813.P9204670020984941668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050812 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A050813.P9204670020984941668

/-! ## A050813.P13366268005831807177

`lt[A050812(1+n), 1]+1`
-/

namespace A050813.P13366268005831807177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050812 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A050813.P13366268005831807177

/-! ## A050813.P342725359372582237

`lt[A050812(n), A000038(n)!]`
-/

namespace A050813.P342725359372582237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050812 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A000038 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A050813.P342725359372582237

/-! ## A050813.P7728592921543964579

`lt[A050812(n)+1, A040000(n)]`
-/

namespace A050813.P7728592921543964579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050812 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A050813.P7728592921543964579

/-! ## A050813.P15567326908434397393

`lt[A050812(n), A167876(n)+1]`
-/

namespace A050813.P15567326908434397393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050812 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167876 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A050813.P15567326908434397393

/-! ## A050813.P15591189974674120816

`lt[A050812(n)*A288994(n), lcm(6, n)]`
-/

namespace A050813.P15591189974674120816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050812 n * A288994 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 6 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A050813.P15591189974674120816

/-! ## A050813.P9693140687453552351

`lt[(A000009(n)*A050812(n))², 1]`
-/

namespace A050813.P9693140687453552351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000009 n * A050812 n) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A050813.P9693140687453552351

/-!
# A050815: Number of positive Fibonacci numbers with n decimal digits.

The programs for A050815, there is no canonical definition to state claims against.
-/

/-! ## A050815.P10985954789371361917

`A072354(n+2)-A072354(n+1)`
-/

namespace A050815.P10985954789371361917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072354 (n + 2) - A072354 (n + 1)

end

end A050815.P10985954789371361917

/-! ## A050815.P4259776765791405240

`Δ[A072354(n+1)]`
-/

namespace A050815.P4259776765791405240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072354 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A050815.P4259776765791405240

/-! ## A050815.P5411339387335435668

`A098842(n+1)-A000007(n)`
-/

namespace A050815.P5411339387335435668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098842 (n + 1) - A000007 n

end

end A050815.P5411339387335435668

/-! ## A050815.P12519300230485466875

`min(A072353(n+1), A098842(n+1))`
-/

namespace A050815.P12519300230485466875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A072353 (n + 1)) (A098842 (n + 1))

end

end A050815.P12519300230485466875

/-! ## A050815.P4349690674340847091

`runs[A060384(n+1)]`
-/

namespace A050815.P4349690674340847091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060384 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A050815.P4349690674340847091

/-!
# A050816: Fibonacci(k) ending with digits of its index number k.

The programs for A050816, there is no canonical definition to state claims against.
-/

/-! ## A050816.P3561703256101220748

`A000045(A000350(1+n))`
-/

namespace A050816.P3561703256101220748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A000350 (1 + n)).toNat

end

end A050816.P3561703256101220748

/-! ## A050816.P8450159906737810615

`A212804(A000350(n+1)+1)`
-/

namespace A050816.P8450159906737810615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (A000350 (n + 1) + 1).toNat

end

end A050816.P8450159906737810615

/-!
# A050820: Odd numbers in the sequence generated by a(n)=|a(n-1)+2a(n-2)-n|.

The programs for A050820, the canonical program `A050820.P12739032107343842795` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050820 has offset 1).

The definition of A050820 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A050820.P12739032107343842795

`A005210(or(1, n)+n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A050820

/-- `A005210(or(1, n)+n)` -/
def P12739032107343842795.Spec : Prop :=
  ∀ n, P12739032107343842795.a n = A050820 (n + 1)

theorem P12739032107343842795.correct : P12739032107343842795.Spec := by
  intro n
  simp only [A050820, Nat.add_sub_cancel]

end A050820

/-! ## A050820.P6111766540812396173

`filter[A005210(1+n), and(1, #)]`
-/

namespace A050820.P6111766540812396173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005210 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.land 1 (f1 j) = 1) n)

end

end A050820.P6111766540812396173

namespace A050820

/-- `filter[A005210(1+n), and(1, #)]` -/
def P6111766540812396173.Spec : Prop :=
  ∀ n, P6111766540812396173.a n = A050820 (n + 1)

end A050820

/-! ## A050820.P3967787565021467058

`filter[A005210(n+1), A000035(#)]`
-/

namespace A050820.P3967787565021467058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005210 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A050820.P3967787565021467058

namespace A050820

/-- `filter[A005210(n+1), A000035(#)]` -/
def P3967787565021467058.Spec : Prop :=
  ∀ n, P3967787565021467058.a n = A050820 (n + 1)

end A050820

/-!
# A050821: Even numbers in the sequence generated by a(n)=|a(n-1)+2a(n-2)-n| where a(0)=a(1)=1.

The programs for A050821, the canonical program `A050821.P10141084518151095163` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050821 has offset 1).

The definition of A050821 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A050821.P10141084518151095163

`A005210(or(1, 2+n)+n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A050821

/-- `A005210(or(1, 2+n)+n)` -/
def P10141084518151095163.Spec : Prop :=
  ∀ n, P10141084518151095163.a n = A050821 (n + 1)

theorem P10141084518151095163.correct : P10141084518151095163.Spec := by
  intro n
  simp only [A050821, Nat.add_sub_cancel]

end A050821

/-! ## A050821.P7775242529934679536

`2*A039727(n+2)`
-/

namespace A050821.P7775242529934679536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A039727 (n + 2)

end

end A050821.P7775242529934679536

namespace A050821

/-- `2*A039727(n+2)` -/
def P7775242529934679536.Spec : Prop :=
  ∀ n, P7775242529934679536.a n = A050821 (n + 1)

end A050821

/-! ## A050821.P13376800019401979525

`A005843(A039727(n+2))`
-/

namespace A050821.P13376800019401979525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A039727 (n + 2)).toNat

end

end A050821.P13376800019401979525

namespace A050821

/-- `A005843(A039727(n+2))` -/
def P13376800019401979525.Spec : Prop :=
  ∀ n, P13376800019401979525.a n = A050821 (n + 1)

end A050821

/-! ## A050821.P14664791906027647003

`filter[A005210(n+1), A059841(#)]`
-/

namespace A050821.P14664791906027647003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005210 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A050821.P14664791906027647003

namespace A050821

/-- `filter[A005210(n+1), A059841(#)]` -/
def P14664791906027647003.Spec : Prop :=
  ∀ n, P14664791906027647003.a n = A050821 (n + 1)

end A050821

/-!
# A050822: Odd numbers in Hofstadter Q-sequence a(n)=a(n-a(n-1))+a(n-a(n-2)).

The programs for A050822, the canonical program `A050822.P4692462472163273837` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050822 has offset 1).

The definition of A050822 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4875 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A050822.P17161445259201998544

`filter[A005185(n+1), #%2]`
-/

namespace A050822.P17161445259201998544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 2 = 1) n)

end

end A050822.P17161445259201998544

namespace A050822

/-- `filter[A005185(n+1), #%2]` -/
def P17161445259201998544.Spec : Prop :=
  ∀ n, P17161445259201998544.a n = A050822 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17161445259201998544.correct : P17161445259201998544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A050822] [A050822.P17161445259201998544.f1, A050822.P17161445259201998544.a, A050822.P4692462472163273837.f1, A050822.P4692462472163273837.a] [A000035, A000035.P2023072528413494694.a, A005185, A005185.P15523785795587217945.a]

end A050822

/-! ## A050822.P4692462472163273837

`filter[A005185(n+1), A000035(#)]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A050822

/-- `filter[A005185(n+1), A000035(#)]` -/
def P4692462472163273837.Spec : Prop :=
  ∀ n, P4692462472163273837.a n = A050822 (n + 1)

theorem P4692462472163273837.correct : P4692462472163273837.Spec := by
  intro n
  simp only [A050822, Nat.add_sub_cancel]

end A050822

/-! ## A050822.P6686818302589689398

`filter[A005185(1+n), A001511(#)]`
-/

namespace A050822.P6686818302589689398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001511 (f1 j).toNat = 1) n)

end

end A050822.P6686818302589689398

namespace A050822

/-- `filter[A005185(1+n), A001511(#)]` -/
def P6686818302589689398.Spec : Prop :=
  ∀ n, P6686818302589689398.a n = A050822 (n + 1)

end A050822

/-! ## A050822.P10087027887453181070

`filter[A005185(n+1), A006519(#)]`
-/

namespace A050822.P10087027887453181070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A006519 (f1 j).toNat = 1) n)

end

end A050822.P10087027887453181070

namespace A050822

/-- `filter[A005185(n+1), A006519(#)]` -/
def P10087027887453181070.Spec : Prop :=
  ∀ n, P10087027887453181070.a n = A050822 (n + 1)

end A050822

/-! ## A050822.P7701713526328308613

`filter[A005185(n+1), A040297(#)]`
-/

namespace A050822.P7701713526328308613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A040297 (f1 j).toNat = 1) n)

end

end A050822.P7701713526328308613

namespace A050822

/-- `filter[A005185(n+1), A040297(#)]` -/
def P7701713526328308613.Spec : Prop :=
  ∀ n, P7701713526328308613.a n = A050822 (n + 1)

end A050822

/-! ## A050822.P1054892327382575506

`filter[A005185(n+1), A040699(#)]`
-/

namespace A050822.P1054892327382575506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A040699 (f1 j).toNat = 1) n)

end

end A050822.P1054892327382575506

namespace A050822

/-- `filter[A005185(n+1), A040699(#)]` -/
def P1054892327382575506.Spec : Prop :=
  ∀ n, P1054892327382575506.a n = A050822 (n + 1)

end A050822

/-! ## A050822.P1961153168469054285

`filter[A005185(n+1), A055874(#)]`
-/

namespace A050822.P1961153168469054285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A055874 (f1 j).toNat = 1) n)

end

end A050822.P1961153168469054285

namespace A050822

/-- `filter[A005185(n+1), A055874(#)]` -/
def P1961153168469054285.Spec : Prop :=
  ∀ n, P1961153168469054285.a n = A050822 (n + 1)

end A050822

/-! ## A050822.P3222005832722039803

`A005185(eq[1, A005185(n+1)%2]+1)`
-/

namespace A050822.P3222005832722039803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005185 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A050822.P3222005832722039803

namespace A050822

/-- `A005185(eq[1, A005185(n+1)%2]+1)` -/
def P3222005832722039803.Spec : Prop :=
  ∀ n, P3222005832722039803.a n = A050822 (n + 1)

end A050822

/-!
# A050823: Even numbers in Hofstadter Q-sequence a(n)=a(n-a(n-1))+a(n-a(n-2)).

The programs for A050823, the canonical program `A050823.P5939543416348710426` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050823 has offset 1).

The definition of A050823 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5125 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A050823.P6403232362929395018

`2*A039728(1+n)`
-/

namespace A050823.P6403232362929395018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A039728 (1 + n)

end

end A050823.P6403232362929395018

namespace A050823

/-- `2*A039728(1+n)` -/
def P6403232362929395018.Spec : Prop :=
  ∀ n, P6403232362929395018.a n = A050823 (n + 1)

end A050823

/-! ## A050823.P11028024269167277117

`A004277(A039728(1+n))`
-/

namespace A050823.P11028024269167277117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A039728 (1 + n)).toNat

end

end A050823.P11028024269167277117

namespace A050823

/-- `A004277(A039728(1+n))` -/
def P11028024269167277117.Spec : Prop :=
  ∀ n, P11028024269167277117.a n = A050823 (n + 1)

end A050823

/-! ## A050823.P1419015823496083171

`A005843(A039728(abs(xor(n, -1))))`
-/

namespace A050823.P1419015823496083171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A039728 |Int.xor (n : ℤ) (-1)|.toNat).toNat

end

end A050823.P1419015823496083171

namespace A050823

/-- `A005843(A039728(abs(xor(n, -1))))` -/
def P1419015823496083171.Spec : Prop :=
  ∀ n, P1419015823496083171.a n = A050823 (n + 1)

end A050823

/-! ## A050823.P9209637994545925026

`A039728(n+1)+A039728(n+1)`
-/

namespace A050823.P9209637994545925026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039728 (n + 1) + A039728 (n + 1)

end

end A050823.P9209637994545925026

namespace A050823

/-- `A039728(n+1)+A039728(n+1)` -/
def P9209637994545925026.Spec : Prop :=
  ∀ n, P9209637994545925026.a n = A050823 (n + 1)

end A050823

/-! ## A050823.P5316854760778821450

`filter[A005185(n+1), A000034(#)]`
-/

namespace A050823.P5316854760778821450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000034 (f1 j).toNat = 1) n)

end

end A050823.P5316854760778821450

namespace A050823

/-- `filter[A005185(n+1), A000034(#)]` -/
def P5316854760778821450.Spec : Prop :=
  ∀ n, P5316854760778821450.a n = A050823 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5316854760778821450.correct : P5316854760778821450.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A050823] [A050823.P5316854760778821450.f1, A050823.P5316854760778821450.a, A050823.P5939543416348710426.f1, A050823.P5939543416348710426.a] [A000034, A000034.P10773112074177680709.a, A005185, A005185.P15523785795587217945.a, A059841, A059841.P7264174615531153985.a]

end A050823

/-! ## A050823.P18109981409253592780

`filter[A005185(n+1), A010684(#)]`
-/

namespace A050823.P18109981409253592780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010684 (f1 j).toNat = 1) n)

end

end A050823.P18109981409253592780

namespace A050823

/-- `filter[A005185(n+1), A010684(#)]` -/
def P18109981409253592780.Spec : Prop :=
  ∀ n, P18109981409253592780.a n = A050823 (n + 1)

end A050823

/-! ## A050823.P17798421226043616169

`filter[A005185(n+1), A010686(#)]`
-/

namespace A050823.P17798421226043616169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010686 (f1 j).toNat = 1) n)

end

end A050823.P17798421226043616169

namespace A050823

/-- `filter[A005185(n+1), A010686(#)]` -/
def P17798421226043616169.Spec : Prop :=
  ∀ n, P17798421226043616169.a n = A050823 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17798421226043616169.correct : P17798421226043616169.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A050823] [A050823.P17798421226043616169.f1, A050823.P17798421226043616169.a, A050823.P5939543416348710426.f1, A050823.P5939543416348710426.a] [A005185, A005185.P15523785795587217945.a, A010686, A010686.P2703131676559570526.a, A059841, A059841.P7264174615531153985.a]

end A050823

/-! ## A050823.P9849002779816314642

`filter[A005185(n+1), A033999(#)]`
-/

namespace A050823.P9849002779816314642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A033999 (f1 j).toNat = 1) n)

end

end A050823.P9849002779816314642

namespace A050823

/-- `filter[A005185(n+1), A033999(#)]` -/
def P9849002779816314642.Spec : Prop :=
  ∀ n, P9849002779816314642.a n = A050823 (n + 1)

end A050823

/-! ## A050823.P1819521150415001230

`filter[A005185(n+1), A055396(#)]`
-/

namespace A050823.P1819521150415001230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A055396 (f1 j).toNat = 1) n)

end

end A050823.P1819521150415001230

namespace A050823

/-- `filter[A005185(n+1), A055396(#)]` -/
def P1819521150415001230.Spec : Prop :=
  ∀ n, P1819521150415001230.a n = A050823 (n + 1)

end A050823

/-! ## A050823.P5939543416348710426

`filter[A005185(n+1), A059841(#)]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A050823

/-- `filter[A005185(n+1), A059841(#)]` -/
def P5939543416348710426.Spec : Prop :=
  ∀ n, P5939543416348710426.a n = A050823 (n + 1)

theorem P5939543416348710426.correct : P5939543416348710426.Spec := by
  intro n
  simp only [A050823, Nat.add_sub_cancel]

end A050823

/-! ## A050823.P4027908520450133711

`filter[A005185(n+3), A135528(#)]`
-/

namespace A050823.P4027908520450133711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A050823.P4027908520450133711

namespace A050823

/-- `filter[A005185(n+3), A135528(#)]` -/
def P4027908520450133711.Spec : Prop :=
  ∀ n, P4027908520450133711.a n = A050823 (n + 1)

end A050823

/-! ## A050823.P3627461924258693034

`filter[A005185(n+3), A266591(#)]`
-/

namespace A050823.P3627461924258693034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A050823.P3627461924258693034

namespace A050823

/-- `filter[A005185(n+3), A266591(#)]` -/
def P3627461924258693034.Spec : Prop :=
  ∀ n, P3627461924258693034.a n = A050823 (n + 1)

end A050823

/-!
# A050824: Odd numbers in the sequence generated by a(n) = a(a(n-1)-1)+a(n+1-a(n-1)).

The programs for A050824, the canonical program `A050824.P12582433873697341462` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050824 has offset 1).

The definition of A050824 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5002 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A050824.P12582433873697341462

`filter[A006161(1+n), A000035(#)]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A050824

/-- `filter[A006161(1+n), A000035(#)]` -/
def P12582433873697341462.Spec : Prop :=
  ∀ n, P12582433873697341462.a n = A050824 (n + 1)

theorem P12582433873697341462.correct : P12582433873697341462.Spec := by
  intro n
  simp only [A050824, Nat.add_sub_cancel]

end A050824

/-! ## A050824.P16651038980019655836

`A006161(eq[1, A006161(n+1)%2]+1)`
-/

namespace A050824.P16651038980019655836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006161 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006161 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A050824.P16651038980019655836

namespace A050824

/-- `A006161(eq[1, A006161(n+1)%2]+1)` -/
def P16651038980019655836.Spec : Prop :=
  ∀ n, P16651038980019655836.a n = A050824 (n + 1)

end A050824

/-!
# A050825: Even numbers in the sequence generated by a(n)=a(a(n-1)-1)+a(n+1-a(n-1)).

The programs for A050825, there is no canonical definition to state claims against.
-/

/-! ## A050825.P6699605076159526033

`2*A051134(1+n)`
-/

namespace A050825.P6699605076159526033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051134 (1 + n)

end

end A050825.P6699605076159526033

/-! ## A050825.P3585904042321654934

`A004277(A051134(1+n))`
-/

namespace A050825.P3585904042321654934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A051134 (1 + n)).toNat

end

end A050825.P3585904042321654934

/-! ## A050825.P4684423923991703551

`A005843(A051134(n+1))`
-/

namespace A050825.P4684423923991703551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A051134 (n + 1)).toNat

end

end A050825.P4684423923991703551

/-! ## A050825.P14130676219916035206

`A004275(A051134(1+n)+1)`
-/

namespace A050825.P14130676219916035206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A051134 (1 + n) + 1).toNat

end

end A050825.P14130676219916035206

/-! ## A050825.P17355927868203747207

`A005408(A051134(n+1)-1)+1`
-/

namespace A050825.P17355927868203747207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A051134 (n + 1) - 1).toNat + 1

end

end A050825.P17355927868203747207

/-! ## A050825.P2099486341870230804

`A051134(root(n+1, 2)²)+A051134(n+1)`
-/

namespace A050825.P2099486341870230804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051134 (SequenceMachineLib.roundAway (((n + 1 : ℝ) ^ (1 / (2 : ℝ))) ^ 2)).toNat + A051134 (n + 1)

end

end A050825.P2099486341870230804

/-! ## A050825.P15784317413181460805

`filter[A006161(n+1), A059841(#)]`
-/

namespace A050825.P15784317413181460805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006161 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A050825.P15784317413181460805

/-! ## A050825.P15714049675965625503

`filter[A006161(n+3), A135528(#)]`
-/

namespace A050825.P15714049675965625503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006161 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A050825.P15714049675965625503

/-! ## A050825.P9940026873332344601

`filter[A006161(n+3), A266591(#)]`
-/

namespace A050825.P9940026873332344601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006161 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A050825.P9940026873332344601

/-! ## A050825.P16095324577921664665

`A051134(n+1)+A000194(A051134(n+1)²)`
-/

namespace A050825.P16095324577921664665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051134 (n + 1) + A000194 (A051134 (n + 1) ^ 2).toNat

end

end A050825.P16095324577921664665

/-!
# A050826: Odd numbers in the sequence generated by a(n)=a(a(n-2))+a(n-a(n-2)).

The programs for A050826, the canonical program `A050826.P10860839900887988286` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050826 has offset 1).

The definition of A050826 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4949 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A050826.P1975420603276947559

`filter[A005229(n+1), #%2]`
-/

namespace A050826.P1975420603276947559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005229 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 2 = 1) n)

end

end A050826.P1975420603276947559

namespace A050826

/-- `filter[A005229(n+1), #%2]` -/
def P1975420603276947559.Spec : Prop :=
  ∀ n, P1975420603276947559.a n = A050826 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1975420603276947559.correct : P1975420603276947559.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A050826] [A050826.P1975420603276947559.f1, A050826.P1975420603276947559.a, A050826.P10860839900887988286.f1, A050826.P10860839900887988286.a] [A000035, A000035.P2023072528413494694.a, A005229, A005229.P11621927248814227428.a]

end A050826

/-! ## A050826.P10860839900887988286

`filter[A005229(n+1), A000035(#)]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A050826

/-- `filter[A005229(n+1), A000035(#)]` -/
def P10860839900887988286.Spec : Prop :=
  ∀ n, P10860839900887988286.a n = A050826 (n + 1)

theorem P10860839900887988286.correct : P10860839900887988286.Spec := by
  intro n
  simp only [A050826, Nat.add_sub_cancel]

end A050826

/-! ## A050826.P2856428331677118547

`filter[A005229(1+n), A006519(#)]`
-/

namespace A050826.P2856428331677118547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005229 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A006519 (f1 j).toNat = 1) n)

end

end A050826.P2856428331677118547

namespace A050826

/-- `filter[A005229(1+n), A006519(#)]` -/
def P2856428331677118547.Spec : Prop :=
  ∀ n, P2856428331677118547.a n = A050826 (n + 1)

end A050826

/-! ## A050826.P16945553974220667883

`filter[A005229(n+1), A040055(#)]`
-/

namespace A050826.P16945553974220667883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005229 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A040055 (f1 j).toNat = 1) n)

end

end A050826.P16945553974220667883

namespace A050826

/-- `filter[A005229(n+1), A040055(#)]` -/
def P16945553974220667883.Spec : Prop :=
  ∀ n, P16945553974220667883.a n = A050826 (n + 1)

end A050826

/-! ## A050826.P8513088474362518819

`filter[A005229(n+1), A340785(#)]`
-/

namespace A050826.P8513088474362518819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005229 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340785 (f1 j).toNat = 1) n)

end

end A050826.P8513088474362518819

namespace A050826

/-- `filter[A005229(n+1), A340785(#)]` -/
def P8513088474362518819.Spec : Prop :=
  ∀ n, P8513088474362518819.a n = A050826 (n + 1)

end A050826

/-! ## A050826.P11006295669784772995

`A005229(eq[1, A005229(n+1)%2]+1)`
-/

namespace A050826.P11006295669784772995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005229 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005229 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A050826.P11006295669784772995

namespace A050826

/-- `A005229(eq[1, A005229(n+1)%2]+1)` -/
def P11006295669784772995.Spec : Prop :=
  ∀ n, P11006295669784772995.a n = A050826 (n + 1)

end A050826

/-!
# A050827: Even numbers in the sequence generated by a(n) = a(a(n-2))+a(n-a(n-2)).

The programs for A050827, the canonical program `A050827.P13246253680963142184` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050827 has offset 1).

The definition of A050827 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A050827.P13246253680963142184

`2*A039729(1+n)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A050827

/-- `2*A039729(1+n)` -/
def P13246253680963142184.Spec : Prop :=
  ∀ n, P13246253680963142184.a n = A050827 (n + 1)

theorem P13246253680963142184.correct : P13246253680963142184.Spec := by
  intro n
  simp only [A050827, Nat.add_sub_cancel]

end A050827

/-! ## A050827.P583149622089688732

`A004277(A039729(n+1))`
-/

namespace A050827.P583149622089688732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A039729 (n + 1)).toNat

end

end A050827.P583149622089688732

namespace A050827

/-- `A004277(A039729(n+1))` -/
def P583149622089688732.Spec : Prop :=
  ∀ n, P583149622089688732.a n = A050827 (n + 1)

end A050827

/-! ## A050827.P16959007207912325153

`A004275(A039729(1+n)+1)`
-/

namespace A050827.P16959007207912325153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A039729 (1 + n) + 1).toNat

end

end A050827.P16959007207912325153

namespace A050827

/-- `A004275(A039729(1+n)+1)` -/
def P16959007207912325153.Spec : Prop :=
  ∀ n, P16959007207912325153.a n = A050827 (n + 1)

end A050827

/-! ## A050827.P9849973172406459532

`A005843(A039729(n+1)%(n+2))`
-/

namespace A050827.P9849973172406459532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (Int.tmod (A039729 (n + 1)) (n + 2 : ℤ)).toNat

end

end A050827.P9849973172406459532

namespace A050827

/-- `A005843(A039729(n+1)%(n+2))` -/
def P9849973172406459532.Spec : Prop :=
  ∀ n, P9849973172406459532.a n = A050827 (n + 1)

end A050827

/-! ## A050827.P18051223747697535034

`A039729(n+1)+A039729(Δ[n²]-n)`
-/

namespace A050827.P18051223747697535034
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039729 (n + 1) + A039729 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat

end

end A050827.P18051223747697535034

namespace A050827

/-- `A039729(n+1)+A039729(Δ[n²]-n)` -/
def P18051223747697535034.Spec : Prop :=
  ∀ n, P18051223747697535034.a n = A050827 (n + 1)

/-- Found by the tactic `unfold_grind`. -/
theorem P18051223747697535034.correct : P18051223747697535034.Spec := by
  sequence_tactic Tactics.unfold_grind [A050827] [A050827.P18051223747697535034.f1, A050827.P18051223747697535034.a, A050827.P13246253680963142184.a] []

end A050827

/-! ## A050827.P4793341862018968316

`filter[A005229(n+1), (-1)^#]`
-/

namespace A050827.P4793341862018968316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005229 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (-1 : ℚ) ^ (f1 j : ℤ) = 1) n)

end

end A050827.P4793341862018968316

namespace A050827

/-- `filter[A005229(n+1), (-1)^#]` -/
def P4793341862018968316.Spec : Prop :=
  ∀ n, P4793341862018968316.a n = A050827 (n + 1)

end A050827

/-! ## A050827.P7376655331833504445

`A000267(A039729(n+1)²)`
-/

namespace A050827.P7376655331833504445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (A039729 (n + 1) ^ 2).toNat

end

end A050827.P7376655331833504445

namespace A050827

/-- `A000267(A039729(n+1)²)` -/
def P7376655331833504445.Spec : Prop :=
  ∀ n, P7376655331833504445.a n = A050827 (n + 1)

end A050827

/-!
# A050828: Odd numbers in the sequence generated by a(n)=a(a(n-3))+a(n-a(n-3)).

The programs for A050828, the canonical program `A050828.P13398057666425004566` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050828 has offset 1).

The definition of A050828 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5062 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A050828.P10851228240641609750

`filter[A006158(n+1), A000035(#)]`
-/

namespace A050828.P10851228240641609750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006158 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A050828.P10851228240641609750

namespace A050828

/-- `filter[A006158(n+1), A000035(#)]` -/
def P10851228240641609750.Spec : Prop :=
  ∀ n, P10851228240641609750.a n = A050828 (n + 1)

end A050828

/-! ## A050828.P13398057666425004566

`A006158(record[(n+1)^and(1, A006158(n+1))])`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A050828

/-- `A006158(record[(n+1)^and(1, A006158(n+1))])` -/
def P13398057666425004566.Spec : Prop :=
  ∀ n, P13398057666425004566.a n = A050828 (n + 1)

theorem P13398057666425004566.correct : P13398057666425004566.Spec := by
  intro n
  simp only [A050828, Nat.add_sub_cancel]

end A050828

/-!
# A050829: Even numbers in the sequence generated by a(n) = a(a(n-3)) + a(n-a(n-3)).

The programs for A050829, there is no canonical definition to state claims against.
-/

/-! ## A050829.P2485501948215697309

`2*A039730(1+n)`
-/

namespace A050829.P2485501948215697309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A039730 (1 + n)

end

end A050829.P2485501948215697309

/-! ## A050829.P12373382496614762586

`A004277(A039730(1+n))`
-/

namespace A050829.P12373382496614762586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A039730 (1 + n)).toNat

end

end A050829.P12373382496614762586

/-! ## A050829.P882725003191120574

`A004275(A039730(n+1)+1)`
-/

namespace A050829.P882725003191120574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A039730 (n + 1) + 1).toNat

end

end A050829.P882725003191120574

/-! ## A050829.P12861019318675075584

`A039730(n+1)+A039730(1+n)`
-/

namespace A050829.P12861019318675075584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039730 (n + 1) + A039730 (1 + n)

end

end A050829.P12861019318675075584

/-! ## A050829.P17340491851486112618

`filter[A006158(n+1), A059841(#)]`
-/

namespace A050829.P17340491851486112618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006158 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A050829.P17340491851486112618

/-! ## A050829.P9533138600653352867

`A000267(A039730(n+1)²)`
-/

namespace A050829.P9533138600653352867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (A039730 (n + 1) ^ 2).toNat

end

end A050829.P9533138600653352867

/-!
# A050830: Numbers k such that 157*2^k-1 is prime.

The programs for A050830, there is no canonical definition to state claims against.
-/

/-! ## A050830.P13274372958548725680

`A239331(A113650(n+2)+2)`
-/

namespace A050830.P13274372958548725680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239331 (A113650 (n + 2) + 2).toNat

end

end A050830.P13274372958548725680

/-!
# A050836: Numbers n such that 169*2^n-1 is prime.

The programs for A050836, there is no canonical definition to state claims against.
-/

/-! ## A050836.P4361682927965010446

`A122089(A361662(n+1))`
-/

namespace A050836.P4361682927965010446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122089 (A361662 (n + 1)).toNat

end

end A050836.P4361682927965010446

/-! ## A050836.P15311494703111249424

`A175249(A059810(n+2))`
-/

namespace A050836.P15311494703111249424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175249 (A059810 (n + 2)).toNat

end

end A050836.P15311494703111249424

/-!
# A050842: Numbers k such that 181*2^k-1 is prime.

The programs for A050842, there is no canonical definition to state claims against.
-/

/-! ## A050842.P3178894008722715887

`∑[A000005(A215680(n)+2)+1]-n`
-/

namespace A050842.P3178894008722715887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A215680 n + 2).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A050842.P3178894008722715887

/-! ## A050842.P4116014286595165693

`∑[A001227(A005425(n)+5)]+1`
-/

namespace A050842.P4116014286595165693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (A005425 n + 5).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A050842.P4116014286595165693

/-! ## A050842.P8167561296350242229

`record[A032741(2*A112529(n+1))]`
-/

namespace A050842.P8167561296350242229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (2 * A112529 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A050842.P8167561296350242229

/-! ## A050842.P12823494128324125205

`record[A032741(A020603(2*n+3)+1)]`
-/

namespace A050842.P12823494128324125205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A020603 (2 * n + 3) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A050842.P12823494128324125205

/-! ## A050842.P9287187045874353634

`lt[A052273(2*(n+1)), dr(A276477(n))]`
-/

namespace A050842.P9287187045874353634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052273 (2 * (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A276477 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A050842.P9287187045874353634

/-!
# A050845: Numbers k such that 187*2^k-1 is prime.

The programs for A050845, there is no canonical definition to state claims against.
-/

/-! ## A050845.P9095985892549189655

`A047431(or(A022091(n), A113848(n+1)))`
-/

namespace A050845.P9095985892549189655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047431 (Int.lor (A022091 n) (A113848 (n + 1))).toNat

end

end A050845.P9095985892549189655

/-!
# A050846: Numbers k such that 189*2^k-1 is prime.

The programs for A050846, there is no canonical definition to state claims against.
-/

/-! ## A050846.P13243604614302499536

`A118925(A118933(n))+A058958(n+2)`
-/

namespace A050846.P13243604614302499536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118925 (A118933 n).toNat + A058958 (n + 2)

end

end A050846.P13243604614302499536

/-!
# A050848: Numbers k such that 193*2^k-1 is prime.

The programs for A050848, there is no canonical definition to state claims against.
-/

/-! ## A050848.P411775569656095816

`A112062(A269523(n))`
-/

namespace A050848.P411775569656095816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112062 (A269523 n).toNat

end

end A050848.P411775569656095816

/-! ## A050848.P6990802662891647602

`A372432(A319384(n))`
-/

namespace A050848.P6990802662891647602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372432 (A319384 n).toNat

end

end A050848.P6990802662891647602

/-!
# A050849: Numbers k such that 195*2^k-1 is prime.

The programs for A050849, there is no canonical definition to state claims against.
-/

/-! ## A050849.P6419188051419193393

`eq[A114733(A200082(n+1)), A165112(n)]`
-/

namespace A050849.P6419188051419193393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114733 (A200082 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165112 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A050849.P6419188051419193393

/-!
# A050851: Numbers k such that 199*2^k-1 is prime.

The programs for A050851, there is no canonical definition to state claims against.
-/

/-! ## A050851.P1404342323882049493

`∑[A100762(∑[A292064(n+1)])]`
-/

namespace A050851.P1404342323882049493
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292064 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100762 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A050851.P1404342323882049493

/-!
# A050852: Numbers k such that 201*2^k-1 is prime.

The programs for A050852, there is no canonical definition to state claims against.
-/

/-! ## A050852.P1667341341146735528

`A002024(A192922(n+1)+A061416(n+1)²)`
-/

namespace A050852.P1667341341146735528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A192922 (n + 1) + A061416 (n + 1) ^ 2).toNat

end

end A050852.P1667341341146735528

/-!
# A050853: Numbers n such that 203*2^n-1 is prime.

The programs for A050853, there is no canonical definition to state claims against.
-/

/-! ## A050853.P5118874961224494044

`A358946(A319449(n+1))+1`
-/

namespace A050853.P5118874961224494044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358946 (A319449 (n + 1)).toNat + 1

end

end A050853.P5118874961224494044

/-!
# A050860: Numbers n such that 217*2^n-1 is prime.

The programs for A050860, there is no canonical definition to state claims against.
-/

/-! ## A050860.P9440274472709864048

`lcm(A348614(A137537(n)+1), n)-(n-1)`
-/

namespace A050860.P9440274472709864048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A348614 (A137537 n + 1).toNat) (n : ℤ) : ℤ) - ((n : ℤ) - 1)

end

end A050860.P9440274472709864048

/-!
# A050862: Numbers n such that 221*2^n-1 is prime.

The programs for A050862, there is no canonical definition to state claims against.
-/

/-! ## A050862.P7000481352023703713

`∏{p}[A390913(A390889(n)), #]`
-/

namespace A050862.P7000481352023703713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390913 (A390889 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A050862.P7000481352023703713

/-!
# A050869: Numbers n such that 235*2^n-1 is prime.

The programs for A050869, there is no canonical definition to state claims against.
-/

/-! ## A050869.P15949067748965999957

`A264798(A098515(n+1))`
-/

namespace A050869.P15949067748965999957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264798 (A098515 (n + 1)).toNat

end

end A050869.P15949067748965999957

/-!
# A050870: T(h,k) = binomial(h,k) - A050186(h,k).

The programs for A050870, there is no canonical definition to state claims against.
-/

/-! ## A050870.P3120232725370825187

`C(row(n), col(n))-A050186(C(row(n)+1, 2)+col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A050870.P3120232725370825187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) - A050186 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n)

end

end A050870.P3120232725370825187

/-! ## A050870.P3678066666897429047

`A007318(n)-A050186(n)`
-/

namespace A050870.P3678066666897429047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A050186 n

end

end A050870.P3678066666897429047

/-! ## A050870.P5432744866057131764

`abs(A108086(n))-A050186(n)`
-/

namespace A050870.P5432744866057131764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108086 n| - A050186 n

end

end A050870.P5432744866057131764

/-! ## A050870.P14909054476591783729

`abs(A117440(n))-A050186(n)`
-/

namespace A050870.P14909054476591783729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A117440 n| - A050186 n

end

end A050870.P14909054476591783729

/-! ## A050870.P3935317925592549577

`abs(A130595(n))-A050186(n)`
-/

namespace A050870.P3935317925592549577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130595 n| - A050186 n

end

end A050870.P3935317925592549577

/-! ## A050870.P12469245500702712292

`sqrt(A008459(n))-A050186(n)`
-/

namespace A050870.P12469245500702712292
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) - (A050186 n : ℝ)

end

end A050870.P12469245500702712292

/-! ## A050870.P16447091785502921690

`Δ[A102363(n)]-A050186(n)`
-/

namespace A050870.P16447091785502921690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A050186 n

end

end A050870.P16447091785502921690

/-! ## A050870.P6852845612520839235

`A014473(n)+1-A050186(n)`
-/

namespace A050870.P6852845612520839235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n + (1 - A050186 n)

end

end A050870.P6852845612520839235

/-! ## A050870.P10438068590809560679

`A028326(n)/2-A050186(n)`
-/

namespace A050870.P10438068590809560679
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028326 n : ℚ) / 2 - (A050186 n : ℚ)

end

end A050870.P10438068590809560679

/-! ## A050870.P16174106940311291645

`A074909(A271439(n))-A050186(n)`
-/

namespace A050870.P16174106940311291645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 (A271439 n).toNat - A050186 n

end

end A050870.P16174106940311291645

/-! ## A050870.P5866232841192200739

`A023443(2-(A050186(n)-A014473(n)))`
-/

namespace A050870.P5866232841192200739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (2 - (A050186 n - A014473 n)).toNat

end

end A050870.P5866232841192200739

/-! ## A050870.P5147594010308158357

`A004526(A028326(n)-2*A050186(n))`
-/

namespace A050870.P5147594010308158357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A028326 n - 2 * A050186 n).toNat

end

end A050870.P5147594010308158357

/-! ## A050870.P16925890671401758955

`A014473(n)-A023443(A050186(n))`
-/

namespace A050870.P16925890671401758955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n - A023443 (A050186 n).toNat

end

end A050870.P16925890671401758955

/-! ## A050870.P5485391556612040892

`A004526(A028326(n))-A050186(n)`
-/

namespace A050870.P5485391556612040892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A028326 n).toNat - A050186 n

end

end A050870.P5485391556612040892

/-!
# A050871: Row sums of even numbered rows of array T in A050870 (periodic binary words).

The programs for A050871, the canonical program `A050871.P14178361783424697463` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050871 has offset 0).

The definition of A050871 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A050871.P6709547214979764154

`record[A152061(n)]`
-/

namespace A050871.P6709547214979764154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152061 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A050871.P6709547214979764154

namespace A050871

/-- `record[A152061(n)]` -/
def P6709547214979764154.Spec : Prop :=
  ∀ n, P6709547214979764154.a n = A050871 n

end A050871

/-! ## A050871.P14178361783424697463

`2*A050872(n)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A050871

/-- `2*A050872(n)` -/
def P14178361783424697463.Spec : Prop :=
  ∀ n, P14178361783424697463.a n = A050871 n

theorem P14178361783424697463.correct : P14178361783424697463.Spec := by
  intro n
  simp only [A050871]

end A050871

/-! ## A050871.P11819613276761446145

`A152061(2*n)`
-/

namespace A050871.P11819613276761446145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152061 (2 * n)

end

end A050871.P11819613276761446145

namespace A050871

/-- `A152061(2*n)` -/
def P11819613276761446145.Spec : Prop :=
  ∀ n, P11819613276761446145.a n = A050871 n

end A050871

/-! ## A050871.P9221792112458992150

`2*record[A178472(1+n)]`
-/

namespace A050871.P9221792112458992150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178472 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A050871.P9221792112458992150

namespace A050871

/-- `2*record[A178472(1+n)]` -/
def P9221792112458992150.Spec : Prop :=
  ∀ n, P9221792112458992150.a n = A050871 n

end A050871

/-! ## A050871.P9274193863562479497

`2*A178472(A004277(n))`
-/

namespace A050871.P9274193863562479497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A178472 (A004277 n).toNat

end

end A050871.P9274193863562479497

namespace A050871

/-- `2*A178472(A004277(n))` -/
def P9274193863562479497.Spec : Prop :=
  ∀ n, P9274193863562479497.a n = A050871 n

end A050871

/-! ## A050871.P14673450154383558570

`2*A178472(A004275(n+1))`
-/

namespace A050871.P14673450154383558570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A178472 (A004275 (n + 1)).toNat

end

end A050871.P14673450154383558570

namespace A050871

/-- `2*A178472(A004275(n+1))` -/
def P14673450154383558570.Spec : Prop :=
  ∀ n, P14673450154383558570.a n = A050871 n

end A050871

/-! ## A050871.P2277331731586125469

`2*A178472(A092535(n+1))`
-/

namespace A050871.P2277331731586125469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A178472 (A092535 (n + 1)).toNat

end

end A050871.P2277331731586125469

namespace A050871

/-- `2*A178472(A092535(n+1))` -/
def P2277331731586125469.Spec : Prop :=
  ∀ n, P2277331731586125469.a n = A050871 n

end A050871

/-! ## A050871.P12915809978881394887

`2*A178472(A058992(n+2))`
-/

namespace A050871.P12915809978881394887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A178472 (A058992 (n + 2)).toNat

end

end A050871.P12915809978881394887

namespace A050871

/-- `2*A178472(A058992(n+2))` -/
def P12915809978881394887.Spec : Prop :=
  ∀ n, P12915809978881394887.a n = A050871 n

end A050871

/-! ## A050871.P7880982380097341633

`2*A178472(A028310(2*n))`
-/

namespace A050871.P7880982380097341633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A178472 (A028310 (2 * n)).toNat

end

end A050871.P7880982380097341633

namespace A050871

/-- `2*A178472(A028310(2*n))` -/
def P7880982380097341633.Spec : Prop :=
  ∀ n, P7880982380097341633.a n = A050871 n

end A050871

/-! ## A050871.P3596939803240919978

`A050872(A005843(n)/2)+A050872(n)`
-/

namespace A050871.P3596939803240919978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050872 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A050872 n

end

end A050871.P3596939803240919978

namespace A050871

/-- `A050872(A005843(n)/2)+A050872(n)` -/
def P3596939803240919978.Spec : Prop :=
  ∀ n, P3596939803240919978.a n = A050871 n

end A050871

/-! ## A050871.P6580421790616023024

`A050872(A005843(n)-n)+A050872(n)`
-/

namespace A050871.P6580421790616023024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050872 (A005843 n - (n : ℤ)).toNat + A050872 n

end

end A050871.P6580421790616023024

namespace A050871

/-- `A050872(A005843(n)-n)+A050872(n)` -/
def P6580421790616023024.Spec : Prop :=
  ∀ n, P6580421790616023024.a n = A050871 n

end A050871

/-! ## A050871.P2358659407547084998

`record[2^(n+1)-A027375(n+1)]`
-/

namespace A050871.P2358659407547084998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A027375 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A050871.P2358659407547084998

namespace A050871

/-- `record[2^(n+1)-A027375(n+1)]` -/
def P2358659407547084998.Spec : Prop :=
  ∀ n, P2358659407547084998.a n = A050871 n

end A050871

/-! ## A050871.P13850970386047707739

`A155559(n)²-A027375(2*n)`
-/

namespace A050871.P13850970386047707739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155559 n ^ 2 - A027375 (2 * n)

end

end A050871.P13850970386047707739

namespace A050871

/-- `A155559(n)²-A027375(2*n)` -/
def P13850970386047707739.Spec : Prop :=
  ∀ n, P13850970386047707739.a n = A050871 n

end A050871

/-! ## A050871.P12011891006308012543

`A155559(2*n)-A027375(2*n)`
-/

namespace A050871.P12011891006308012543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155559 (2 * n) - A027375 (2 * n)

end

end A050871.P12011891006308012543

namespace A050871

/-- `A155559(2*n)-A027375(2*n)` -/
def P12011891006308012543.Spec : Prop :=
  ∀ n, P12011891006308012543.a n = A050871 n

end A050871

/-! ## A050871.P13337455087503606529

`(2*A131577(n))²-A027375(2*n)`
-/

namespace A050871.P13337455087503606529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A131577 n) ^ 2 - A027375 (2 * n)

end

end A050871.P13337455087503606529

namespace A050871

/-- `(2*A131577(n))²-A027375(2*n)` -/
def P13337455087503606529.Spec : Prop :=
  ∀ n, P13337455087503606529.a n = A050871 n

end A050871

/-! ## A050871.P377769887899636084

`2*A131577(2*n)-A027375(2*n)`
-/

namespace A050871.P377769887899636084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A131577 (2 * n) - A027375 (2 * n)

end

end A050871.P377769887899636084

namespace A050871

/-- `2*A131577(2*n)-A027375(2*n)` -/
def P377769887899636084.Spec : Prop :=
  ∀ n, P377769887899636084.a n = A050871 n

end A050871

/-! ## A050871.P3084013706631911467

`A000079(n)²-(A027375(2*n)+A000007(n))`
-/

namespace A050871.P3084013706631911467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n ^ 2 - (A027375 (2 * n) + A000007 n)

end

end A050871.P3084013706631911467

namespace A050871

/-- `A000079(n)²-(A027375(2*n)+A000007(n))` -/
def P3084013706631911467.Spec : Prop :=
  ∀ n, P3084013706631911467.a n = A050871 n

end A050871

/-! ## A050871.P8308663310294882921

`A000079(2*n)-(A027375(2*n)+A000007(n))`
-/

namespace A050871.P8308663310294882921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * n) - (A027375 (2 * n) + A000007 n)

end

end A050871.P8308663310294882921

namespace A050871

/-- `A000079(2*n)-(A027375(2*n)+A000007(n))` -/
def P8308663310294882921.Spec : Prop :=
  ∀ n, P8308663310294882921.a n = A050871 n

end A050871

/-! ## A050871.P487553514550034599

`A255047(2*n+1)-(A255047(2*n)+A027375(2*n))`
-/

namespace A050871.P487553514550034599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 (2 * n + 1) - (A255047 (2 * n) + A027375 (2 * n))

end

end A050871.P487553514550034599

namespace A050871

/-- `A255047(2*n+1)-(A255047(2*n)+A027375(2*n))` -/
def P487553514550034599.Spec : Prop :=
  ∀ n, P487553514550034599.a n = A050871 n

end A050871

/-!
# A050872: a(n) = (1/2)*A050871 (row sums of array T in A050870, periodic binary words).

The programs for A050872, the canonical program `A050872.P5272709891617421659` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050872 has offset 0).

The definition of A050872 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A050872.P1972478909385702649

`record[A178472(1+n)]`
-/

namespace A050872.P1972478909385702649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178472 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A050872.P1972478909385702649

namespace A050872

/-- `record[A178472(1+n)]` -/
def P1972478909385702649.Spec : Prop :=
  ∀ n, P1972478909385702649.a n = A050872 n

end A050872

/-! ## A050872.P11489033479105148024

`A178472(1+comp[2*(n+1)])`
-/

namespace A050872.P11489033479105148024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178472 (1 + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A050872.P11489033479105148024

namespace A050872

/-- `A178472(1+comp[2*(n+1)])` -/
def P11489033479105148024.Spec : Prop :=
  ∀ n, P11489033479105148024.a n = A050872 n

end A050872

/-! ## A050872.P12287318608727336308

`A050871(n)/2`
-/

namespace A050872.P12287318608727336308
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A050871 n : ℚ) / 2

end

end A050872.P12287318608727336308

namespace A050872

/-- `A050871(n)/2` -/
def P12287318608727336308.Spec : Prop :=
  ∀ n, P12287318608727336308.a n = (A050872 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12287318608727336308.correct : P12287318608727336308.Spec := by
  sequence_tactic Tactics.unfold_references [A050872] [A050872.P12287318608727336308.a, A050872.P5272709891617421659.f1, A050872.P5272709891617421659.a] [A000740, A000740.P14835443835842648949.a, A050871, A050871.P14178361783424697463.a, A027375, A027375.P9636017658255068744.f1, A027375.P9636017658255068744.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a] {features := []}

end A050872

/-! ## A050872.P14335346012957050027

`record[A152061(n)/2]`
-/

namespace A050872.P14335346012957050027
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152061 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A050872.P14335346012957050027

namespace A050872

/-- `record[A152061(n)/2]` -/
def P14335346012957050027.Spec : Prop :=
  ∀ n, P14335346012957050027.a n = (A050872 n : ℚ)

end A050872

/-! ## A050872.P13683106396765830770

`A152061(2*n)/2`
-/

namespace A050872.P13683106396765830770
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152061 (2 * n) : ℚ) / 2

end

end A050872.P13683106396765830770

namespace A050872

/-- `A152061(2*n)/2` -/
def P13683106396765830770.Spec : Prop :=
  ∀ n, P13683106396765830770.a n = (A050872 n : ℚ)

end A050872

/-! ## A050872.P5272709891617421659

`record[2^n-A000740(n+1)]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A050872

/-- `record[2^n-A000740(n+1)]` -/
def P5272709891617421659.Spec : Prop :=
  ∀ n, P5272709891617421659.a n = A050872 n

theorem P5272709891617421659.correct : P5272709891617421659.Spec := by
  intro n
  simp only [A050872]

end A050872

/-! ## A050872.P3550931835569014956

`(A155559(n)²-A027375(2*n))/2`
-/

namespace A050872.P3550931835569014956
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155559 n ^ 2 - A027375 (2 * n) : ℚ) / 2

end

end A050872.P3550931835569014956

namespace A050872

/-- `(A155559(n)²-A027375(2*n))/2` -/
def P3550931835569014956.Spec : Prop :=
  ∀ n, P3550931835569014956.a n = (A050872 n : ℚ)

end A050872

/-! ## A050872.P629039294721238533

`A131577(2*n)-A027375(2*n)/2`
-/

namespace A050872.P629039294721238533
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131577 (2 * n) : ℚ) - (A027375 (2 * n) : ℚ) / 2

end

end A050872.P629039294721238533

namespace A050872

/-- `A131577(2*n)-A027375(2*n)/2` -/
def P629039294721238533.Spec : Prop :=
  ∀ n, P629039294721238533.a n = (A050872 n : ℚ)

end A050872

/-! ## A050872.P7669388953773695392

`(A155559(2*n)-A027375(2*n))/2`
-/

namespace A050872.P7669388953773695392
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155559 (2 * n) - A027375 (2 * n) : ℚ) / 2

end

end A050872.P7669388953773695392

namespace A050872

/-- `(A155559(2*n)-A027375(2*n))/2` -/
def P7669388953773695392.Spec : Prop :=
  ∀ n, P7669388953773695392.a n = (A050872 n : ℚ)

end A050872

/-!
# A050873: Triangular array T read by rows: T(n,k) = gcd(n,k).

The programs for A050873, the canonical program `A050873.P9265691843747829377` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050873 has offset 1).

The definition of A050873 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(row(n)+1, col(n)+1)` (program `A050873.P9265691843747829377`, by `A050873.P9265691843747829377.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A050873.P9265691843747829377

`gcd(row(n)+1, col(n)+1)`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A050873

/-- `gcd(row(n)+1, col(n)+1)` -/
def P9265691843747829377.Spec : Prop :=
  ∀ n, (P9265691843747829377.a n : ℤ) = A050873 (n + 1)

theorem P9265691843747829377.correct : P9265691843747829377.Spec := by
  intro n
  simp only [A050873, Nat.add_sub_cancel]

end A050873

/-! ## A050873.P7102193883181645413

`gcd(col(n)+1, row(n)-col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A050873.P7102193883181645413
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.triCol n + 1 : ℤ) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A050873.P7102193883181645413

namespace A050873

/-- `gcd(col(n)+1, row(n)-col(n))` -/
def P7102193883181645413.Spec : Prop :=
  ∀ n, (P7102193883181645413.a n : ℤ) = A050873 (n + 1)

end A050873

/-! ## A050873.P7116636303591424330

`gcd(row(n)-col(n), col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A050873.P7116636303591424330
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) (SequenceMachineLib.triCol n + 1 : ℤ)

end

end A050873.P7116636303591424330

namespace A050873

/-- `gcd(row(n)-col(n), col(n)+1)` -/
def P7116636303591424330.Spec : Prop :=
  ∀ n, (P7116636303591424330.a n : ℤ) = A050873 (n + 1)

end A050873

/-! ## A050873.P9978690137907043901

`gcd(A002260(n+1), A002024(n+1))`
-/

namespace A050873.P9978690137907043901
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002260 (n + 1)) (A002024 (n + 1))

end

end A050873.P9978690137907043901

namespace A050873

/-- `gcd(A002260(n+1), A002024(n+1))` -/
def P9978690137907043901.Spec : Prop :=
  ∀ n, (P9978690137907043901.a n : ℤ) = A050873 (n + 1)

end A050873

/-! ## A050873.P15742473000750246265

`A051173(C(row(n)+1, 2)+col(n)+1)/A051537(C(row(n)+1, 2)+col(n)+1)`
-/

namespace A050873.P15742473000750246265
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051173 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) : ℚ) / (A051537 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) : ℚ)

end

end A050873.P15742473000750246265

namespace A050873

/-- `A051173(C(row(n)+1, 2)+col(n)+1)/A051537(C(row(n)+1, 2)+col(n)+1)` -/
def P15742473000750246265.Spec : Prop :=
  ∀ n, P15742473000750246265.a n = (A050873 (n + 1) : ℚ)

end A050873

/-! ## A050873.P5141016497744325818

`A075362(C(row(n)+1, 2)+col(n)+1)/A051173(C(row(n)+1, 2)+col(n)+1)`
-/

namespace A050873.P5141016497744325818
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A075362 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) : ℚ) / (A051173 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1) : ℚ)

end

end A050873.P5141016497744325818

namespace A050873

/-- `A075362(C(row(n)+1, 2)+col(n)+1)/A051173(C(row(n)+1, 2)+col(n)+1)` -/
def P5141016497744325818.Spec : Prop :=
  ∀ n, P5141016497744325818.a n = (A050873 (n + 1) : ℚ)

end A050873

/-! ## A050873.P18071611403670836386

`gcd(n+1-C(floor(1/2+sqrt(2*(n+1))), 2), C(floor(3/2+sqrt(2*(n+1))), 2)-(n+1))`
-/

namespace A050873.P18071611403670836386
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n + 1 : ℤ) - (Nat.choose ⌊((1 : ℚ) / 2 : ℝ) + Real.sqrt (2 * (n + 1) : ℝ)⌋.toNat 2 : ℤ)) ((Nat.choose ⌊((3 : ℚ) / 2 : ℝ) + Real.sqrt (2 * (n + 1) : ℝ)⌋.toNat 2 : ℤ) - (n + 1 : ℤ))

end

end A050873.P18071611403670836386

namespace A050873

/-- `gcd(n+1-C(floor(1/2+sqrt(2*(n+1))), 2), C(floor(3/2+sqrt(2*(n+1))), 2)-(n+1))` -/
def P18071611403670836386.Spec : Prop :=
  ∀ n, (P18071611403670836386.a n : ℤ) = A050873 (n + 1)

end A050873

/-! ## A050873.P8944418766760948055

`log2(A046143(n+1)+1)`
-/

namespace A050873.P8944418766760948055
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A046143 (n + 1) + 1 : ℝ)

end

end A050873.P8944418766760948055

namespace A050873

/-- `log2(A046143(n+1)+1)` -/
def P8944418766760948055.Spec : Prop :=
  ∀ n, P8944418766760948055.a n = (A050873 (n + 1) : ℝ)

end A050873

/-! ## A050873.P17334717889106737067

`∑[char[∑[n]]]/A054531(n+1)`
-/

namespace A050873.P17334717889106737067
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (A054531 (n + 1) : ℚ)

end

end A050873.P17334717889106737067

namespace A050873

/-- `∑[char[∑[n]]]/A054531(n+1)` -/
def P17334717889106737067.Spec : Prop :=
  ∀ n, P17334717889106737067.a n = (A050873 (n + 1) : ℚ)

end A050873

/-! ## A050873.P7264268653854988149

`gcd(A004247(n), A128139(n))`
-/

namespace A050873.P7264268653854988149
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004247 n) (A128139 n)

end

end A050873.P7264268653854988149

namespace A050873

/-- `gcd(A004247(n), A128139(n))` -/
def P7264268653854988149.Spec : Prop :=
  ∀ n, (P7264268653854988149.a n : ℤ) = A050873 (n + 1)

end A050873

/-! ## A050873.P3086812399320089496

`gcd(A002024(n+1), A063656(n))`
-/

namespace A050873.P3086812399320089496
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002024 (n + 1)) (A063656 n)

end

end A050873.P3086812399320089496

namespace A050873

/-- `gcd(A002024(n+1), A063656(n))` -/
def P3086812399320089496.Spec : Prop :=
  ∀ n, (P3086812399320089496.a n : ℤ) = A050873 (n + 1)

end A050873

/-! ## A050873.P2301252193902888209

`gcd(A004201(n+1), A123578(n))`
-/

namespace A050873.P2301252193902888209
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004201 (n + 1)) (A123578 n)

end

end A050873.P2301252193902888209

namespace A050873

/-- `gcd(A004201(n+1), A123578(n))` -/
def P2301252193902888209.Spec : Prop :=
  ∀ n, (P2301252193902888209.a n : ℤ) = A050873 (n + 1)

end A050873

/-! ## A050873.P9789254441775208551

`gcd(A048151(n+1), A127948(n))`
-/

namespace A050873.P9789254441775208551
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A048151 (n + 1)) (A127948 n)

end

end A050873.P9789254441775208551

namespace A050873

/-- `gcd(A048151(n+1), A127948(n))` -/
def P9789254441775208551.Spec : Prop :=
  ∀ n, (P9789254441775208551.a n : ℤ) = A050873 (n + 1)

end A050873

/-! ## A050873.P9935176736802210976

`gcd(A056942(n), A128140(n+1))`
-/

namespace A050873.P9935176736802210976
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A056942 n) (A128140 (n + 1))

end

end A050873.P9935176736802210976

namespace A050873

/-- `gcd(A056942(n), A128140(n+1))` -/
def P9935176736802210976.Spec : Prop :=
  ∀ n, (P9935176736802210976.a n : ℤ) = A050873 (n + 1)

end A050873

/-! ## A050873.P9393415578745896092

`gcd(A051173(n+1), A151890(n))`
-/

namespace A050873.P9393415578745896092
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A051173 (n + 1)) (A151890 n)

end

end A050873.P9393415578745896092

namespace A050873

/-- `gcd(A051173(n+1), A151890(n))` -/
def P9393415578745896092.Spec : Prop :=
  ∀ n, (P9393415578745896092.a n : ℤ) = A050873 (n + 1)

end A050873

/-! ## A050873.P6770070678607670004

`gcd(A109042(n), A123275(n+1))`
-/

namespace A050873.P6770070678607670004
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A109042 n) (A123275 (n + 1))

end

end A050873.P6770070678607670004

namespace A050873

/-- `gcd(A109042(n), A123275(n+1))` -/
def P6770070678607670004.Spec : Prop :=
  ∀ n, (P6770070678607670004.a n : ℤ) = A050873 (n + 1)

end A050873

/-! ## A050873.P15274973698894385826

`gcd(A127780(n+1), A130855(n))`
-/

namespace A050873.P15274973698894385826
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A127780 (n + 1)) (A130855 n)

end

end A050873.P15274973698894385826

namespace A050873

/-- `gcd(A127780(n+1), A130855(n))` -/
def P15274973698894385826.Spec : Prop :=
  ∀ n, (P15274973698894385826.a n : ℤ) = A050873 (n + 1)

end A050873

/-! ## A050873.P8169319881339742686

`gcd(A274094(n), A330613(n+1))`
-/

namespace A050873.P8169319881339742686
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A274094 n) (A330613 (n + 1))

end

end A050873.P8169319881339742686

namespace A050873

/-- `gcd(A274094(n), A330613(n+1))` -/
def P8169319881339742686.Spec : Prop :=
  ∀ n, (P8169319881339742686.a n : ℤ) = A050873 (n + 1)

end A050873

/-! ## A050873.P10203781190972867810

`A108872(n+1)-A199408(n+1)`
-/

namespace A050873.P10203781190972867810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108872 (n + 1) - A199408 (n + 1)

end

end A050873.P10203781190972867810

namespace A050873

/-- `A108872(n+1)-A199408(n+1)` -/
def P10203781190972867810.Spec : Prop :=
  ∀ n, P10203781190972867810.a n = A050873 (n + 1)

end A050873

/-! ## A050873.P18148662479196947425

`A051173(n+1)/A051537(n+1)`
-/

namespace A050873.P18148662479196947425
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051173 (n + 1) : ℚ) / (A051537 (n + 1) : ℚ)

end

end A050873.P18148662479196947425

namespace A050873

/-- `A051173(n+1)/A051537(n+1)` -/
def P18148662479196947425.Spec : Prop :=
  ∀ n, P18148662479196947425.a n = (A050873 (n + 1) : ℚ)

end A050873

/-!
# A050874: Binary numbers d(1)...d(j) such that d(i) = d(j+1-i) for all but 6 values of i.

The programs for A050874, the canonical program `A050874.P14166334163977989316` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050874 has offset 1).

The definition of A050874 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3003 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A050874.P14166334163977989316

`eq[3, A037888(n+1)]+1`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A050874

/-- `eq[3, A037888(n+1)]+1` -/
def P14166334163977989316.Spec : Prop :=
  ∀ n, (P14166334163977989316.a n : ℤ) = A050874 (n + 1)

theorem P14166334163977989316.correct : P14166334163977989316.Spec := by
  intro n
  simp only [A050874, Nat.add_sub_cancel]

end A050874

/-! ## A050874.P12192085497827352018

`A153152(eq[3, A037888(n+1)])`
-/

namespace A050874.P12192085497827352018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037888 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A050874.P12192085497827352018

namespace A050874

/-- `A153152(eq[3, A037888(n+1)])` -/
def P12192085497827352018.Spec : Prop :=
  ∀ n, P12192085497827352018.a n = A050874 (n + 1)

end A050874

/-! ## A050874.P8240786633048423348

`eq[A000120(n), A159780(n)+3]`
-/

namespace A050874.P8240786633048423348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159780 n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A050874.P8240786633048423348

namespace A050874

/-- `eq[A000120(n), A159780(n)+3]` -/
def P8240786633048423348.Spec : Prop :=
  ∀ n, (P8240786633048423348.a n : ℤ) = A050874 (n + 1)

end A050874

/-! ## A050874.P16824631346690753774

`eq[3, A037888(A000007(n)+n)]`
-/

namespace A050874.P16824631346690753774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037888 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A050874.P16824631346690753774

namespace A050874

/-- `eq[3, A037888(A000007(n)+n)]` -/
def P16824631346690753774.Spec : Prop :=
  ∀ n, (P16824631346690753774.a n : ℤ) = A050874 (n + 1)

end A050874

/-! ## A050874.P10094197960615849852

`eq[1, A000120(A344220(n))-2]`
-/

namespace A050874.P10094197960615849852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A344220 n).toNat - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A050874.P10094197960615849852

namespace A050874

/-- `eq[1, A000120(A344220(n))-2]` -/
def P10094197960615849852.Spec : Prop :=
  ∀ n, (P10094197960615849852.a n : ℤ) = A050874 (n + 1)

end A050874

/-! ## A050874.P6873372817023310212

`eq[6, A144078(n+1)]+1`
-/

namespace A050874.P6873372817023310212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144078 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A050874.P6873372817023310212

namespace A050874

/-- `eq[6, A144078(n+1)]+1` -/
def P6873372817023310212.Spec : Prop :=
  ∀ n, (P6873372817023310212.a n : ℤ) = A050874 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P6873372817023310212.correct : P6873372817023310212.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A050874] [A050874.P6873372817023310212.f1, A050874.P6873372817023310212.f2, A050874.P6873372817023310212.a, A050874.P14166334163977989316.f1, A050874.P14166334163977989316.f2, A050874.P14166334163977989316.a] [A037888, A037888.P3332479234474473082.a, A144078, A144078.P1958573956395147550.a, A000120, A000120.P2816527436160941581.a, A370427, A370427.P3544381458467413037.a, A005187, A005187.P3874015513960485494.a, A175298, A175298.P14996771315134995194.a, A055945, A055945.P5963763732554067333.a]

end A050874

/-!
# A050875: Binary numbers d(1)...d(j) such that d(i) != d(j+1-i) for all but 6 values of i.

The programs for A050875, the canonical program `A050875.P12568345992198848513` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A050875 has offset 1).

The definition of A050875 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3076 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A050875.P13585183959468011345

`eq[6, A274036(A175920(n))]`
-/

namespace A050875.P13585183959468011345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274036 (A175920 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A050875.P13585183959468011345

namespace A050875

/-- `eq[6, A274036(A175920(n))]` -/
def P13585183959468011345.Spec : Prop :=
  ∀ n, (P13585183959468011345.a n : ℤ) = A050875 (n + 1)

end A050875

/-! ## A050875.P12568345992198848513

`eq[1, A001316(A175920(n))/A040002(n)^3]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A050875

/-- `eq[1, A001316(A175920(n))/A040002(n)^3]` -/
def P12568345992198848513.Spec : Prop :=
  ∀ n, (P12568345992198848513.a n : ℤ) = A050875 (n + 1)

theorem P12568345992198848513.correct : P12568345992198848513.Spec := by
  intro n
  simp only [A050875, Nat.add_sub_cancel]

end A050875

/-! ## A050875.P14545644946449166247

`eq[A040002(n)+2, A000120(A175920(n))]`
-/

namespace A050875.P14545644946449166247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040002 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A175920 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A050875.P14545644946449166247

namespace A050875

/-- `eq[A040002(n)+2, A000120(A175920(n))]` -/
def P14545644946449166247.Spec : Prop :=
  ∀ n, (P14545644946449166247.a n : ℤ) = A050875 (n + 1)

end A050875

/-! ## A050875.P10196673050599063596

`eq[4, A000120(A175920(n))-A040000(n)]`
-/

namespace A050875.P10196673050599063596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A175920 n).toNat - A040000 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A050875.P10196673050599063596

namespace A050875

/-- `eq[4, A000120(A175920(n))-A040000(n)]` -/
def P10196673050599063596.Spec : Prop :=
  ∀ n, (P10196673050599063596.a n : ℤ) = A050875 (n + 1)

end A050875

/-! ## A050875.P15433074434141753691

`eq[n*A000120(A175920(n)), A008458(n)]`
-/

namespace A050875.P15433074434141753691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000120 (A175920 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A050875.P15433074434141753691

namespace A050875

/-- `eq[n*A000120(A175920(n)), A008458(n)]` -/
def P15433074434141753691.Spec : Prop :=
  ∀ n, (P15433074434141753691.a n : ℤ) = A050875 (n + 1)

end A050875

/-!
# A050876: Base 3 numbers d(1)...d(j) such that d(i) = d(j+1-i) for all but 2 values of i.

The programs for A050876, there is no canonical definition to state claims against.
-/

/-! ## A050876.P14126415504319451605

`lt[1, A234538(A338828(n))]`
-/

namespace A050876.P14126415504319451605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234538 (A338828 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A050876.P14126415504319451605

/-! ## A050876.P2455028816795542256

`eq[2, A234538(A338828(n+1))]+1`
-/

namespace A050876.P2455028816795542256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234538 (A338828 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A050876.P2455028816795542256

/-! ## A050876.P14279520064688995233

`eq[2, A234538(A338828(2*n-n))]`
-/

namespace A050876.P14279520064688995233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234538 (A338828 (2 * n - n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A050876.P14279520064688995233

/-! ## A050876.P11171397763336755185

`eq[Δ[A265560(n)], A185238(n)]`
-/

namespace A050876.P11171397763336755185
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265560 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185238 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f3 j) n

end

end A050876.P11171397763336755185

/-! ## A050876.P14289869707790842327

`eq[char[A265511(n)], A185238(n)]`
-/

namespace A050876.P14289869707790842327
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265511 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185238 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A050876.P14289869707790842327

/-!
# A050877: Numbers k such that 237*2^k-1 is prime.

The programs for A050877, there is no canonical definition to state claims against.
-/

/-! ## A050877.P14140273226384102650

`A311119(n)+A016332(A050874(n+1))`
-/

namespace A050877.P14140273226384102650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311119 n + A016332 (A050874 (n + 1)).toNat

end

end A050877.P14140273226384102650

/-! ## A050877.P16741230832793815054

`A000961(n+1)+A333262(A161943(n+3))+1`
-/

namespace A050877.P16741230832793815054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1) + (A333262 (A161943 (n + 3)).toNat + 1)

end

end A050877.P16741230832793815054

/-! ## A050877.P13606677547297414550

`A061071(A229325(n+1))+A016332(A050874(n+1))`
-/

namespace A050877.P13606677547297414550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061071 (A229325 (n + 1)).toNat + A016332 (A050874 (n + 1)).toNat

end

end A050877.P13606677547297414550

/-!
# A050880: Numbers n such that 243*2^n-1 is prime.

The programs for A050880, there is no canonical definition to state claims against.
-/

/-! ## A050880.P7220023134554323576

`eq[A092261(A331595(n+5)), A126168(n+1)]`
-/

namespace A050880.P7220023134554323576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092261 (A331595 (n + 5)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126168 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A050880.P7220023134554323576

/-!
# A050886: Numbers k such that 255*2^k-1 is prime.

The programs for A050886, there is no canonical definition to state claims against.
-/

/-! ## A050886.P251784006907017319

`eq[A231655(n), A353381(n+1)]`
-/

namespace A050886.P251784006907017319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231655 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353381 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A050886.P251784006907017319

/-! ## A050886.P943311878246211339

`eq[A125029(n+1), A377091(A231655(n))]`
-/

namespace A050886.P943311878246211339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125029 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377091 (A231655 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A050886.P943311878246211339

/-! ## A050886.P10761039699084042770

`∪[A214570(n+3), A356237(A048875(n))]`
-/

namespace A050886.P10761039699084042770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214570 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356237 (A048875 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A050886.P10761039699084042770

/-! ## A050886.P3399028155669959578

`∑[A391822(A391822(2*(n+2)))%A330236(2*(n+2))]`
-/

namespace A050886.P3399028155669959578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A391822 (A391822 (2 * (n + 2))).toNat) (A330236 (2 * (n + 2)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A050886.P3399028155669959578

/-! ## A050886.P16380734090743912300

`eq[A124768(n), A284414(n)]`
-/

namespace A050886.P16380734090743912300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124768 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284414 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A050886.P16380734090743912300

/-!
# A050890: Numbers k such that 263*2^k-1 is prime.

The programs for A050890, there is no canonical definition to state claims against.
-/

/-! ## A050890.P2438721034244484327

`2*A324288(A363137(n))`
-/

namespace A050890.P2438721034244484327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A324288 (A363137 n).toNat

end

end A050890.P2438721034244484327

/-!
# A050892: Numbers k such that 267*2^k-1 is prime.

The programs for A050892, there is no canonical definition to state claims against.
-/

/-! ## A050892.P10717406837595694265

`eq[A066339(n+1), A175062(n+1)]`
-/

namespace A050892.P10717406837595694265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066339 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175062 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A050892.P10717406837595694265

/-!
# A050894: Numbers k such that 271*2^k-1 is prime.

The programs for A050894, there is no canonical definition to state claims against.
-/

/-! ## A050894.P3327690593308468800

`A051162(C(22, n))`
-/

namespace A050894.P3327690593308468800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 (Nat.choose 22 n)

end

end A050894.P3327690593308468800

/-!
# A050895: Numbers k such that 273*2^k-1 is prime.

The programs for A050895, there is no canonical definition to state claims against.
-/

/-! ## A050895.P752395717320012118

`A133813(3*n+3)-A109009(A241574(n))`
-/

namespace A050895.P752395717320012118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133813 (3 * n + 3) - A109009 (A241574 n).toNat

end

end A050895.P752395717320012118

/-! ## A050895.P8455124954755248266

`A133813(3*n+3)-A342890(A277042(n))`
-/

namespace A050895.P8455124954755248266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133813 (3 * n + 3) - A342890 (A277042 n).toNat

end

end A050895.P8455124954755248266

/-! ## A050895.P7956211959202540518

`A133813(3*n+3)-A296772(A329430(n))`
-/

namespace A050895.P7956211959202540518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133813 (3 * n + 3) - A296772 (A329430 n).toNat

end

end A050895.P7956211959202540518

/-! ## A050895.P14751765677004819025

`A133813(3*n+3)+A118830(A022007(n+1))`
-/

namespace A050895.P14751765677004819025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133813 (3 * n + 3) + A118830 (A022007 (n + 1)).toNat

end

end A050895.P14751765677004819025

/-! ## A050895.P3612612149927129201

`A133813(3*n+3)-A001221(A037082(n+1))`
-/

namespace A050895.P3612612149927129201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133813 (3 * n + 3) - A001221 (A037082 (n + 1)).toNat

end

end A050895.P3612612149927129201

/-!
# A050897: Numbers k such that 277*2^k-1 is prime.

The programs for A050897, there is no canonical definition to state claims against.
-/

/-! ## A050897.P1530871511610618262

`A166090(A362614(3*(n+1))+A340880(2*(n+1)))`
-/

namespace A050897.P1530871511610618262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166090 (A362614 (3 * (n + 1)) + A340880 (2 * (n + 1))).toNat

end

end A050897.P1530871511610618262

