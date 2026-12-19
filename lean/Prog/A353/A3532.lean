import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C048
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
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
# A353200: Expansion of e.g.f. 1/(1 + log(1 - x)^5).

The programs for A353200, there is no canonical definition to state claims against.
-/

/-! ## A353200.P9341644586612446938

`A357881(A046691(n+4)-2)`
-/

namespace A353200.P9341644586612446938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357881 (A046691 (n + 4) - 2).toNat

end

end A353200.P9341644586612446938

/-! ## A353200.P3261728425739365396

`A052767(a(floor(n/2))+n)` with `a(0)=1`
-/

namespace A353200.P3261728425739365396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A052767 (a ⌊(n : ℚ) / 2⌋.toNat + (n : ℤ)).toNat

end

end A353200.P3261728425739365396

/-!
# A353202: Positive integers which can be expressed as the sum of three or fewer squares, no more than two of which are greater than 1.

The programs for A353202, the canonical program `A353202.P16479654457777802616` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353202 has offset 1).

The definition of A353202 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4828 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A353202.P16479654457777802616

`lt[A070176(n), 2]+1`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A353202

/-- `lt[A070176(n), 2]+1` -/
def P16479654457777802616.Spec : Prop :=
  ∀ n, (P16479654457777802616.a n : ℤ) = A353202 (n + 1)

theorem P16479654457777802616.correct : P16479654457777802616.Spec := by
  intro n
  simp only [A353202, Nat.add_sub_cancel]

end A353202

/-! ## A353202.P5246527667622194593

`∑[runs[A104794(n)]]`
-/

namespace A353202.P5246527667622194593
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104794 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P5246527667622194593

namespace A353202

/-- `∑[runs[A104794(n)]]` -/
def P5246527667622194593.Spec : Prop :=
  ∀ n, (P5246527667622194593.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P16205430649617156950

`∑[runs[A256282(n)]]`
-/

namespace A353202.P16205430649617156950
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256282 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P16205430649617156950

namespace A353202

/-- `∑[runs[A256282(n)]]` -/
def P16205430649617156950.Spec : Prop :=
  ∀ n, (P16205430649617156950.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P17711441170760209618

`∑[runs[A302771(n)]]`
-/

namespace A353202.P17711441170760209618
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302771 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P17711441170760209618

namespace A353202

/-- `∑[runs[A302771(n)]]` -/
def P17711441170760209618.Spec : Prop :=
  ∀ n, (P17711441170760209618.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P3383133491906219003

`∑[runs[n*A000161(n)]]`
-/

namespace A353202.P3383133491906219003
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000161 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P3383133491906219003

namespace A353202

/-- `∑[runs[n*A000161(n)]]` -/
def P3383133491906219003.Spec : Prop :=
  ∀ n, (P3383133491906219003.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P9958573433550770633

`∑[runs[n*A004018(n)]]`
-/

namespace A353202.P9958573433550770633
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A004018 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P9958573433550770633

namespace A353202

/-- `∑[runs[n*A004018(n)]]` -/
def P9958573433550770633.Spec : Prop :=
  ∀ n, (P9958573433550770633.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P12919968220426274546

`∑[runs[n*A143574(n)]]`
-/

namespace A353202.P12919968220426274546
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A143574 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P12919968220426274546

namespace A353202

/-- `∑[runs[n*A143574(n)]]` -/
def P12919968220426274546.Spec : Prop :=
  ∀ n, (P12919968220426274546.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P7740647869918313353

`∑[runs[n*A258210(n)]]`
-/

namespace A353202.P7740647869918313353
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A258210 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P7740647869918313353

namespace A353202

/-- `∑[runs[n*A258210(n)]]` -/
def P7740647869918313353.Spec : Prop :=
  ∀ n, (P7740647869918313353.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P8846617014579948209

`∑[runs[n*A133573(n)]]`
-/

namespace A353202.P8846617014579948209
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A133573 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P8846617014579948209

namespace A353202

/-- `∑[runs[n*A133573(n)]]` -/
def P8846617014579948209.Spec : Prop :=
  ∀ n, (P8846617014579948209.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P14201473510128942165

`∑[runs[n*A256014(n)]]`
-/

namespace A353202.P14201473510128942165
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A256014 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P14201473510128942165

namespace A353202

/-- `∑[runs[n*A256014(n)]]` -/
def P14201473510128942165.Spec : Prop :=
  ∀ n, (P14201473510128942165.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P2801964491118991798

`∑[runs[n*A256280(n)]]`
-/

namespace A353202.P2801964491118991798
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A256280 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P2801964491118991798

namespace A353202

/-- `∑[runs[n*A256280(n)]]` -/
def P2801964491118991798.Spec : Prop :=
  ∀ n, (P2801964491118991798.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P3990728540017601914

`∑[runs[n*A258228(n)]]`
-/

namespace A353202.P3990728540017601914
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A258228 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P3990728540017601914

namespace A353202

/-- `∑[runs[n*A258228(n)]]` -/
def P3990728540017601914.Spec : Prop :=
  ∀ n, (P3990728540017601914.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P1257801849375741246

`∑[runs[A143574(2*n)]]`
-/

namespace A353202.P1257801849375741246
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143574 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P1257801849375741246

namespace A353202

/-- `∑[runs[A143574(2*n)]]` -/
def P1257801849375741246.Spec : Prop :=
  ∀ n, (P1257801849375741246.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P2929598795951005599

`∑[runs[A133573(5*n)]]`
-/

namespace A353202.P2929598795951005599
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133573 (5 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P2929598795951005599

namespace A353202

/-- `∑[runs[A133573(5*n)]]` -/
def P2929598795951005599.Spec : Prop :=
  ∀ n, (P2929598795951005599.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P1440321817540458483

`∑[runs[A203850(n)]]`
-/

namespace A353202.P1440321817540458483
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203850 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P1440321817540458483

namespace A353202

/-- `∑[runs[A203850(n)]]` -/
def P1440321817540458483.Spec : Prop :=
  ∀ n, (P1440321817540458483.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P14701290063168788664

`∑[runs[n*A205507(n)]]`
-/

namespace A353202.P14701290063168788664
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A205507 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P14701290063168788664

namespace A353202

/-- `∑[runs[n*A205507(n)]]` -/
def P14701290063168788664.Spec : Prop :=
  ∀ n, (P14701290063168788664.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P2950410455422332105

`∑[runs[A205508(n)]]`
-/

namespace A353202.P2950410455422332105
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205508 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P2950410455422332105

namespace A353202

/-- `∑[runs[A205508(n)]]` -/
def P2950410455422332105.Spec : Prop :=
  ∀ n, (P2950410455422332105.a n : ℤ) = A353202 (n + 1)

end A353202

/-! ## A353202.P1332403067832810711

`∑[runs[A205507(2*n)]]`
-/

namespace A353202.P1332403067832810711
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205507 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353202.P1332403067832810711

namespace A353202

/-- `∑[runs[A205507(2*n)]]` -/
def P1332403067832810711.Spec : Prop :=
  ∀ n, (P1332403067832810711.a n : ℤ) = A353202 (n + 1)

end A353202

/-!
# A353206: Number of graph minors in the cycle graph C_n.

The programs for A353206, there is no canonical definition to state claims against.
-/

/-! ## A353206.P9668784397209967663

`A026905(n+3)+n+3-2`
-/

namespace A353206.P9668784397209967663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026905 (n + 3) + (n + 3 : ℤ) - 2

end

end A353206.P9668784397209967663

/-! ## A353206.P11958194105714175686

`A000070(3+n)+n`
-/

namespace A353206.P11958194105714175686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 (3 + n) + (n : ℤ)

end

end A353206.P11958194105714175686

/-! ## A353206.P7398771780744058696

`∑[A052810(3+n)]+3`
-/

namespace A353206.P7398771780744058696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052810 (3 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A353206.P7398771780744058696

/-! ## A353206.P11068082256196927652

`A026905(3+n)+n+1`
-/

namespace A353206.P11068082256196927652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026905 (3 + n) + (n + 1 : ℤ)

end

end A353206.P11068082256196927652

/-! ## A353206.P10262934817588268976

`A216053(n+4)-1+n`
-/

namespace A353206.P10262934817588268976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216053 (n + 4) - 1 + (n : ℤ)

end

end A353206.P10262934817588268976

/-! ## A353206.P12217680957974733252

`Δ[A014153(n+2)]+n`
-/

namespace A353206.P12217680957974733252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014153 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A353206.P12217680957974733252

/-!
# A353207: Number of edge cuts in the n-helm graph.

The programs for A353207, the canonical program `A353207.P16995486582246370338` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353207 has offset 0).

The definition of A353207 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A353207.P14083467181529374415

`ogf((1-7x+22x^2-2x^3)/(1-13x+46x^2-50x^3+16x^4))`
-/

namespace A353207.P14083467181529374415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7, 22, -2] [1, -13, 46, -50, 16] n

end

end A353207.P14083467181529374415

namespace A353207

/-- `ogf((1-7x+22x^2-2x^3)/(1-13x+46x^2-50x^3+16x^4))` -/
def P14083467181529374415.Spec : Prop :=
  ∀ n, P14083467181529374415.a n = A353207 n

end A353207

/-! ## A353207.P16995486582246370338

`2+8^n-(2-sqrt(2))^n-(2+sqrt(2))^n`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A353207

/-- `2+8^n-(2-sqrt(2))^n-(2+sqrt(2))^n` -/
def P16995486582246370338.Spec : Prop :=
  ∀ n, P16995486582246370338.a n = (A353207 n : ℝ)

end A353207

/-!
# A353209: Number of graph minors in the n-node wheel graph.

The programs for A353209, there is no canonical definition to state claims against.
-/

/-! ## A353209.P4882120141051059430

`A245473(A149667(n+1))`
-/

namespace A353209.P4882120141051059430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245473 (A149667 (n + 1)).toNat

end

end A353209.P4882120141051059430

/-! ## A353209.P12834684524451720779

`A001462(A193021(n+1)²)`
-/

namespace A353209.P12834684524451720779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A193021 (n + 1) ^ 2).toNat

end

end A353209.P12834684524451720779

/-! ## A353209.P15022626587774838141

`A095093(n+1)+row(A095093(3*(n+1)))+1`
-/

namespace A353209.P15022626587774838141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095093 (n + 1) + (SequenceMachineLib.triRow (A095093 (3 * (n + 1))).toNat + 1 : ℤ)

end

end A353209.P15022626587774838141

/-!
# A353210: Number of graph minors in the n-node path complement graph.

The programs for A353210, there is no canonical definition to state claims against.
-/

/-! ## A353210.P17393526740700771286

`A251556(∑[n])+a(n-1)` with `a(0)=1`
-/

namespace A353210.P17393526740700771286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A251556 (∑ j ∈ Finset.range (n + 1), f1 j) + a (n - 1)

end

end A353210.P17393526740700771286

/-! ## A353210.P2324473926052214243

`A094739(round((sqrt(3)+2)^(n/2)))`
-/

namespace A353210.P2324473926052214243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094739 (SequenceMachineLib.roundAway ((Real.sqrt (3 : ℝ) + 2) ^ ((n : ℚ) / 2 : ℝ))).toNat

end

end A353210.P2324473926052214243

/-!
# A353211: a(n) is the number of diagonalizable 2 X 2 matrices over GF(prime(n)).

The programs for A353211, the canonical program `A353211.P4742650383540092944` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353211 has offset 1).

The definition of A353211 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A353211.P4742650383540092944

`A101374(A000040(n+1))`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A353211

/-- `A101374(A000040(n+1))` -/
def P4742650383540092944.Spec : Prop :=
  ∀ n, P4742650383540092944.a n = A353211 (n + 1)

theorem P4742650383540092944.correct : P4742650383540092944.Spec := by
  intro n
  simp only [A353211, Nat.add_sub_cancel]

end A353211

/-! ## A353211.P1405182767350728187

`(A000040(n+1)^4-A000040(n+1)²+2*A000040(n+1))/2`
-/

namespace A353211.P1405182767350728187
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) ^ 4 - A000040 (n + 1) ^ 2 + 2 * A000040 (n + 1) : ℚ) / 2

end

end A353211.P1405182767350728187

namespace A353211

/-- `(A000040(n+1)^4-A000040(n+1)²+2*A000040(n+1))/2` -/
def P1405182767350728187.Spec : Prop :=
  ∀ n, P1405182767350728187.a n = (A353211 (n + 1) : ℚ)

end A353211

/-! ## A353211.P15151097876557438726

`A138418(n+1)+p?[ceil(2/acot(n))]`
-/

namespace A353211.P15151097876557438726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138418 (n + 1) + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A353211.P15151097876557438726

namespace A353211

/-- `A138418(n+1)+p?[ceil(2/acot(n))]` -/
def P15151097876557438726.Spec : Prop :=
  ∀ n, P15151097876557438726.a n = A353211 (n + 1)

end A353211

/-! ## A353211.P13932377483481749560

`A101374(Δ[A007504(n)])`
-/

namespace A353211.P13932377483481749560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101374 (f1 (n + 1) - f1 n).toNat

end

end A353211.P13932377483481749560

namespace A353211

/-- `A101374(Δ[A007504(n)])` -/
def P13932377483481749560.Spec : Prop :=
  ∀ n, P13932377483481749560.a n = A353211 (n + 1)

end A353211

/-! ## A353211.P6269455632406175775

`A138418(n+1)+A000040(n+1)`
-/

namespace A353211.P6269455632406175775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138418 (n + 1) + A000040 (n + 1)

end

end A353211.P6269455632406175775

namespace A353211

/-- `A138418(n+1)+A000040(n+1)` -/
def P6269455632406175775.Spec : Prop :=
  ∀ n, P6269455632406175775.a n = A353211 (n + 1)

end A353211

/-!
# A353212: Hadwiger number of the n-path complement graph.

The programs for A353212, the canonical program `A353212.P16312213387462993455` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353212 has offset 1).

The definition of A353212 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A353212.P16341762778628534341

`ogf((1+x^2+x^5+x^7-x^9)/(1-x-x^4+x^5))`
-/

namespace A353212.P16341762778628534341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1, 0, 0, 1, 0, 1, 0, -1] [1, -1, 0, 0, -1, 1] n

end

end A353212.P16341762778628534341

namespace A353212

/-- `ogf((1+x^2+x^5+x^7-x^9)/(1-x-x^4+x^5))` -/
def P16341762778628534341.Spec : Prop :=
  ∀ n, P16341762778628534341.a n = A353212 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16341762778628534341.correct : P16341762778628534341.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A353212, Nat.add_sub_cancel, A353212.P16341762778628534341.a, A353212.P16312213387462993455.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A353212

/-! ## A353212.P16312213387462993455

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2, a(4)=3, a(5)=4, a(6)=5, a(7)=6, a(8)=7, a(9)=7`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A353212

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P16312213387462993455.Spec : Prop :=
  ∀ n, P16312213387462993455.a n = A353212 (n + 1)

theorem P16312213387462993455.correct : P16312213387462993455.Spec := by
  intro n
  simp only [A353212, Nat.add_sub_cancel]

end A353212

/-! ## A353212.P12334923618689782301

`∑[char[4+a(n-3)]]` with `a(0)=5, a(1)=5, a(2)=7, a(3)=2, a(4)=0`
-/

namespace A353212.P12334923618689782301
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [5, 5, 7, 2, 0] fun n f2 =>
  4 + f2 (n - 3)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353212.P12334923618689782301

namespace A353212

/-- `∑[char[4+a(n-3)]]` -/
def P12334923618689782301.Spec : Prop :=
  ∀ n, (P12334923618689782301.a n : ℤ) = A353212 (n + 1)

end A353212

/-! ## A353212.P17373802346173912936

`floor(∑[1/(a(n-1)^n+1)])` with `a(0)=1`
-/

namespace A353212.P17373802346173912936
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  1 / (f1 (n - 1) ^ n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A353212.P17373802346173912936

namespace A353212

/-- `floor(∑[1/(a(n-1)^n+1)])` -/
def P17373802346173912936.Spec : Prop :=
  ∀ n, P17373802346173912936.a n = A353212 (n + 1)

end A353212

/-! ## A353212.P8935883931945862635

`round(comp[3+a(n-1)]/2)` with `a(0)=7, a(1)=-3, a(2)=-6, a(3)=0, a(4)=6`
-/

namespace A353212.P8935883931945862635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7, -3, -6, 0, 6] fun n f1 =>
  3 + f1 (n - 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℚ) / 2)

end

end A353212.P8935883931945862635

namespace A353212

/-- `round(comp[3+a(n-1)]/2)` -/
def P8935883931945862635.Spec : Prop :=
  ∀ n, P8935883931945862635.a n = A353212 (n + 1)

end A353212

/-! ## A353212.P5832338413232223947

`floor((3+A245094(n)/3)/2)`
-/

namespace A353212.P5832338413232223947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 + (A245094 n : ℚ) / 3) / 2⌋

end

end A353212.P5832338413232223947

namespace A353212

/-- `floor((3+A245094(n)/3)/2)` -/
def P5832338413232223947.Spec : Prop :=
  ∀ n, P5832338413232223947.a n = A353212 (n + 1)

end A353212

/-! ## A353212.P16861605042459417384

`∑[1-char[n*A151798(n)+1]]`
-/

namespace A353212.P16861605042459417384
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A151798 n + 1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353212.P16861605042459417384

namespace A353212

/-- `∑[1-char[n*A151798(n)+1]]` -/
def P16861605042459417384.Spec : Prop :=
  ∀ n, P16861605042459417384.a n = A353212 (n + 1)

end A353212

/-! ## A353212.P10758995503671383676

`A057360(A201471(n+3))`
-/

namespace A353212.P10758995503671383676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057360 (A201471 (n + 3)).toNat

end

end A353212.P10758995503671383676

namespace A353212

/-- `A057360(A201471(n+3))` -/
def P10758995503671383676.Spec : Prop :=
  ∀ n, P10758995503671383676.a n = A353212 (n + 1)

end A353212

/-!
# A353213: Number of simple unlabeled non-null graphs on <= n nodes.

The programs for A353213, there is no canonical definition to state claims against.
-/

/-! ## A353213.P16145833105666669789

`A006897(n+1)-1`
-/

namespace A353213.P16145833105666669789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006897 (n + 1) - 1

end

end A353213.P16145833105666669789

/-! ## A353213.P14737391829115488054

`∑[A000088(1+n)]`
-/

namespace A353213.P14737391829115488054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000088 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353213.P14737391829115488054

/-! ## A353213.P13220550151613760863

`∑[abs(Δ[A006897(n)])]`
-/

namespace A353213.P13220550151613760863
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006897 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353213.P13220550151613760863

/-! ## A353213.P14757728179207337157

`∑[record[A000088(col(n))]]`
-/

namespace A353213.P14757728179207337157
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000088 (SequenceMachineLib.triCol n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353213.P14757728179207337157

/-! ## A353213.P2625004002068025539

`∑[A361404(∑[n+1])]`
-/

namespace A353213.P2625004002068025539
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361404 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353213.P2625004002068025539

/-!
# A353216: Smallest highly composite number beginning with n.

The programs for A353216, there is no canonical definition to state claims against.
-/

/-! ## A353216.P18206176139500600894

`∏{p}[n+1, #*val(n+1, #)]*A293472(∑[7*n-5]+5)`
-/

namespace A353216.P18206176139500600894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * n : ℤ) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ) * A293472 (∑ j ∈ Finset.range (n + 1), f2 j + 5).toNat

end

end A353216.P18206176139500600894

/-!
# A353217: Triangular numbers (A000217) with arithmetic derivative (A003415) a palindrome (A002113).

The programs for A353217, there is no canonical definition to state claims against.
-/

/-! ## A353217.P14255112665434074317

`eq[A059268(n), A136522(A003415(n))]`
-/

namespace A353217.P14255112665434074317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136522 (A003415 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A353217.P14255112665434074317

/-! ## A353217.P9839101291188701839

`eq[A094437(n), A136522(A003415(n))]`
-/

namespace A353217.P9839101291188701839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094437 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136522 (A003415 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A353217.P9839101291188701839

/-! ## A353217.P2226266818918735229

`eq[A136522(A003415(n)), A141539(n)]`
-/

namespace A353217.P2226266818918735229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136522 (A003415 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141539 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A353217.P2226266818918735229

/-! ## A353217.P18172960490196472635

`eq[A136522(A003415(n)), A337464(n)]`
-/

namespace A353217.P18172960490196472635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136522 (A003415 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337464 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A353217.P18172960490196472635

/-! ## A353217.P13468330036700624534

`eq[A002260(n+1), A136522(A003415(n))]`
-/

namespace A353217.P13468330036700624534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136522 (A003415 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A353217.P13468330036700624534

/-!
# A353219: Positive integers which cannot be expressed as the sum of three or fewer squares, no more than two of which are greater than 1.

The programs for A353219, the canonical program `A353219.P7197214775389791693` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353219 has offset 1).

The definition of A353219 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7191 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A353219.P7197214775389791693

`∩[A022544(n+1)+1, A022544(n+1)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A353219

/-- `∩[A022544(n+1)+1, A022544(n+1)]` -/
def P7197214775389791693.Spec : Prop :=
  ∀ n, (P7197214775389791693.a n : ℤ) = A353219 (n + 1)

theorem P7197214775389791693.correct : P7197214775389791693.Spec := by
  intro n
  simp only [A353219, Nat.add_sub_cancel]

end A353219

/-! ## A353219.P4137889271215235431

`lt[1, A070176(n)]+1`
-/

namespace A353219.P4137889271215235431
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070176 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A353219.P4137889271215235431

namespace A353219

/-- `lt[1, A070176(n)]+1` -/
def P4137889271215235431.Spec : Prop :=
  ∀ n, (P4137889271215235431.a n : ℤ) = A353219 (n + 1)

end A353219

/-! ## A353219.P1888857390522848588

`lt[1, A070176(abs(1-n))]`
-/

namespace A353219.P1888857390522848588
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070176 |1 - (n : ℤ)|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A353219.P1888857390522848588

namespace A353219

/-- `lt[1, A070176(abs(1-n))]` -/
def P1888857390522848588.Spec : Prop :=
  ∀ n, (P1888857390522848588.a n : ℤ) = A353219 (n + 1)

end A353219

/-! ## A353219.P17705116342753996493

`A020725(lt[1, A070176(n)])`
-/

namespace A353219.P17705116342753996493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070176 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A353219.P17705116342753996493

namespace A353219

/-- `A020725(lt[1, A070176(n)])` -/
def P17705116342753996493.Spec : Prop :=
  ∀ n, P17705116342753996493.a n = A353219 (n + 1)

end A353219

/-! ## A353219.P2544264708085405178

`A065475(lt[1, A070176(n)])`
-/

namespace A353219.P2544264708085405178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070176 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A353219.P2544264708085405178

namespace A353219

/-- `A065475(lt[1, A070176(n)])` -/
def P2544264708085405178.Spec : Prop :=
  ∀ n, P2544264708085405178.a n = A353219 (n + 1)

end A353219

/-! ## A353219.P835896770955747992

`A153152(lt[1, A070176(n)])`
-/

namespace A353219.P835896770955747992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070176 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A353219.P835896770955747992

namespace A353219

/-- `A153152(lt[1, A070176(n)])` -/
def P835896770955747992.Spec : Prop :=
  ∀ n, P835896770955747992.a n = A353219 (n + 1)

end A353219

/-! ## A353219.P15292772698532671979

`eq[A104794(n+1), A104794(n)]+1`
-/

namespace A353219.P15292772698532671979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104794 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104794 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A353219.P15292772698532671979

namespace A353219

/-- `eq[A104794(n+1), A104794(n)]+1` -/
def P15292772698532671979.Spec : Prop :=
  ∀ n, (P15292772698532671979.a n : ℤ) = A353219 (n + 1)

end A353219

/-! ## A353219.P12193271174953038995

`eq[A004018(n+1), A229062(n)]+1`
-/

namespace A353219.P12193271174953038995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004018 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229062 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A353219.P12193271174953038995

namespace A353219

/-- `eq[A004018(n+1), A229062(n)]+1` -/
def P12193271174953038995.Spec : Prop :=
  ∀ n, (P12193271174953038995.a n : ℤ) = A353219 (n + 1)

end A353219

/-! ## A353219.P9223414327665179659

`eq[A256282(n+1), A256282(n)]+1`
-/

namespace A353219.P9223414327665179659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256282 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256282 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A353219.P9223414327665179659

namespace A353219

/-- `eq[A256282(n+1), A256282(n)]+1` -/
def P9223414327665179659.Spec : Prop :=
  ∀ n, (P9223414327665179659.a n : ℤ) = A353219 (n + 1)

end A353219

/-! ## A353219.P2484151132843914135

`eq[A002102(n), A281155(n)]`
-/

namespace A353219.P2484151132843914135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002102 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281155 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A353219.P2484151132843914135

namespace A353219

/-- `eq[A002102(n), A281155(n)]` -/
def P2484151132843914135.Spec : Prop :=
  ∀ n, (P2484151132843914135.a n : ℤ) = A353219 (n + 1)

end A353219

/-! ## A353219.P8867616829924443717

`eq[A281155(n), A347710(n)]`
-/

namespace A353219.P8867616829924443717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281155 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347710 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A353219.P8867616829924443717

namespace A353219

/-- `eq[A281155(n), A347710(n)]` -/
def P8867616829924443717.Spec : Prop :=
  ∀ n, (P8867616829924443717.a n : ℤ) = A353219 (n + 1)

end A353219

/-!
# A353220: a(n) is the result of n applications of the function f to n, where f(x) = floor((3*x + 1)/2) (A007494).

The programs for A353220, there is no canonical definition to state claims against.
-/

/-! ## A353220.P11581481660166074782

`A002024(A006815(n+1))-A003963(n+1)`
-/

namespace A353220.P11581481660166074782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A006815 (n + 1)).toNat - A003963 (n + 1)

end

end A353220.P11581481660166074782

/-!
# A353221: Squarefree base-2 Fermat pseudoprimes divisible by a Wieferich prime.

The programs for A353221, there is no canonical definition to state claims against.
-/

/-! ## A353221.P8165230904099610770

`∩[A001567(n+1), A331021(n+1)]`
-/

namespace A353221.P8165230904099610770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331021 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A353221.P8165230904099610770

/-!
# A353222: Expansion of e.g.f. (1 - x^3)^(-1/x).

The programs for A353222, there is no canonical definition to state claims against.
-/

/-! ## A353222.P14449816769833841407

`A004526(gcd(2, n)*A293494(n))`
-/

namespace A353222.P14449816769833841407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 ((Nat.gcd 2 n : ℤ) * A293494 n).toNat

end

end A353222.P14449816769833841407

/-! ## A353222.P3588248529216089949

`A004525(A040001(n)*A293494(n))`
-/

namespace A353222.P3588248529216089949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A040001 n * A293494 n).toNat

end

end A353222.P3588248529216089949

/-! ## A353222.P4912024589191024040

`A110654(A040001(n)*A293494(n))`
-/

namespace A353222.P4912024589191024040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A040001 n * A293494 n).toNat

end

end A353222.P4912024589191024040

/-!
# A353223: Expansion of e.g.f. (1 - x^3)^(-1/x^2).

The programs for A353223, there is no canonical definition to state claims against.
-/

/-! ## A353223.P17742561712076141299

`A001651(A373517(n))`
-/

namespace A353223.P17742561712076141299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (A373517 n).toNat

end

end A353223.P17742561712076141299

/-! ## A353223.P13175426477222601382

`A004526(3*A373517(n))`
-/

namespace A353223.P13175426477222601382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (3 * A373517 n).toNat

end

end A353223.P13175426477222601382

/-! ## A353223.P13514622401426582281

`A285869(3*A373517(n))`
-/

namespace A353223.P13514622401426582281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285869 (3 * A373517 n).toNat

end

end A353223.P13514622401426582281

/-! ## A353223.P2480551052547981395

`A106249(abs(A293565(n))+1)`
-/

namespace A353223.P2480551052547981395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106249 (|A293565 n| + 1).toNat

end

end A353223.P2480551052547981395

/-!
# A353224: Expansion of e.g.f. (1 - x^4)^(-1/x).

The programs for A353224, there is no canonical definition to state claims against.
-/

/-! ## A353224.P7376531265709538630

`A293526(n)/A000034(A184974(n))`
-/

namespace A353224.P7376531265709538630
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293526 n : ℚ) / (A000034 (A184974 n).toNat : ℚ)

end

end A353224.P7376531265709538630

/-! ## A353224.P6674156897315944516

`A293526(n)/A160338(A106627(n))`
-/

namespace A353224.P6674156897315944516
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293526 n : ℚ) / (A160338 (A106627 n).toNat : ℚ)

end

end A353224.P6674156897315944516

/-! ## A353224.P16120029869657844952

`A293526(n)/A163109(A105963(n))`
-/

namespace A353224.P16120029869657844952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293526 n : ℚ) / (A163109 (A105963 n).toNat : ℚ)

end

end A353224.P16120029869657844952

/-! ## A353224.P4387142102172481664

`A293526(n)/A399931(A391192(n))`
-/

namespace A353224.P4387142102172481664
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293526 n : ℚ) / (A399931 (A391192 n).toNat : ℚ)

end

end A353224.P4387142102172481664

/-! ## A353224.P13014683575218595260

`A293526(n)/A066099(A293536(n+5))`
-/

namespace A353224.P13014683575218595260
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293526 n : ℚ) / (A066099 (A293536 (n + 5)).toNat : ℚ)

end

end A353224.P13014683575218595260

/-!
# A353225: Expansion of e.g.f. (1 - x^4)^(-1/x^3).

The programs for A353225, there is no canonical definition to state claims against.
-/

/-! ## A353225.P13266344657512681186

`A008619(10*12*C(n, 5))`
-/

namespace A353225.P13266344657512681186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (10 * (12 * Nat.choose n 5))

end

end A353225.P13266344657512681186

/-! ## A353225.P13030875108344493414

`A106466(10*12*C(n, 5))`
-/

namespace A353225.P13030875108344493414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106466 (10 * (12 * Nat.choose n 5))

end

end A353225.P13030875108344493414

/-! ## A353225.P17225161259254473669

`A159481(10*12*C(n, 5))`
-/

namespace A353225.P17225161259254473669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159481 (10 * (12 * Nat.choose n 5))

end

end A353225.P17225161259254473669

/-! ## A353225.P15527372370930457038

`A032742(C(n, 5)*120+2)`
-/

namespace A353225.P15527372370930457038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (Nat.choose n 5 * 120 + 2)

end

end A353225.P15527372370930457038

/-!
# A353226: Expansion of e.g.f. (1 - x^2)^(-x).

The programs for A353226, there is no canonical definition to state claims against.
-/

/-! ## A353226.P7300259301200006453

`A250068(A000111(n))*A357966(n)`
-/

namespace A353226.P7300259301200006453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250068 (A000111 n).toNat * A357966 n

end

end A353226.P7300259301200006453

/-! ## A353226.P15717711594426804222

`A319608(A369776(n))*A357966(n)`
-/

namespace A353226.P15717711594426804222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319608 (A369776 n).toNat * A357966 n

end

end A353226.P15717711594426804222

/-! ## A353226.P6080784920049436478

`A069288(A000045(2*n+1))*A357966(n)`
-/

namespace A353226.P6080784920049436478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069288 (A000045 (2 * n + 1)).toNat * A357966 n

end

end A353226.P6080784920049436478

/-! ## A353226.P7634723391461262481

`A060128(A053556(n))*A357966(n)`
-/

namespace A353226.P7634723391461262481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060128 (A053556 n).toNat * A357966 n

end

end A353226.P7634723391461262481

/-! ## A353226.P1030393171565248144

`A060128(A107591(n))*A357966(n)`
-/

namespace A353226.P1030393171565248144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060128 (A107591 n).toNat * A357966 n

end

end A353226.P1030393171565248144

/-!
# A353227: Expansion of e.g.f. (1 - x^3)^(-x).

The programs for A353227, there is no canonical definition to state claims against.
-/

/-! ## A353227.P177541360855418470

`A333768(A000041(n))*A357967(n)`
-/

namespace A353227.P177541360855418470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333768 (A000041 n).toNat * A357967 n

end

end A353227.P177541360855418470

/-! ## A353227.P13810947573666013573

`A128582(A375558(n))*A357967(n)`
-/

namespace A353227.P13810947573666013573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128582 (A375558 n).toNat * A357967 n

end

end A353227.P13810947573666013573

/-! ## A353227.P8983547947956102594

`A030598(A109538(2*n))*A357967(n)`
-/

namespace A353227.P8983547947956102594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030598 (A109538 (2 * n)).toNat * A357967 n

end

end A353227.P8983547947956102594

/-! ## A353227.P4415074511539272288

`A088569(A006720(n))*A357967(n)`
-/

namespace A353227.P4415074511539272288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088569 (A006720 n).toNat * A357967 n

end

end A353227.P4415074511539272288

/-! ## A353227.P13839892692800019018

`A279387(A027642(n))*A357967(n)`
-/

namespace A353227.P13839892692800019018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279387 (A027642 n).toNat * A357967 n

end

end A353227.P13839892692800019018

/-!
# A353228: Expansion of e.g.f. (1 - x)^(-x^2).

The programs for A353228, there is no canonical definition to state claims against.
-/

/-! ## A353228.P10922398967609088454

`A355609(∑[n+3])`
-/

namespace A353228.P10922398967609088454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355609 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A353228.P10922398967609088454

/-!
# A353229: Expansion of e.g.f. (1 - x)^(-x^3).

The programs for A353229, there is no canonical definition to state claims against.
-/

/-! ## A353229.P5351481049729711878

`A355609(A155212(n)+4)`
-/

namespace A353229.P5351481049729711878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355609 (A155212 n + 4).toNat

end

end A353229.P5351481049729711878

/-!
# A353230: Number of Condorcet voting profiles with three candidates and 2n-1 voters where all the choices are from {123, 231, 312}.

The programs for A353230, the canonical program `A353230.P15633279355809183141` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353230 has offset 1).

The definition of A353230 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A353230.P15633279355809183141

`((17*(n+1)-21)*a(n-1)-(72*(n+1)-108)*a(n-2))/n` with `a(0)=0, a(1)=6`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A353230

/-- `((17*(n+1)-21)*a(n-1)-(72*(n+1)-108)*a(n-2))/n` -/
def P15633279355809183141.Spec : Prop :=
  ∀ n, P15633279355809183141.a n = (A353230 (n + 1) : ℚ)

end A353230

/-!
# A353232: a(n) is the number of ways to split [n] = {1,2,...,n} into two (possibly empty) complementary intervals {1,2,...,i} and {i+1,i+2,...,n} and then, if both intervals are nonempty, select 2 nonempty blocks/cells (i.e., subintervals) from each of them, or if one of the intervals is empty, select 2 nonempty blocks/cells from the nonempty interval.

The programs for A353232, the canonical program `A353232.P8029843242093899343` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353232 has offset 1).

The definition of A353232 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A353232.P8029843242093899343

`2*C(n+1, 2)+C(n+2, 5)`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A353232

/-- `2*C(n+1, 2)+C(n+2, 5)` -/
def P8029843242093899343.Spec : Prop :=
  ∀ n, (P8029843242093899343.a n : ℤ) = A353232 (n + 1)

theorem P8029843242093899343.correct : P8029843242093899343.Spec := by
  intro n
  simp only [A353232, Nat.add_sub_cancel]

end A353232

/-! ## A353232.P4488823010160303745

`ogf((2x-6x^2+7x^3-2x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A353232.P4488823010160303745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -6, 7, -2] [1, -6, 15, -20, 15, -6, 1] n

end

end A353232.P4488823010160303745

namespace A353232

/-- `ogf((2x-6x^2+7x^3-2x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P4488823010160303745.Spec : Prop :=
  ∀ n, P4488823010160303745.a n = A353232 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4488823010160303745.correct : P4488823010160303745.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A353232, Nat.add_sub_cancel, A353232.P4488823010160303745.a, A353232.P8029843242093899343.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A353232

/-! ## A353232.P15367549122110771863

`(n+1)*n*((n+1)^3-4*(n+1)²+n+1+126)/120`
-/

namespace A353232.P15367549122110771863
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * n : ℤ) * (((n + 1) ^ 3 : ℤ) - (4 * (n + 1) ^ 2 : ℤ) + (n + 1 : ℤ) + 126) : ℚ) / 120

end

end A353232.P15367549122110771863

namespace A353232

/-- `(n+1)*n*((n+1)^3-4*(n+1)²+n+1+126)/120` -/
def P15367549122110771863.Spec : Prop :=
  ∀ n, P15367549122110771863.a n = (A353232 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15367549122110771863.correct : P15367549122110771863.Spec := by
  intro n
  simp only [A353232, Nat.add_sub_cancel, A353232.P15367549122110771863.a, A353232.P8029843242093899343.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A353232

/-! ## A353232.P17001944563013005328

`∑[∑[C(n, 3)+2]-2]`
-/

namespace A353232.P17001944563013005328
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3 + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353232.P17001944563013005328

namespace A353232

/-- `∑[∑[C(n, 3)+2]-2]` -/
def P17001944563013005328.Spec : Prop :=
  ∀ n, P17001944563013005328.a n = A353232 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17001944563013005328.correct : P17001944563013005328.Spec := by
  sequence_tactic Tactics.offset_window_closers [A353232] [A353232.P17001944563013005328.f2, A353232.P17001944563013005328.f1, A353232.P17001944563013005328.a, A353232.P8029843242093899343.a] []

end A353232

/-! ## A353232.P9946632228967786540

`∑[∑[C(n, 3)]+2*n]`
-/

namespace A353232.P9946632228967786540
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353232.P9946632228967786540

namespace A353232

/-- `∑[∑[C(n, 3)]+2*n]` -/
def P9946632228967786540.Spec : Prop :=
  ∀ n, (P9946632228967786540.a n : ℤ) = A353232 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9946632228967786540.correct : P9946632228967786540.Spec := by
  sequence_tactic Tactics.offset_window_closers [A353232] [A353232.P9946632228967786540.f2, A353232.P9946632228967786540.f1, A353232.P9946632228967786540.a, A353232.P8029843242093899343.a] []

end A353232

/-! ## A353232.P12902141972296027631

`∑[∑[C(n, 3)]+n+n]`
-/

namespace A353232.P12902141972296027631
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353232.P12902141972296027631

namespace A353232

/-- `∑[∑[C(n, 3)]+n+n]` -/
def P12902141972296027631.Spec : Prop :=
  ∀ n, (P12902141972296027631.a n : ℤ) = A353232 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12902141972296027631.correct : P12902141972296027631.Spec := by
  sequence_tactic Tactics.offset_window_closers [A353232] [A353232.P12902141972296027631.f2, A353232.P12902141972296027631.f1, A353232.P12902141972296027631.a, A353232.P8029843242093899343.a] []

end A353232

/-! ## A353232.P8258908560347428960

`C(n+2, 5)+n²+n`
-/

namespace A353232.P8258908560347428960
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 5 + (n ^ 2 + n)

end

end A353232.P8258908560347428960

namespace A353232

/-- `C(n+2, 5)+n²+n` -/
def P8258908560347428960.Spec : Prop :=
  ∀ n, (P8258908560347428960.a n : ℤ) = A353232 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8258908560347428960.correct : P8258908560347428960.Spec := by
  intro n
  simp only [A353232, Nat.add_sub_cancel, A353232.P8258908560347428960.a, A353232.P8029843242093899343.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A353232

/-! ## A353232.P4876339556789692265

`∑[∑[∑[n-(2-a(n-1))]]]` with `a(0)=0, a(1)=2, a(2)=0`
-/

namespace A353232.P4876339556789692265
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 0] fun n f3 =>
  (n : ℤ) - (2 - f3 (n - 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353232.P4876339556789692265

namespace A353232

/-- `∑[∑[∑[n-(2-a(n-1))]]]` -/
def P4876339556789692265.Spec : Prop :=
  ∀ n, P4876339556789692265.a n = A353232 (n + 1)

end A353232

/-! ## A353232.P15434602198362918137

`A027660(n)-A116699(n+1)`
-/

namespace A353232.P15434602198362918137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027660 n - A116699 (n + 1)

end

end A353232.P15434602198362918137

namespace A353232

/-- `A027660(n)-A116699(n+1)` -/
def P15434602198362918137.Spec : Prop :=
  ∀ n, P15434602198362918137.a n = A353232 (n + 1)

end A353232

/-! ## A353232.P17871781475962909140

`∑[A101338(n)+n]-A101338(n)`
-/

namespace A353232.P17871781475962909140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101338 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A101338 n

end

end A353232.P17871781475962909140

namespace A353232

/-- `∑[A101338(n)+n]-A101338(n)` -/
def P17871781475962909140.Spec : Prop :=
  ∀ n, P17871781475962909140.a n = A353232 (n + 1)

end A353232

/-! ## A353232.P14940576858295596511

`A000217(n)+A057703(n)+A000332(n)`
-/

namespace A353232.P14940576858295596511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n + (A057703 n + A000332 n)

end

end A353232.P14940576858295596511

namespace A353232

/-- `A000217(n)+A057703(n)+A000332(n)` -/
def P14940576858295596511.Spec : Prop :=
  ∀ n, P14940576858295596511.a n = A353232 (n + 1)

end A353232

/-! ## A353232.P8299175920431022338

`n²+n+∑[A000332(n+1)]`
-/

namespace A353232.P8299175920431022338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + n : ℤ) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353232.P8299175920431022338

namespace A353232

/-- `n²+n+∑[A000332(n+1)]` -/
def P8299175920431022338.Spec : Prop :=
  ∀ n, P8299175920431022338.a n = A353232 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8299175920431022338.correct : P8299175920431022338.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A353232] [A353232.P8299175920431022338.f1, A353232.P8299175920431022338.a, A353232.P8029843242093899343.a] [A000332, A000332.P5946310388023661265.a]

end A353232

/-! ## A353232.P1758403675317597394

`A057703(n+1)-A050407(n+1)`
-/

namespace A353232.P1758403675317597394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057703 (n + 1) - A050407 (n + 1)

end

end A353232.P1758403675317597394

namespace A353232

/-- `A057703(n+1)-A050407(n+1)` -/
def P1758403675317597394.Spec : Prop :=
  ∀ n, P1758403675317597394.a n = A353232 (n + 1)

end A353232

/-! ## A353232.P17328734335068698600

`A000389(n+1)+A055795(n+1)+A000217(n)`
-/

namespace A353232.P17328734335068698600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000389 (n + 1) + (A055795 (n + 1) + A000217 n)

end

end A353232.P17328734335068698600

namespace A353232

/-- `A000389(n+1)+A055795(n+1)+A000217(n)` -/
def P17328734335068698600.Spec : Prop :=
  ∀ n, P17328734335068698600.a n = A353232 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17328734335068698600.correct : P17328734335068698600.Spec := by
  intro n
  simp only [A353232, Nat.add_sub_cancel, A353232.P17328734335068698600.a, A353232.P8029843242093899343.a, A000217, A000217.P10269402890581615239.a, A000389, A000389.P15450220129395289428.a, A055795, A055795.P17285801603062217731.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A353232

/-! ## A353232.P15868777581005129068

`n²+n+A000389(n+2)`
-/

namespace A353232.P15868777581005129068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + n : ℤ) + A000389 (n + 2)

end

end A353232.P15868777581005129068

namespace A353232

/-- `n²+n+A000389(n+2)` -/
def P15868777581005129068.Spec : Prop :=
  ∀ n, P15868777581005129068.a n = A353232 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15868777581005129068.correct : P15868777581005129068.Spec := by
  intro n
  simp only [A353232, Nat.add_sub_cancel, A353232.P15868777581005129068.a, A353232.P8029843242093899343.a, A000389, A000389.P15450220129395289428.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A353232

/-!
# A353233: Möbius transform of sigma_n(n).

The programs for A353233, there is no canonical definition to state claims against.
-/

/-! ## A353233.P11130781995805919740

`(1+n)*A158952(n+1)`
-/

namespace A353233.P11130781995805919740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A158952 (n + 1)

end

end A353233.P11130781995805919740

/-!
# A353235: Number of divisors of n whose arithmetic derivative is odd.

The programs for A353235, the canonical program `A353235.P6300891181609655592` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353235 has offset 1).

The definition of A353235 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A353236, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A353235.P6300891181609655592

`A000005(n+1)-A353236(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A353235

/-- `A000005(n+1)-A353236(n+1)` -/
def P6300891181609655592.Spec : Prop :=
  ∀ n, P6300891181609655592.a n = A353235 (n + 1)

theorem P6300891181609655592.correct : P6300891181609655592.Spec := by
  intro n
  simp only [A353235, Nat.add_sub_cancel]

end A353235

/-! ## A353235.P155491323680030046

`A000005(n+1)/2-A353237(n+1)/2`
-/

namespace A353235.P155491323680030046
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / 2 - (A353237 (n + 1) : ℚ) / 2

end

end A353235.P155491323680030046

namespace A353235

/-- `A000005(n+1)/2-A353237(n+1)/2` -/
def P155491323680030046.Spec : Prop :=
  ∀ n, P155491323680030046.a n = (A353235 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P155491323680030046.correct : P155491323680030046.Spec := by
  intro n
  simp only [A353235, Nat.add_sub_cancel, A353235.P155491323680030046.a, A353235.P6300891181609655592.a, A000005, A000005.P16091521709108585461.a, A353236, A353236.P98067381486567870.f2, A353236.P98067381486567870.f1, A353236.P98067381486567870.a, A353237, A353237.P4271604717937279072.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A353235

/-! ## A353235.P4604323119572332469

`∑{d}[1+n, A165560(#)]`
-/

namespace A353235.P4604323119572332469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A165560 d

end

end A353235.P4604323119572332469

namespace A353235

/-- `∑{d}[1+n, A165560(#)]` -/
def P4604323119572332469.Spec : Prop :=
  ∀ n, P4604323119572332469.a n = A353235 (n + 1)

end A353235

/-! ## A353235.P1663617155323484847

`∑{d}[n+1, A003415(#)%2]`
-/

namespace A353235.P1663617155323484847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Int.tmod (A003415 d) 2

end

end A353235.P1663617155323484847

namespace A353235

/-- `∑{d}[n+1, A003415(#)%2]` -/
def P1663617155323484847.Spec : Prop :=
  ∀ n, P1663617155323484847.a n = A353235 (n + 1)

end A353235

/-! ## A353235.P8746342010985963355

`∑{d}[n+1, (A168036(#)+#)%2]`
-/

namespace A353235.P8746342010985963355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Int.tmod (A168036 d + (d : ℤ)) 2

end

end A353235.P8746342010985963355

namespace A353235

/-- `∑{d}[n+1, (A168036(#)+#)%2]` -/
def P8746342010985963355.Spec : Prop :=
  ∀ n, P8746342010985963355.a n = A353235 (n + 1)

end A353235

/-! ## A353235.P4116151398586648638

`A353375((n+1)/ceil(xor(n, n+1)/4))`
-/

namespace A353235.P4116151398586648638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353375 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (⌈(Nat.xor n (n + 1) : ℚ) / 4⌉ : ℚ))).toNat

end

end A353235.P4116151398586648638

namespace A353235

/-- `A353375((n+1)/ceil(xor(n, n+1)/4))` -/
def P4116151398586648638.Spec : Prop :=
  ∀ n, P4116151398586648638.a n = A353235 (n + 1)

end A353235

/-! ## A353235.P9259665208418937772

`A004526(3^(n%2)*∑{d}[n+1, #%2])`
-/

namespace A353235.P9259665208418937772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (3 ^ (n % 2) * (∑ d ∈ Nat.divisors (f1 n), d % 2))

end

end A353235.P9259665208418937772

namespace A353235

/-- `A004526(3^(n%2)*∑{d}[n+1, #%2])` -/
def P9259665208418937772.Spec : Prop :=
  ∀ n, P9259665208418937772.a n = A353235 (n + 1)

end A353235

/-! ## A353235.P16544177921731819669

`A069733(n+1)-A369257(n+1)`
-/

namespace A353235.P16544177921731819669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069733 (n + 1) - A369257 (n + 1)

end

end A353235.P16544177921731819669

namespace A353235

/-- `A069733(n+1)-A369257(n+1)` -/
def P16544177921731819669.Spec : Prop :=
  ∀ n, P16544177921731819669.a n = A353235 (n + 1)

end A353235

/-! ## A353235.P14709148785275839562

`A353236(n+1)-A353237(n+1)`
-/

namespace A353235.P14709148785275839562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353236 (n + 1) - A353237 (n + 1)

end

end A353235.P14709148785275839562

namespace A353235

/-- `A353236(n+1)-A353237(n+1)` -/
def P14709148785275839562.Spec : Prop :=
  ∀ n, P14709148785275839562.a n = A353235 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14709148785275839562.correct : P14709148785275839562.Spec := by
  intro n
  simp only [A353235, Nat.add_sub_cancel, A353235.P14709148785275839562.a, A353235.P6300891181609655592.a, A000005, A000005.P16091521709108585461.a, A353236, A353236.P98067381486567870.f2, A353236.P98067381486567870.f1, A353236.P98067381486567870.a, A353237, A353237.P4271604717937279072.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A353235

/-! ## A353235.P9038570006953221311

`∏{e}[n+1, #+1]-ceil(∑{d}[n+1, A098178(#)]/2)`
-/

namespace A353235.P9038570006953221311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) - ⌈((∑ d ∈ Nat.divisors (f2 n), A098178 d : ℤ) : ℚ) / 2⌉

end

end A353235.P9038570006953221311

namespace A353235

/-- `∏{e}[n+1, #+1]-ceil(∑{d}[n+1, A098178(#)]/2)` -/
def P9038570006953221311.Spec : Prop :=
  ∀ n, P9038570006953221311.a n = A353235 (n + 1)

end A353235

/-! ## A353235.P6191265453458900383

`A056924(2*(n+1))-A034178(n+1)`
-/

namespace A353235.P6191265453458900383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056924 (2 * (n + 1)) - A034178 (n + 1)

end

end A353235.P6191265453458900383

namespace A353235

/-- `A056924(2*(n+1))-A034178(n+1)` -/
def P6191265453458900383.Spec : Prop :=
  ∀ n, P6191265453458900383.a n = A353235 (n + 1)

end A353235

/-! ## A353235.P11581867331945565225

`∑{d}[n+1, A360123(#²)]`
-/

namespace A353235.P11581867331945565225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A360123 (d ^ 2)

end

end A353235.P11581867331945565225

namespace A353235

/-- `∑{d}[n+1, A360123(#²)]` -/
def P11581867331945565225.Spec : Prop :=
  ∀ n, P11581867331945565225.a n = A353235 (n + 1)

end A353235

/-!
# A353236: Number of divisors of n whose arithmetic derivative is even.

The programs for A353236, the canonical program `A353236.P98067381486567870` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353236 has offset 1).

The definition of A353236 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A353237, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A353236.P14607589289985292770

`A000005(n+1)-A353235(n+1)`
-/

namespace A353236.P14607589289985292770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A353235 (n + 1)

end

end A353236.P14607589289985292770

namespace A353236

/-- `A000005(n+1)-A353235(n+1)` -/
def P14607589289985292770.Spec : Prop :=
  ∀ n, P14607589289985292770.a n = A353236 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14607589289985292770.correct : P14607589289985292770.Spec := by
  intro n
  simp only [A353236, Nat.add_sub_cancel, A353236.P14607589289985292770.a, A353236.P98067381486567870.f2, A353236.P98067381486567870.f1, A353236.P98067381486567870.a, A000005, A000005.P16091521709108585461.a, A353235, A353235.P6300891181609655592.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A353236

/-! ## A353236.P5469413196862298030

`A000005(n+1)/2+A353237(n+1)/2`
-/

namespace A353236.P5469413196862298030
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / 2 + (A353237 (n + 1) : ℚ) / 2

end

end A353236.P5469413196862298030

namespace A353236

/-- `A000005(n+1)/2+A353237(n+1)/2` -/
def P5469413196862298030.Spec : Prop :=
  ∀ n, P5469413196862298030.a n = (A353236 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5469413196862298030.correct : P5469413196862298030.Spec := by
  intro n
  simp only [A353236, Nat.add_sub_cancel, A353236.P5469413196862298030.a, A353236.P98067381486567870.f2, A353236.P98067381486567870.f1, A353236.P98067381486567870.a, A000005, A000005.P16091521709108585461.a, A353237, A353237.P4271604717937279072.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A353236

/-! ## A353236.P98067381486567870

`ceil(∑{d}[gcd(n+1, ∑[n]), gcd(2, #)]/2)`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A353236

/-- `ceil(∑{d}[gcd(n+1, ∑[n]), gcd(2, #)]/2)` -/
def P98067381486567870.Spec : Prop :=
  ∀ n, P98067381486567870.a n = A353236 (n + 1)

theorem P98067381486567870.correct : P98067381486567870.Spec := by
  intro n
  simp only [A353236, Nat.add_sub_cancel]

end A353236

/-! ## A353236.P1882494708303999603

`∑{d}[n+1, A358680(#)]`
-/

namespace A353236.P1882494708303999603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A358680 d

end

end A353236.P1882494708303999603

namespace A353236

/-- `∑{d}[n+1, A358680(#)]` -/
def P1882494708303999603.Spec : Prop :=
  ∀ n, P1882494708303999603.a n = A353236 (n + 1)

end A353236

/-! ## A353236.P14546316902112945580

`ceil(A145390(n+1)/2)`
-/

namespace A353236.P14546316902112945580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A145390 (n + 1) : ℚ) / 2⌉

end

end A353236.P14546316902112945580

namespace A353236

/-- `ceil(A145390(n+1)/2)` -/
def P14546316902112945580.Spec : Prop :=
  ∀ n, P14546316902112945580.a n = A353236 (n + 1)

end A353236

/-! ## A353236.P16701250166148842785

`∑{d}[n+1, (A003415(#)+1)%2]`
-/

namespace A353236.P16701250166148842785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Int.tmod (A003415 d + 1) 2

end

end A353236.P16701250166148842785

namespace A353236

/-- `∑{d}[n+1, (A003415(#)+1)%2]` -/
def P16701250166148842785.Spec : Prop :=
  ∀ n, P16701250166148842785.a n = A353236 (n + 1)

end A353236

/-! ## A353236.P11523572075235629427

`A065033(∑{d}[gcd(n+1, ∑[n]), gcd(2, #)])`
-/

namespace A353236.P11523572075235629427
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (∑ d ∈ Nat.divisors (f1 n), Nat.gcd 2 d)

end

end A353236.P11523572075235629427

namespace A353236

/-- `A065033(∑{d}[gcd(n+1, ∑[n]), gcd(2, #)])` -/
def P11523572075235629427.Spec : Prop :=
  ∀ n, P11523572075235629427.a n = A353236 (n + 1)

end A353236

/-! ## A353236.P3924095820144131652

`∏{e}[n+1, #+1]-∑{d}[n+1, A165560(#)]`
-/

namespace A353236.P3924095820144131652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) - ∑ d ∈ Nat.divisors (f2 n), A165560 d

end

end A353236.P3924095820144131652

namespace A353236

/-- `∏{e}[n+1, #+1]-∑{d}[n+1, A165560(#)]` -/
def P3924095820144131652.Spec : Prop :=
  ∀ n, P3924095820144131652.a n = A353236 (n + 1)

end A353236

/-! ## A353236.P2950191001087848600

`∑{d}[n+1, (#+n)%2]-A004526(∑{d}[n+1, #%2])`
-/

namespace A353236.P2950191001087848600
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), (d + n) % 2 : ℕ) : ℤ) - A004526 (∑ d ∈ Nat.divisors (f2 n), d % 2)

end

end A353236.P2950191001087848600

namespace A353236

/-- `∑{d}[n+1, (#+n)%2]-A004526(∑{d}[n+1, #%2])` -/
def P2950191001087848600.Spec : Prop :=
  ∀ n, P2950191001087848600.a n = A353236 (n + 1)

end A353236

/-! ## A353236.P8423059654247307684

`A353237(n+1)+A353235(n+1)`
-/

namespace A353236.P8423059654247307684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353237 (n + 1) + A353235 (n + 1)

end

end A353236.P8423059654247307684

namespace A353236

/-- `A353237(n+1)+A353235(n+1)` -/
def P8423059654247307684.Spec : Prop :=
  ∀ n, P8423059654247307684.a n = A353236 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8423059654247307684.correct : P8423059654247307684.Spec := by
  intro n
  simp only [A353236, Nat.add_sub_cancel, A353236.P8423059654247307684.a, A353236.P98067381486567870.f2, A353236.P98067381486567870.f1, A353236.P98067381486567870.a, A353235, A353235.P6300891181609655592.a, A353237, A353237.P4271604717937279072.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A353236

/-! ## A353236.P8665434474190261402

`A320111(n+1)-A369258(n+1)`
-/

namespace A353236.P8665434474190261402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (n + 1) - A369258 (n + 1)

end

end A353236.P8665434474190261402

namespace A353236

/-- `A320111(n+1)-A369258(n+1)` -/
def P8665434474190261402.Spec : Prop :=
  ∀ n, P8665434474190261402.a n = A353236 (n + 1)

end A353236

/-! ## A353236.P8954873984733093931

`ceil(∑{d}[n+1, A098178(#)]/2)`
-/

namespace A353236.P8954873984733093931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ d ∈ Nat.divisors (f1 n), A098178 d : ℤ) : ℚ) / 2⌉

end

end A353236.P8954873984733093931

namespace A353236

/-- `ceil(∑{d}[n+1, A098178(#)]/2)` -/
def P8954873984733093931.Spec : Prop :=
  ∀ n, P8954873984733093931.a n = A353236 (n + 1)

end A353236

/-! ## A353236.P4221043183174482349

`A034178(2*(n+1))+A034178(n+1)`
-/

namespace A353236.P4221043183174482349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034178 (2 * (n + 1)) + A034178 (n + 1)

end

end A353236.P4221043183174482349

namespace A353236

/-- `A034178(2*(n+1))+A034178(n+1)` -/
def P4221043183174482349.Spec : Prop :=
  ∀ n, P4221043183174482349.a n = A353236 (n + 1)

end A353236

/-!
# A353237: a(n) = Sum_{d|n} (-1)^(d'), where d' is the arithmetic derivative of d (A003415).

The programs for A353237, the canonical program `A353237.P4271604717937279072` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353237 has offset 1).

The definition of A353237 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A353236, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A353237.P18339780418423840705

`A000005(n+1)-2*A353235(n+1)`
-/

namespace A353237.P18339780418423840705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - 2 * A353235 (n + 1)

end

end A353237.P18339780418423840705

namespace A353237

/-- `A000005(n+1)-2*A353235(n+1)` -/
def P18339780418423840705.Spec : Prop :=
  ∀ n, P18339780418423840705.a n = A353237 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18339780418423840705.correct : P18339780418423840705.Spec := by
  intro n
  simp only [A353237, Nat.add_sub_cancel, A353237.P18339780418423840705.a, A353237.P4271604717937279072.a, A000005, A000005.P16091521709108585461.a, A353235, A353235.P6300891181609655592.a, A353236, A353236.P98067381486567870.f2, A353236.P98067381486567870.f1, A353236.P98067381486567870.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A353237

/-! ## A353237.P4271604717937279072

`2*A353236(n+1)-A000005(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A353237

/-- `2*A353236(n+1)-A000005(n+1)` -/
def P4271604717937279072.Spec : Prop :=
  ∀ n, P4271604717937279072.a n = A353237 (n + 1)

theorem P4271604717937279072.correct : P4271604717937279072.Spec := by
  intro n
  simp only [A353237, Nat.add_sub_cancel]

end A353237

/-! ## A353237.P16584615019813897327

`∑{d}[1+n, A359792(#)]`
-/

namespace A353237.P16584615019813897327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A359792 d

end

end A353237.P16584615019813897327

namespace A353237

/-- `∑{d}[1+n, A359792(#)]` -/
def P16584615019813897327.Spec : Prop :=
  ∀ n, P16584615019813897327.a n = A353237 (n + 1)

end A353237

/-! ## A353237.P5627163315910877241

`abs(∑{d}[n+1, (-1)^#])-A052928(∑{d}[n+1, #%2])`
-/

namespace A353237.P5627163315910877241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ d ∈ Nat.divisors (f1 n), (-1) ^ d| - A052928 (∑ d ∈ Nat.divisors (f2 n), d % 2)

end

end A353237.P5627163315910877241

namespace A353237

/-- `abs(∑{d}[n+1, (-1)^#])-A052928(∑{d}[n+1, #%2])` -/
def P5627163315910877241.Spec : Prop :=
  ∀ n, P5627163315910877241.a n = A353237 (n + 1)

end A353237

/-! ## A353237.P13927448417787578510

`A353236(n+1)-A353235(n+1)`
-/

namespace A353237.P13927448417787578510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353236 (n + 1) - A353235 (n + 1)

end

end A353237.P13927448417787578510

namespace A353237

/-- `A353236(n+1)-A353235(n+1)` -/
def P13927448417787578510.Spec : Prop :=
  ∀ n, P13927448417787578510.a n = A353237 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13927448417787578510.correct : P13927448417787578510.Spec := by
  intro n
  simp only [A353237, Nat.add_sub_cancel, A353237.P13927448417787578510.a, A353237.P4271604717937279072.a, A000005, A000005.P16091521709108585461.a, A353235, A353235.P6300891181609655592.a, A353236, A353236.P98067381486567870.f2, A353236.P98067381486567870.f1, A353236.P98067381486567870.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A353237

/-! ## A353237.P7261016906110543813

`A000005(n+1)-A005843(A353235(n+1))`
-/

namespace A353237.P7261016906110543813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A005843 (A353235 (n + 1)).toNat

end

end A353237.P7261016906110543813

namespace A353237

/-- `A000005(n+1)-A005843(A353235(n+1))` -/
def P7261016906110543813.Spec : Prop :=
  ∀ n, P7261016906110543813.a n = A353237 (n + 1)

end A353237

/-! ## A353237.P5813853784524064689

`∑{d}[n+1, A033999(A003415(#))]`
-/

namespace A353237.P5813853784524064689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A033999 (A003415 d).toNat

end

end A353237.P5813853784524064689

namespace A353237

/-- `∑{d}[n+1, A033999(A003415(#))]` -/
def P5813853784524064689.Spec : Prop :=
  ∀ n, P5813853784524064689.a n = A353237 (n + 1)

end A353237

/-!
# A353238: Perfect powers that are divisible by 3.

The programs for A353238, there is no canonical definition to state claims against.
-/

/-! ## A353238.P62663625241889131

`A390155(1+n)+1`
-/

namespace A353238.P62663625241889131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390155 (1 + n) + 1

end

end A353238.P62663625241889131

/-! ## A353238.P10531036127929064938

`A001597(eq[0, A001597(n+1)%3]+1)`
-/

namespace A353238.P10531036127929064938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001597 (n + 1)) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A353238.P10531036127929064938

/-! ## A353238.P18237471975606643446

`∩[9*n, A001597(n+2)]`
-/

namespace A353238.P18237471975606643446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A353238.P18237471975606643446

/-! ## A353238.P7712609513397136979

`filter[A001597(n+1), A366289(#)]`
-/

namespace A353238.P7712609513397136979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A366289 (f1 j).toNat = 1) n)

end

end A353238.P7712609513397136979

/-! ## A353238.P508422521243662028

`filter[A377702(1+n), A366289(#)]`
-/

namespace A353238.P508422521243662028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377702 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A366289 (f1 j).toNat = 1) n)

end

end A353238.P508422521243662028

/-! ## A353238.P865443020130519073

`filter[A396856(n+1), A366289(#)]`
-/

namespace A353238.P865443020130519073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A366289 (f1 j).toNat = 1) n)

end

end A353238.P865443020130519073

/-! ## A353238.P13847902790315717213

`∩[A001597(n+1), A008591(n)]`
-/

namespace A353238.P13847902790315717213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008591 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A353238.P13847902790315717213

/-! ## A353238.P2617762983762657890

`∩[A008591(n), A377702(n+1)]`
-/

namespace A353238.P2617762983762657890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008591 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377702 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A353238.P2617762983762657890

/-! ## A353238.P4143031120491403439

`∩[A396856(n+1), A008591(n)]`
-/

namespace A353238.P4143031120491403439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008591 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A353238.P4143031120491403439

/-! ## A353238.P11549092432086155143

`∩[abs(A157985(n+1)), A008591(n)]`
-/

namespace A353238.P11549092432086155143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A157985 (n + 1)|

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008591 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A353238.P11549092432086155143

/-! ## A353238.P15684641199289798876

`∩[A216765(n+1)-1, A008591(n)]`
-/

namespace A353238.P15684641199289798876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216765 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008591 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A353238.P15684641199289798876

/-! ## A353238.P18318830490931492802

`∩[A008591(n), A053289(n)+a(n-1)]` with `a(0)=1`
-/

namespace A353238.P18318830490931492802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008591 n

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A053289 n + f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A353238.P18318830490931492802

/-! ## A353238.P17994967385621781921

`∩[A008591(n), ∪[(n+1)², A070265(n+1)]]`
-/

namespace A353238.P17994967385621781921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008591 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070265 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f3 j = x) ∨ ∃ j, f4 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A353238.P17994967385621781921

/-! ## A353238.P14289235417905109718

`∩[A008591(n), ∪[(n+1)², A076467(n+1)]]`
-/

namespace A353238.P14289235417905109718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008591 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076467 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f3 j = x) ∨ ∃ j, f4 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A353238.P14289235417905109718

/-!
# A353240: a(0) = 1; for n > 0, a(n) = A109812(n) + A109812(n+1).

The programs for A353240, there is no canonical definition to state claims against.
-/

/-! ## A353240.P11144319917956486948

`xor(a(n-1), A352577(n-1))` with `a(0)=1`
-/

namespace A353240.P11144319917956486948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (a (n - 1)) (A352577 (n - 1))

end

end A353240.P11144319917956486948

/-! ## A353240.P15338194727203540661

`or(A109812(n+1), A109812(A028310(n)))`
-/

namespace A353240.P15338194727203540661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A109812 (n + 1)) (A109812 (A028310 n).toNat)

end

end A353240.P15338194727203540661

/-! ## A353240.P7218753485870664439

`or(A109812(n+1), A109812(A000007(n)+n))`
-/

namespace A353240.P7218753485870664439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A109812 (n + 1)) (A109812 (A000007 n + (n : ℤ)).toNat)

end

end A353240.P7218753485870664439

/-! ## A353240.P7500605295661045004

`xor(A305369(2*n+1), A305369(2*(n+1)))/2`
-/

namespace A353240.P7500605295661045004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.xor (A305369 (2 * n + 1)) (A305369 (2 * (n + 1))) : ℚ) / 2

end

end A353240.P7500605295661045004

/-! ## A353240.P10698674822582675515

`or(A109812(A065033(2*n)), A109812(n+1))`
-/

namespace A353240.P10698674822582675515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A109812 (A065033 (2 * n)).toNat) (A109812 (n + 1))

end

end A353240.P10698674822582675515

/-! ## A353240.P16008592870684400188

`A006370(xor(A305369(2*n+1), A305369(2*(n+1))))`
-/

namespace A353240.P16008592870684400188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (Int.xor (A305369 (2 * n + 1)) (A305369 (2 * (n + 1)))).toNat

end

end A353240.P16008592870684400188

/-!
# A353241: a(0) = 1; for n > 0, a(n) = binary length of (A109812(n) + A109812(n+1)).

The programs for A353241, there is no canonical definition to state claims against.
-/

/-! ## A353241.P15304362250395969897

`floor(log2(A353240(n)))+1`
-/

namespace A353241.P15304362250395969897
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A353240 n).toNat + 1

end

end A353241.P15304362250395969897

/-! ## A353241.P257193077880076428

`A291769(floor(log2(A353240(n))))`
-/

namespace A353241.P257193077880076428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291769 (Nat.log 2 (A353240 n).toNat)

end

end A353241.P257193077880076428

/-! ## A353241.P7377678019630305083

`A028310(ceil(log2(A353240(n))))`
-/

namespace A353241.P7377678019630305083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 ⌈Real.logb 2 (A353240 n : ℝ)⌉.toNat

end

end A353241.P7377678019630305083

/-! ## A353241.P12281961031616240051

`A070939(A353240(n))`
-/

namespace A353241.P12281961031616240051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A353240 n).toNat

end

end A353241.P12281961031616240051

/-! ## A353241.P15630289028982687233

`A029837(A353240(n)+1)`
-/

namespace A353241.P15630289028982687233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A353240 n + 1).toNat

end

end A353241.P15630289028982687233

/-! ## A353241.P4230749868233407876

`or(A000007(n), A029837(A353240(n)))`
-/

namespace A353241.P4230749868233407876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000007 n) (A029837 (A353240 n).toNat)

end

end A353241.P4230749868233407876

/-! ## A353241.P15248166812834106378

`A000523(2*A353240(n))`
-/

namespace A353241.P15248166812834106378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (2 * A353240 n).toNat

end

end A353241.P15248166812834106378

/-!
# A353243: Indices of records of A070266.

The programs for A353243, there is no canonical definition to state claims against.
-/

/-! ## A353243.P11526283897957251792

`A367682(A336031(n))+A192116(n+1)`
-/

namespace A353243.P11526283897957251792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367682 (A336031 n).toNat + A192116 (n + 1)

end

end A353243.P11526283897957251792

/-!
# A353244: Record values of A070266.

The programs for A353244, there is no canonical definition to state claims against.
-/

/-! ## A353244.P9203412841873072739

`A070266(A353243(n+1))`
-/

namespace A353244.P9203412841873072739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070266 (A353243 (n + 1)).toNat

end

end A353244.P9203412841873072739

/-! ## A353244.P4306357960817421741

`record[A070266(n+1)]`
-/

namespace A353244.P4306357960817421741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070266 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A353244.P4306357960817421741

/-! ## A353244.P17609483396305615545

`record[A100398(n+1)]`
-/

namespace A353244.P17609483396305615545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100398 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A353244.P17609483396305615545

/-!
# A353245: a(n) = A353989(n) AND A353989(n+1), where AND is the binary AND operator.

The programs for A353245, there is no canonical definition to state claims against.
-/

/-! ## A353245.P12530723191217480138

`and(A353989(n+1), A353989(n+2))`
-/

namespace A353245.P12530723191217480138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A353989 (n + 1)) (A353989 (n + 2))

end

end A353245.P12530723191217480138

/-!
# A353246: Integer part of e[n]e, where [n] indicates hyper-n and e = 2.718281828... (using H. Kneser's proposal for n > 3).

The programs for A353246, there is no canonical definition to state claims against.
-/

/-! ## A353246.P9511823357239737124

`or(a(3%n)+n, A034797(n))` with `a(0)=4`
-/

namespace A353246.P9511823357239737124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  Int.lor (a (3 % n) + (n : ℤ)) (A034797 n)

end

end A353246.P9511823357239737124

/-!
# A353247: Orders of the finite groups Aut(GL_2(K)) when K is a finite field with q = A246655(n) elements.

The programs for A353247, there is no canonical definition to state claims against.
-/

/-! ## A353247.P15989644892573604683

`A161831(A000124(n))*A329119(n+1)`
-/

namespace A353247.P15989644892573604683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161831 (A000124 n).toNat * A329119 (n + 1)

end

end A353247.P15989644892573604683

/-!
# A353249: Primes that are the sum of the cubes of four primes, not necessarily distinct.

The programs for A353249, there is no canonical definition to state claims against.
-/

/-! ## A353249.P16279773399896941154

`p?[A346917(n+1)]`
-/

namespace A353249.P16279773399896941154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346917 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A353249.P16279773399896941154

/-! ## A353249.P10024822857015466678

`p?[A258865(n+1)+8]`
-/

namespace A353249.P10024822857015466678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258865 (n + 1) + 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A353249.P10024822857015466678

/-! ## A353249.P8843370832771885205

`p?[record[A346917(A291769(n))]]`
-/

namespace A353249.P8843370832771885205
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346917 (A291769 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A353249.P8843370832771885205

/-! ## A353249.P9982423501138922201

`p?[record[A346917(A324346(n))]]`
-/

namespace A353249.P9982423501138922201
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346917 (A324346 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A353249.P9982423501138922201

/-! ## A353249.P4704166101182684163

`record[A020639(A346917(n+4))]`
-/

namespace A353249.P4704166101182684163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A346917 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A353249.P4704166101182684163

/-!
# A353250: a(0) = 1, a(n) = harmonic_mean(a(n-1), n), where harmonic_mean(p, q) = 2/(1/p + 1/q); numerators.

The programs for A353250, there is no canonical definition to state claims against.
-/

/-! ## A353250.P16260489615031920062

`lcm(n, a(n-1))*A005811(2^(n-1))` with `a(0)=1`
-/

namespace A353250.P16260489615031920062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lcm (n : ℤ) (a (n - 1)) : ℤ) * A005811 (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ))).toNat

end

end A353250.P16260489615031920062

/-! ## A353250.P17609338942303071446

`A191778(A320111(2^n))`
-/

namespace A353250.P17609338942303071446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191778 (A320111 (2 ^ n)).toNat

end

end A353250.P17609338942303071446

/-! ## A353250.P10669205960714131200

`lcm(A003418(n), A257088(floor(2^(n-1))))`
-/

namespace A353250.P10669205960714131200
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A003418 n) (A257088 ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋.toNat)

end

end A353250.P10669205960714131200

/-! ## A353250.P17965353147761361256

`lcm(n, a(n-1))*A000034(A088652(n+1))` with `a(0)=1`
-/

namespace A353250.P17965353147761361256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lcm (n : ℤ) (a (n - 1)) : ℤ) * A000034 (A088652 (n + 1)).toNat

end

end A353250.P17965353147761361256

/-! ## A353250.P11981729613206681241

`lcm(A003418(n), A064549(A011782(n)))`
-/

namespace A353250.P11981729613206681241
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A003418 n) (A064549 (A011782 n).toNat)

end

end A353250.P11981729613206681241

/-!
# A353251: a(0) = 1, a(n) = harmonic_mean(a(n-1), n), where harmonic_mean(p, q) = 2/(1/p + 1/q); denominators.

The programs for A353251, there is no canonical definition to state claims against.
-/

/-! ## A353251.P6014054917260947356

`A276104(A036882(n))`
-/

namespace A353251.P6014054917260947356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276104 (A036882 n).toNat

end

end A353251.P6014054917260947356

/-! ## A353251.P17293899872273956901

`A056239(A235372(n)+1)`
-/

namespace A353251.P17293899872273956901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A235372 n + 1).toNat

end

end A353251.P17293899872273956901

/-!
# A353255: Expansion of Sum_{k>=0} x^k * Product_{j=0..k-1} (2 * j + x).

The programs for A353255, there is no canonical definition to state claims against.
-/

/-! ## A353255.P9053152439540628816

`A008618(A150160(n)+A007840(n))`
-/

namespace A353255.P9053152439540628816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 (A150160 n + A007840 n).toNat

end

end A353255.P9053152439540628816

/-! ## A353255.P12442747681870439100

`A008616(A176408(n)+A041033(n))`
-/

namespace A353255.P12442747681870439100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A176408 n + A041033 n).toNat

end

end A353255.P12442747681870439100

/-! ## A353255.P5534264465457357387

`A103221(A326351(n))+A008647(n)`
-/

namespace A353255.P5534264465457357387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (A326351 n).toNat + A008647 n

end

end A353255.P5534264465457357387

/-!
# A353256: Expansion of Sum_{k>=0} x^k * Product_{j=0..k-1} (3 * j + x).

The programs for A353256, there is no canonical definition to state claims against.
-/

/-! ## A353256.P538606017252652492

`A353829(abs(A353258(n)))`
-/

namespace A353256.P538606017252652492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353829 |A353258 n|.toNat

end

end A353256.P538606017252652492

/-!
# A353258: Expansion of Sum_{k>=0} x^k * Product_{j=0..k-1} (3 * j - x).

The programs for A353258, there is no canonical definition to state claims against.
-/

/-! ## A353258.P3353214233396382720

`n!-∑[∑[ceil(A350680(n)/3)]-1]`
-/

namespace A353258.P3353214233396382720
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A350680 n : ℚ) / 3⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353258.P3353214233396382720

/-! ## A353258.P5894954316157959881

`round(cosh(log(acot(n))))-A329144(2^n+n²)`
-/

namespace A353258.P5894954316157959881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cosh (Real.log (SequenceMachineLib.acot (n : ℝ)))) - A329144 (2 ^ n + n ^ 2)

end

end A353258.P5894954316157959881

/-!
# A353259: Solution to Snake Numbers Problems for Snakes from 1 to n for an n X n square grid (see Comments).

The programs for A353259, there is no canonical definition to state claims against.
-/

/-! ## A353259.P11961123591865021518

`n*(2/gcd(n, a(n-1))+n)+1` with `a(0)=1`
-/

namespace A353259.P11961123591865021518
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℚ) * (2 / (Int.gcd (n : ℤ) (SequenceMachineLib.roundAway (a (n - 1))) : ℚ) + (n : ℚ)) + 1

end

end A353259.P11961123591865021518

/-! ## A353259.P4077350673669428582

`∑[1+2*A019425(n)]`
-/

namespace A353259.P4077350673669428582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A019425 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353259.P4077350673669428582

/-! ## A353259.P619767574314085752

`2*A266663(n)-(n+1)`
-/

namespace A353259.P619767574314085752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A266663 n - (n + 1 : ℤ)

end

end A353259.P619767574314085752

/-! ## A353259.P5523775287328601132

`A080335(n)-gcd(n%2, comp[2*n+3])`
-/

namespace A353259.P5523775287328601132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080335 n - (Nat.gcd (n % 2) (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℤ)

end

end A353259.P5523775287328601132

/-! ## A353259.P4270200484611584567

`∪[A157615(2*n+3), floor(2/acot(n))²]`
-/

namespace A353259.P4270200484611584567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157615 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / SequenceMachineLib.acot (n : ℝ)⌋ ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A353259.P4270200484611584567

/-!
# A353262: Expansion of Sum_{k>=0} x^(2*k)/Product_{j=1..k} (1 - 3 * j * x).

The programs for A353262, there is no canonical definition to state claims against.
-/

/-! ## A353262.P16416947376358722395

`A070000(A150866(n))`
-/

namespace A353262.P16416947376358722395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070000 (A150866 n).toNat

end

end A353262.P16416947376358722395

/-! ## A353262.P13352106867053100816

`A165190(n*A149907(n))`
-/

namespace A353262.P13352106867053100816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165190 ((n : ℤ) * A149907 n).toNat

end

end A353262.P13352106867053100816

/-!
# A353265: Partial sums of A208981.

The programs for A353265, there is no canonical definition to state claims against.
-/

/-! ## A353265.P227360433929917194

`∑[A208981(1+n)]`
-/

namespace A353265.P227360433929917194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208981 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353265.P227360433929917194

/-! ## A353265.P17369826655071966192

`A208981(n+1)+a(n-1)` with `a(0)=0`
-/

namespace A353265.P17369826655071966192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A208981 (n + 1) + a (n - 1)

end

end A353265.P17369826655071966192

/-! ## A353265.P10577486206410150106

`∑[A006577(n+1)-A135282(n+1)]`
-/

namespace A353265.P10577486206410150106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (n + 1) - A135282 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353265.P10577486206410150106

/-! ## A353265.P11154362898310264571

`A058633(1+n)-∑[A135282(n+1)]`
-/

namespace A353265.P11154362898310264571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135282 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058633 (1 + n) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353265.P11154362898310264571

/-! ## A353265.P14602513500963492547

`∑[A008908(n+1)-A226123(n+1)]`
-/

namespace A353265.P14602513500963492547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008908 (n + 1) - A226123 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353265.P14602513500963492547

/-! ## A353265.P18391640686001062906

`∑[A008908(n+1)-(A135282(n+1)+1)]`
-/

namespace A353265.P18391640686001062906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008908 (n + 1) - (A135282 (n + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353265.P18391640686001062906

/-! ## A353265.P13422727791160700563

`∑[A006577(n+1)+1-A226123(n+1)]`
-/

namespace A353265.P13422727791160700563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (n + 1) + (1 - A226123 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353265.P13422727791160700563

/-! ## A353265.P11271428905890075280

`∑[A023443(A008908(n+1)-A135282(n+1))]`
-/

namespace A353265.P11271428905890075280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A008908 (n + 1) - A135282 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353265.P11271428905890075280

/-! ## A353265.P12475848738978132969

`∑[A139399(n+1)+A130130(n)-A135282(n+1)]`
-/

namespace A353265.P12475848738978132969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139399 (n + 1) + (A130130 n - A135282 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353265.P12475848738978132969

/-! ## A353265.P2041457652312366158

`∑[A076228(n+1)+A222597(n+1)-A135282(n+1)]`
-/

namespace A353265.P2041457652312366158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076228 (n + 1) + (A222597 (n + 1) - A135282 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353265.P2041457652312366158

/-! ## A353265.P13090144763968632484

`∑[A220421(n+1)+A222641(n+1)-A135282(n+1)]`
-/

namespace A353265.P13090144763968632484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220421 (n + 1) + (A222641 (n + 1) - A135282 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353265.P13090144763968632484

/-! ## A353265.P16075800620526174316

`∑[A139399(n+1)+A158799(n)-1-A135282(n+1)]`
-/

namespace A353265.P16075800620526174316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139399 (n + 1) + (A158799 n - 1) - A135282 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353265.P16075800620526174316

/-! ## A353265.P9448421214563343503

`∑[A006666(n+1)+A078719(n+1)-1-A135282(n+1)]`
-/

namespace A353265.P9448421214563343503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006666 (n + 1) + (A078719 (n + 1) - 1) - A135282 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353265.P9448421214563343503

/-! ## A353265.P16497831209057744812

`∑[A076228(n+1)+A213204(n+1)-1-A135282(n+1)]`
-/

namespace A353265.P16497831209057744812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076228 (n + 1) + (A213204 (n + 1) - 1) - A135282 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353265.P16497831209057744812

/-! ## A353265.P602355600745331638

`∑[A087225(n+1)+A222641(n+1)-1-A135282(n+1)]`
-/

namespace A353265.P602355600745331638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087225 (n + 1) + (A222641 (n + 1) - 1) - A135282 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353265.P602355600745331638

/-! ## A353265.P16302937938364602898

`∑[A006667(n+1)+A064433(n+2)-1-A135282(n+1)]`
-/

namespace A353265.P16302937938364602898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006667 (n + 1) + (A064433 (n + 2) - 1) - A135282 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A353265.P16302937938364602898

/-!
# A353266: Inverse to A352809.

The programs for A353266, there is no canonical definition to state claims against.
-/

/-! ## A353266.P5768744100194619246

`fo[A352809(n+1)]+1`
-/

namespace A353266.P5768744100194619246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352809 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A353266.P5768744100194619246

/-!
# A353267: The least number with the same prime factorization pattern (A348717) as A332449(n) = A005940(1+(3*A156552(n))).

The programs for A353267, the canonical program `A353267.P16273478473277384308` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353267 has offset 1).

The definition of A353267 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A348717, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A353267.P16273478473277384308

`A332449(A348717(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A353267

/-- `A332449(A348717(n+1))` -/
def P16273478473277384308.Spec : Prop :=
  ∀ n, P16273478473277384308.a n = A353267 (n + 1)

theorem P16273478473277384308.correct : P16273478473277384308.Spec := by
  intro n
  simp only [A353267, Nat.add_sub_cancel]

end A353267

/-! ## A353267.P11681462130087231442

`A348717(A332449(n+1))`
-/

namespace A353267.P11681462130087231442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348717 (A332449 (n + 1)).toNat

end

end A353267.P11681462130087231442

namespace A353267

/-- `A348717(A332449(n+1))` -/
def P11681462130087231442.Spec : Prop :=
  ∀ n, P11681462130087231442.a n = A353267 (n + 1)

end A353267

/-! ## A353267.P2074105015217253057

`∑{d}[A348717(n+1), A347118(#)]`
-/

namespace A353267.P2074105015217253057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348717 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A347118 d

end

end A353267.P2074105015217253057

namespace A353267

/-- `∑{d}[A348717(n+1), A347118(#)]` -/
def P2074105015217253057.Spec : Prop :=
  ∀ n, P2074105015217253057.a n = A353267 (n + 1)

end A353267

/-! ## A353267.P8453304345480650395

`A348717(A353270(n+1))*A353272(A348717(n+1))`
-/

namespace A353267.P8453304345480650395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348717 (A353270 (n + 1)).toNat * A353272 (A348717 (n + 1)).toNat

end

end A353267.P8453304345480650395

namespace A353267

/-- `A348717(A353270(n+1))*A353272(A348717(n+1))` -/
def P8453304345480650395.Spec : Prop :=
  ∀ n, P8453304345480650395.a n = A353267 (n + 1)

end A353267

/-!
# A353268: The least number with the same prime factorization pattern (A348717) as A329603(n) = A005940(1+(1+(3*A156552(n)))).

The programs for A353268, the canonical program `A353268.P15225342160328756485` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353268 has offset 1).

The definition of A353268 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A348717, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A353268.P15225342160328756485

`A348717(A329603(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A353268

/-- `A348717(A329603(n+1))` -/
def P15225342160328756485.Spec : Prop :=
  ∀ n, P15225342160328756485.a n = A353268 (n + 1)

theorem P15225342160328756485.correct : P15225342160328756485.Spec := by
  intro n
  simp only [A353268, Nat.add_sub_cancel]

end A353268

/-! ## A353268.P12295236664645240429

`A352892(2*A003961(1+n))`
-/

namespace A353268.P12295236664645240429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352892 (2 * A003961 (1 + n)).toNat

end

end A353268.P12295236664645240429

namespace A353268

/-- `A352892(2*A003961(1+n))` -/
def P12295236664645240429.Spec : Prop :=
  ∀ n, P12295236664645240429.a n = A353268 (n + 1)

end A353268

/-! ## A353268.P785424511224349567

`2*A064989(A332449(n+1))`
-/

namespace A353268.P785424511224349567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A064989 (A332449 (n + 1)).toNat

end

end A353268.P785424511224349567

namespace A353268

/-- `2*A064989(A332449(n+1))` -/
def P785424511224349567.Spec : Prop :=
  ∀ n, P785424511224349567.a n = A353268 (n + 1)

end A353268

/-!
# A353269: a(n) = 1 if A156552(n) is a multiple of 3, otherwise 0.

The programs for A353269, the canonical program `A353269.P15395321201713666301` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353269 has offset 1).

The definition of A353269 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A353269.P8231305401889584042

`A353350(A332462(n+1))`
-/

namespace A353269.P8231305401889584042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353350 (A332462 (n + 1)).toNat

end

end A353269.P8231305401889584042

namespace A353269

/-- `A353350(A332462(n+1))` -/
def P8231305401889584042.Spec : Prop :=
  ∀ n, P8231305401889584042.a n = A353269 (n + 1)

end A353269

/-! ## A353269.P2067896810146106406

`A353350(A332461(n+1))`
-/

namespace A353269.P2067896810146106406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353350 (A332461 (n + 1)).toNat

end

end A353269.P2067896810146106406

namespace A353269

/-- `A353350(A332461(n+1))` -/
def P2067896810146106406.Spec : Prop :=
  ∀ n, P2067896810146106406.a n = A353269 (n + 1)

end A353269

/-! ## A353269.P7775467891052780250

`A353307(2*(1+n))`
-/

namespace A353269.P7775467891052780250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353307 (2 * (1 + n))

end

end A353269.P7775467891052780250

namespace A353269

/-- `A353307(2*(1+n))` -/
def P7775467891052780250.Spec : Prop :=
  ∀ n, P7775467891052780250.a n = A353269 (n + 1)

end A353269

/-! ## A353269.P1777166819139286282

`Δ[fp[A329609(n+1)]]`
-/

namespace A353269.P1777166819139286282
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329609 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A353269.P1777166819139286282

namespace A353269

/-- `Δ[fp[A329609(n+1)]]` -/
def P1777166819139286282.Spec : Prop :=
  ∀ n, P1777166819139286282.a n = A353269 (n + 1)

end A353269

/-! ## A353269.P15395321201713666301

`1-abs(A332814(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A353269

/-- `1-abs(A332814(n+1))` -/
def P15395321201713666301.Spec : Prop :=
  ∀ n, P15395321201713666301.a n = A353269 (n + 1)

theorem P15395321201713666301.correct : P15395321201713666301.Spec := by
  intro n
  simp only [A353269, Nat.add_sub_cancel]

end A353269

/-! ## A353269.P17326294672402270906

`gcd(2, A323902(n+1))-1`
-/

namespace A353269.P17326294672402270906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A323902 (n + 1)) : ℤ) - 1

end

end A353269.P17326294672402270906

namespace A353269

/-- `gcd(2, A323902(n+1))-1` -/
def P17326294672402270906.Spec : Prop :=
  ∀ n, P17326294672402270906.a n = A353269 (n + 1)

end A353269

/-! ## A353269.P3506539907687261546

`and(1, A329903(2*(n+1)))`
-/

namespace A353269.P3506539907687261546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A329903 (2 * (n + 1)))

end

end A353269.P3506539907687261546

namespace A353269

/-- `and(1, A329903(2*(n+1)))` -/
def P3506539907687261546.Spec : Prop :=
  ∀ n, P3506539907687261546.a n = A353269 (n + 1)

end A353269

/-! ## A353269.P4226057053921827855

`ceil(A332814(2*(n+1))/2)`
-/

namespace A353269.P4226057053921827855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A332814 (2 * (n + 1)) : ℚ) / 2⌉

end

end A353269.P4226057053921827855

namespace A353269

/-- `ceil(A332814(2*(n+1))/2)` -/
def P4226057053921827855.Spec : Prop :=
  ∀ n, P4226057053921827855.a n = A353269 (n + 1)

end A353269

/-! ## A353269.P9359662289627335367

`A059841(A323902(n+1))`
-/

namespace A353269.P9359662289627335367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A323902 (n + 1)).toNat

end

end A353269.P9359662289627335367

namespace A353269

/-- `A059841(A323902(n+1))` -/
def P9359662289627335367.Spec : Prop :=
  ∀ n, P9359662289627335367.a n = A353269 (n + 1)

end A353269

/-! ## A353269.P15261971985704914640

`A353419(n+1)-A353418(n+1)`
-/

namespace A353269.P15261971985704914640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353419 (n + 1) - A353418 (n + 1)

end

end A353269.P15261971985704914640

namespace A353269

/-- `A353419(n+1)-A353418(n+1)` -/
def P15261971985704914640.Spec : Prop :=
  ∀ n, P15261971985704914640.a n = A353269 (n + 1)

end A353269

/-! ## A353269.P10017536025136516217

`∑{d}[n+1, A008683(#)*A353362((n+1)/#)]`
-/

namespace A353269.P10017536025136516217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A353362 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A353269.P10017536025136516217

namespace A353269

/-- `∑{d}[n+1, A008683(#)*A353362((n+1)/#)]` -/
def P10017536025136516217.Spec : Prop :=
  ∀ n, P10017536025136516217.a n = A353269 (n + 1)

end A353269

/-! ## A353269.P11554237077313552625

`∑{d}[n+1, A353350(#)*A353421((n+1)/#)]`
-/

namespace A353269.P11554237077313552625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A353350 d * A353421 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A353269.P11554237077313552625

namespace A353269

/-- `∑{d}[n+1, A353350(#)*A353421((n+1)/#)]` -/
def P11554237077313552625.Spec : Prop :=
  ∀ n, P11554237077313552625.a n = A353269 (n + 1)

end A353269

/-! ## A353269.P16690722000445784805

`A010052((n+1)*A329903(n+1))`
-/

namespace A353269.P16690722000445784805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 ((n + 1 : ℤ) * A329903 (n + 1)).toNat

end

end A353269.P16690722000445784805

namespace A353269

/-- `A010052((n+1)*A329903(n+1))` -/
def P16690722000445784805.Spec : Prop :=
  ∀ n, P16690722000445784805.a n = A353269 (n + 1)

end A353269

/-! ## A353269.P13824808462190148715

`A000035(A332814(n+1)+2*n+1)`
-/

namespace A353269.P13824808462190148715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A332814 (n + 1) + (2 * n + 1 : ℤ)).toNat

end

end A353269.P13824808462190148715

namespace A353269

/-- `A000035(A332814(n+1)+2*n+1)` -/
def P13824808462190148715.Spec : Prop :=
  ∀ n, P13824808462190148715.a n = A353269 (n + 1)

end A353269

/-! ## A353269.P9892135466374134586

`A353350(A332460(n+1))`
-/

namespace A353269.P9892135466374134586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353350 (A332460 (n + 1)).toNat

end

end A353269.P9892135466374134586

namespace A353269

/-- `A353350(A332460(n+1))` -/
def P9892135466374134586.Spec : Prop :=
  ∀ n, P9892135466374134586.a n = A353269 (n + 1)

end A353269

/-! ## A353269.P14140304318105972860

`A353350(A332451(n+1))`
-/

namespace A353269.P14140304318105972860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353350 (A332451 (n + 1)).toNat

end

end A353269.P14140304318105972860

namespace A353269

/-- `A353350(A332451(n+1))` -/
def P14140304318105972860.Spec : Prop :=
  ∀ n, P14140304318105972860.a n = A353269 (n + 1)

end A353269

/-! ## A353269.P8746665915845806813

`A353328(A000040(A353362((n+1)²)))`
-/

namespace A353269.P8746665915845806813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353328 (A000040 (A353362 ((n + 1) ^ 2)).toNat).toNat

end

end A353269.P8746665915845806813

namespace A353269

/-- `A353328(A000040(A353362((n+1)²)))` -/
def P8746665915845806813.Spec : Prop :=
  ∀ n, P8746665915845806813.a n = A353269 (n + 1)

end A353269

/-!
# A353270: a(n) = gcd(n, A332449(n)), where A332449(n) = A005940(1+(3*A156552(n))).

The programs for A353270, the canonical program `A353270.P15146311020099164443` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353270 has offset 1).

The definition of A353270 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A353270.P10987625963973554000

`(n+1)/A353271(n+1)`
-/

namespace A353270.P10987625963973554000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A353271 (n + 1) : ℚ)

end

end A353270.P10987625963973554000

namespace A353270

/-- `(n+1)/A353271(n+1)` -/
def P10987625963973554000.Spec : Prop :=
  ∀ n, P10987625963973554000.a n = (A353270 (n + 1) : ℚ)

end A353270

/-! ## A353270.P15146311020099164443

`gcd(n+1, A332449(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A353270

/-- `gcd(n+1, A332449(n+1))` -/
def P15146311020099164443.Spec : Prop :=
  ∀ n, (P15146311020099164443.a n : ℤ) = A353270 (n + 1)

theorem P15146311020099164443.correct : P15146311020099164443.Spec := by
  intro n
  simp only [A353270, Nat.add_sub_cancel]

end A353270

/-! ## A353270.P16334581797022843971

`A332449(n+1)/A353272(n+1)`
-/

namespace A353270.P16334581797022843971
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332449 (n + 1) : ℚ) / (A353272 (n + 1) : ℚ)

end

end A353270.P16334581797022843971

namespace A353270

/-- `A332449(n+1)/A353272(n+1)` -/
def P16334581797022843971.Spec : Prop :=
  ∀ n, P16334581797022843971.a n = (A353270 (n + 1) : ℚ)

end A353270

/-! ## A353270.P580792750883430663

`gcd(n+1, A005940(1+3*A156552(n+1)))`
-/

namespace A353270.P580792750883430663
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A005940 (1 + 3 * A156552 (n + 1)).toNat)

end

end A353270.P580792750883430663

namespace A353270

/-- `gcd(n+1, A005940(1+3*A156552(n+1)))` -/
def P580792750883430663.Spec : Prop :=
  ∀ n, (P580792750883430663.a n : ℤ) = A353270 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P580792750883430663.correct : P580792750883430663.Spec := by
  sequence_tactic Tactics.offset_window_closers [A353270] [A353270.P580792750883430663.a, A353270.P15146311020099164443.a] []

end A353270

/-! ## A353270.P4555980352531081780

`A332449(n+1)/(A353273(n+1)+n+1)`
-/

namespace A353270.P4555980352531081780
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332449 (n + 1) : ℚ) / (A353273 (n + 1) + (n + 1 : ℤ) : ℚ)

end

end A353270.P4555980352531081780

namespace A353270

/-- `A332449(n+1)/(A353273(n+1)+n+1)` -/
def P4555980352531081780.Spec : Prop :=
  ∀ n, P4555980352531081780.a n = (A353270 (n + 1) : ℚ)

end A353270

/-! ## A353270.P13814208494897545820

`gcd(A329603(A003961(n+1))/2, A131738(n))`
-/

namespace A353270.P13814208494897545820
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((A329603 (A003961 (n + 1)).toNat : ℚ) / 2)) (A131738 n)

end

end A353270.P13814208494897545820

namespace A353270

/-- `gcd(A329603(A003961(n+1))/2, A131738(n))` -/
def P13814208494897545820.Spec : Prop :=
  ∀ n, (P13814208494897545820.a n : ℤ) = A353270 (n + 1)

end A353270

/-! ## A353270.P15221385240527678415

`A234575(A353271(n+1)+A000217(n))`
-/

namespace A353270.P15221385240527678415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234575 (A353271 (n + 1) + A000217 n).toNat

end

end A353270.P15221385240527678415

namespace A353270

/-- `A234575(A353271(n+1)+A000217(n))` -/
def P15221385240527678415.Spec : Prop :=
  ∀ n, P15221385240527678415.a n = A353270 (n + 1)

end A353270

/-! ## A353270.P16546768562782992703

`A126988(A353271(n+1)+∑[n])`
-/

namespace A353270.P16546768562782992703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126988 (A353271 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A353270.P16546768562782992703

namespace A353270

/-- `A126988(A353271(n+1)+∑[n])` -/
def P16546768562782992703.Spec : Prop :=
  ∀ n, P16546768562782992703.a n = A353270 (n + 1)

end A353270

/-!
# A353271: a(n) = n / gcd(n, A332449(n)), where A332449(n) = A005940(1+(3*A156552(n))).

The programs for A353271, the canonical program `A353271.P11596657803432709231` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353271 has offset 1).

The definition of A353271 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A353271.P11596657803432709231

`(n+1)/A353270(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A353271

/-- `(n+1)/A353270(n+1)` -/
def P11596657803432709231.Spec : Prop :=
  ∀ n, P11596657803432709231.a n = (A353271 (n + 1) : ℚ)

end A353271

/-! ## A353271.P3182979338818826281

`(n+1)/gcd(n+1, A332449(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A353271.P3182979338818826281
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (A332449 (n + 1)) : ℚ)

end

end A353271.P3182979338818826281

namespace A353271

/-- `(n+1)/gcd(n+1, A332449(n+1))` -/
def P3182979338818826281.Spec : Prop :=
  ∀ n, P3182979338818826281.a n = (A353271 (n + 1) : ℚ)

end A353271

/-! ## A353271.P2346640100067938414

`(n+1)/gcd(n+1, A005940(1+3*A156552(n+1)))`
-/

namespace A353271.P2346640100067938414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (A005940 (1 + 3 * A156552 (n + 1)).toNat) : ℚ)

end

end A353271.P2346640100067938414

namespace A353271

/-- `(n+1)/gcd(n+1, A005940(1+3*A156552(n+1)))` -/
def P2346640100067938414.Spec : Prop :=
  ∀ n, P2346640100067938414.a n = (A353271 (n + 1) : ℚ)

end A353271

/-! ## A353271.P3522568751425429994

`(n+1)/A332449(n+1)*A353272(n+1)`
-/

namespace A353271.P3522568751425429994
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A332449 (n + 1) : ℚ) * (A353272 (n + 1) : ℚ)

end

end A353271.P3522568751425429994

namespace A353271

/-- `(n+1)/A332449(n+1)*A353272(n+1)` -/
def P3522568751425429994.Spec : Prop :=
  ∀ n, P3522568751425429994.a n = (A353271 (n + 1) : ℚ)

end A353271

/-! ## A353271.P13828008680769165592

`lcm(A332449(n+1), A353275(n+1))/A332449(n+1)`
-/

namespace A353271.P13828008680769165592
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A332449 (n + 1)) (A353275 (n + 1)) : ℚ) / (A332449 (n + 1) : ℚ)

end

end A353271.P13828008680769165592

namespace A353271

/-- `lcm(A332449(n+1), A353275(n+1))/A332449(n+1)` -/
def P13828008680769165592.Spec : Prop :=
  ∀ n, P13828008680769165592.a n = (A353271 (n + 1) : ℚ)

end A353271

/-! ## A353271.P6102439915270505411

`A032742(n+1)/A032742(A332449(n+1)/A353272(n+1))`
-/

namespace A353271.P6102439915270505411
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032742 (n + 1) : ℚ) / (A032742 (SequenceMachineLib.roundAway ((A332449 (n + 1) : ℚ) / (A353272 (n + 1) : ℚ))).toNat : ℚ)

end

end A353271.P6102439915270505411

namespace A353271

/-- `A032742(n+1)/A032742(A332449(n+1)/A353272(n+1))` -/
def P6102439915270505411.Spec : Prop :=
  ∀ n, P6102439915270505411.a n = (A353271 (n + 1) : ℚ)

end A353271

/-! ## A353271.P3169144156999659241

`A234575(A353270(n+1)+A000217(n))`
-/

namespace A353271.P3169144156999659241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234575 (A353270 (n + 1) + A000217 n).toNat

end

end A353271.P3169144156999659241

namespace A353271

/-- `A234575(A353270(n+1)+A000217(n))` -/
def P3169144156999659241.Spec : Prop :=
  ∀ n, P3169144156999659241.a n = A353271 (n + 1)

end A353271

/-! ## A353271.P2570312334682205809

`A010766(A353270(n+1)+A000217(n))`
-/

namespace A353271.P2570312334682205809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010766 (A353270 (n + 1) + A000217 n).toNat

end

end A353271.P2570312334682205809

namespace A353271

/-- `A010766(A353270(n+1)+A000217(n))` -/
def P2570312334682205809.Spec : Prop :=
  ∀ n, P2570312334682205809.a n = A353271 (n + 1)

end A353271

/-! ## A353271.P5838352390540947856

`A054531(A353270(n+1)+A000217(n))`
-/

namespace A353271.P5838352390540947856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054531 (A353270 (n + 1) + A000217 n).toNat

end

end A353271.P5838352390540947856

namespace A353271

/-- `A054531(A353270(n+1)+A000217(n))` -/
def P5838352390540947856.Spec : Prop :=
  ∀ n, P5838352390540947856.a n = A353271 (n + 1)

end A353271

/-! ## A353271.P11739229455231855575

`A126988(A353270(n+1)+A000217(n))`
-/

namespace A353271.P11739229455231855575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126988 (A353270 (n + 1) + A000217 n).toNat

end

end A353271.P11739229455231855575

namespace A353271

/-- `A126988(A353270(n+1)+A000217(n))` -/
def P11739229455231855575.Spec : Prop :=
  ∀ n, P11739229455231855575.a n = A353271 (n + 1)

end A353271

/-!
# A353272: a(n) = A332449(n) / gcd(n, A332449(n)), where A332449(n) = A005940(1+(3*A156552(n))).

The programs for A353272, the canonical program `A353272.P8777434411549871101` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353272 has offset 1).

The definition of A353272 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A353272.P8777434411549871101

`A332449(n+1)/A353270(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A353272

/-- `A332449(n+1)/A353270(n+1)` -/
def P8777434411549871101.Spec : Prop :=
  ∀ n, P8777434411549871101.a n = (A353272 (n + 1) : ℚ)

end A353272

/-! ## A353272.P17578733107761393144

`A332449(n+1)/gcd(n+1, A332449(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A353272.P17578733107761393144
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332449 (n + 1) : ℚ) / (Int.gcd (n + 1 : ℤ) (A332449 (n + 1)) : ℚ)

end

end A353272.P17578733107761393144

namespace A353272

/-- `A332449(n+1)/gcd(n+1, A332449(n+1))` -/
def P17578733107761393144.Spec : Prop :=
  ∀ n, P17578733107761393144.a n = (A353272 (n + 1) : ℚ)

end A353272

/-! ## A353272.P18113027645313853552

`1+A353273(n+1)+n`
-/

namespace A353272.P18113027645313853552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A353273 (n + 1) + (n : ℤ)

end

end A353272.P18113027645313853552

namespace A353272

/-- `1+A353273(n+1)+n` -/
def P18113027645313853552.Spec : Prop :=
  ∀ n, P18113027645313853552.a n = A353272 (n + 1)

end A353272

/-! ## A353272.P1082134026066196323

`∑{d}[n+1, A347118(#)]/A353270(n+1)`
-/

namespace A353272.P1082134026066196323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), A347118 d : ℤ) : ℚ) / (A353270 (n + 1) : ℚ)

end

end A353272.P1082134026066196323

namespace A353272

/-- `∑{d}[n+1, A347118(#)]/A353270(n+1)` -/
def P1082134026066196323.Spec : Prop :=
  ∀ n, P1082134026066196323.a n = (A353272 (n + 1) : ℚ)

end A353272

/-! ## A353272.P12407281357285669859

`A347119(n+1)/A353270(n+1)*A347120(n+1)²`
-/

namespace A353272.P12407281357285669859
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A347119 (n + 1) : ℚ) / (A353270 (n + 1) : ℚ) * (A347120 (n + 1) ^ 2 : ℚ)

end

end A353272.P12407281357285669859

namespace A353272

/-- `A347119(n+1)/A353270(n+1)*A347120(n+1)²` -/
def P12407281357285669859.Spec : Prop :=
  ∀ n, P12407281357285669859.a n = (A353272 (n + 1) : ℚ)

end A353272

/-! ## A353272.P14840340089778255385

`A332449(n+1)/A234575(A353271(n+1)+A000217(n))`
-/

namespace A353272.P14840340089778255385
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332449 (n + 1) : ℚ) / (A234575 (A353271 (n + 1) + A000217 n).toNat : ℚ)

end

end A353272.P14840340089778255385

namespace A353272

/-- `A332449(n+1)/A234575(A353271(n+1)+A000217(n))` -/
def P14840340089778255385.Spec : Prop :=
  ∀ n, P14840340089778255385.a n = (A353272 (n + 1) : ℚ)

end A353272

/-! ## A353272.P6848631911873619545

`A332449(n+1)/A126988(A353271(n+1)+∑[n])`
-/

namespace A353272.P6848631911873619545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332449 (n + 1) : ℚ) / (A126988 (A353271 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat : ℚ)

end

end A353272.P6848631911873619545

namespace A353272

/-- `A332449(n+1)/A126988(A353271(n+1)+∑[n])` -/
def P6848631911873619545.Spec : Prop :=
  ∀ n, P6848631911873619545.a n = (A353272 (n + 1) : ℚ)

end A353272

/-!
# A353273: a(n) = (A332449(n) / gcd(n, A332449(n))) - n, where A332449(n) = A005940(1+(3*A156552(n))).

The programs for A353273, the canonical program `A353273.P16195094947117950201` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353273 has offset 1).

The definition of A353273 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A353273.P16195094947117950201

`A353272(n+1)-(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A353273

/-- `A353272(n+1)-(n+1)` -/
def P16195094947117950201.Spec : Prop :=
  ∀ n, P16195094947117950201.a n = A353273 (n + 1)

theorem P16195094947117950201.correct : P16195094947117950201.Spec := by
  intro n
  simp only [A353273, Nat.add_sub_cancel]

end A353273

/-! ## A353273.P7514270923732459400

`A332449(n+1)/gcd(n+1, A332449(n+1))-(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A353273.P7514270923732459400
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332449 (n + 1) : ℚ) / (Int.gcd (n + 1 : ℤ) (A332449 (n + 1)) : ℚ) - (n + 1 : ℚ)

end

end A353273.P7514270923732459400

namespace A353273

/-- `A332449(n+1)/gcd(n+1, A332449(n+1))-(n+1)` -/
def P7514270923732459400.Spec : Prop :=
  ∀ n, P7514270923732459400.a n = (A353273 (n + 1) : ℚ)

end A353273

/-! ## A353273.P7864274779173097944

`A332449(n+1)/A353270(n+1)-(n+1)`
-/

namespace A353273.P7864274779173097944
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332449 (n + 1) : ℚ) / (A353270 (n + 1) : ℚ) - (n + 1 : ℚ)

end

end A353273.P7864274779173097944

namespace A353273

/-- `A332449(n+1)/A353270(n+1)-(n+1)` -/
def P7864274779173097944.Spec : Prop :=
  ∀ n, P7864274779173097944.a n = (A353273 (n + 1) : ℚ)

end A353273

/-! ## A353273.P6399901506276381432

`xor(n, -1)+and(A000225(n+1), A353272(n+1))`
-/

namespace A353273.P6399901506276381432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-1) + Int.land (A000225 (n + 1)) (A353272 (n + 1))

end

end A353273.P6399901506276381432

namespace A353273

/-- `xor(n, -1)+and(A000225(n+1), A353272(n+1))` -/
def P6399901506276381432.Spec : Prop :=
  ∀ n, P6399901506276381432.a n = A353273 (n + 1)

end A353273

/-! ## A353273.P6144245571856083229

`A023443(A353272(n+1))-n`
-/

namespace A353273.P6144245571856083229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A353272 (n + 1)).toNat - (n : ℤ)

end

end A353273.P6144245571856083229

namespace A353273

/-- `A023443(A353272(n+1))-n` -/
def P6144245571856083229.Spec : Prop :=
  ∀ n, P6144245571856083229.a n = A353273 (n + 1)

end A353273

/-!
# A353274: a(n) = gcd(n, A353272(n)).

The programs for A353274, the canonical program `A353274.P5048788065602667421` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353274 has offset 1).

The definition of A353274 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A353274.P5048788065602667421

`gcd(n+1, A353272(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A353274

/-- `gcd(n+1, A353272(n+1))` -/
def P5048788065602667421.Spec : Prop :=
  ∀ n, (P5048788065602667421.a n : ℤ) = A353274 (n + 1)

theorem P5048788065602667421.correct : P5048788065602667421.Spec := by
  intro n
  simp only [A353274, Nat.add_sub_cancel]

end A353274

/-! ## A353274.P12185865317120841983

`gcd(n+1, A353273(n+1))`
-/

namespace A353274.P12185865317120841983
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A353273 (n + 1))

end

end A353274.P12185865317120841983

namespace A353274

/-- `gcd(n+1, A353273(n+1))` -/
def P12185865317120841983.Spec : Prop :=
  ∀ n, (P12185865317120841983.a n : ℤ) = A353274 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12185865317120841983.correct : P12185865317120841983.Spec := by
  sequence_tactic Tactics.window7_closers_references [A353274] [A353274.P12185865317120841983.a, A353274.P5048788065602667421.a] [A353272, A353272.P8777434411549871101.a, A353273, A353273.P16195094947117950201.a, A332449, A332449.P2255360339533413164.a, A353270, A353270.P15146311020099164443.a, A005940, A005940.P5942875842694471387.a, A156552, A156552.P8999755264744801691.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A122111, A122111.P18124015185857335041.a, A253563, A253563.P8520361847049590329.a]

end A353274

/-! ## A353274.P18085706435584172701

`(1+n)/A353275(1+n)`
-/

namespace A353274.P18085706435584172701
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A353275 (1 + n) : ℚ)

end

end A353274.P18085706435584172701

namespace A353274

/-- `(1+n)/A353275(1+n)` -/
def P18085706435584172701.Spec : Prop :=
  ∀ n, P18085706435584172701.a n = (A353274 (n + 1) : ℚ)

end A353274

/-! ## A353274.P15352200908185591515

`A007913(A007913(n+1)*A353275(n+1))`
-/

namespace A353274.P15352200908185591515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A007913 (n + 1) * A353275 (n + 1)).toNat

end

end A353274.P15352200908185591515

namespace A353274

/-- `A007913(A007913(n+1)*A353275(n+1))` -/
def P15352200908185591515.Spec : Prop :=
  ∀ n, P15352200908185591515.a n = A353274 (n + 1)

end A353274

/-! ## A353274.P13158876215311258788

`A007913((n+1)*A353275(n+1))`
-/

namespace A353274.P13158876215311258788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 ((n + 1 : ℤ) * A353275 (n + 1)).toNat

end

end A353274.P13158876215311258788

namespace A353274

/-- `A007913((n+1)*A353275(n+1))` -/
def P13158876215311258788.Spec : Prop :=
  ∀ n, P13158876215311258788.a n = A353274 (n + 1)

end A353274

/-! ## A353274.P154511089863678368

`gcd(A118759(n+1), A347120(n+1))`
-/

namespace A353274.P154511089863678368
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A118759 (n + 1)) (A347120 (n + 1))

end

end A353274.P154511089863678368

namespace A353274

/-- `gcd(A118759(n+1), A347120(n+1))` -/
def P154511089863678368.Spec : Prop :=
  ∀ n, (P154511089863678368.a n : ℤ) = A353274 (n + 1)

end A353274

/-! ## A353274.P3306672261501675574

`A003557(gcd(A055491(n+1), A332449(n+1)))`
-/

namespace A353274.P3306672261501675574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (Int.gcd (A055491 (n + 1)) (A332449 (n + 1)))

end

end A353274.P3306672261501675574

namespace A353274

/-- `A003557(gcd(A055491(n+1), A332449(n+1)))` -/
def P3306672261501675574.Spec : Prop :=
  ∀ n, P3306672261501675574.a n = A353274 (n + 1)

end A353274

/-!
# A353275: a(n) = n / gcd(n, A353272(n)).

The programs for A353275, the canonical program `A353275.P9602640295035619641` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353275 has offset 1).

The definition of A353275 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A353275.P9602640295035619641

`(n+1)/A353274(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A353275

/-- `(n+1)/A353274(n+1)` -/
def P9602640295035619641.Spec : Prop :=
  ∀ n, P9602640295035619641.a n = (A353275 (n + 1) : ℚ)

end A353275

/-! ## A353275.P14607573461485213398

`(n+1)/gcd(n+1, A353272(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A353275.P14607573461485213398
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (A353272 (n + 1)) : ℚ)

end

end A353275.P14607573461485213398

namespace A353275

/-- `(n+1)/gcd(n+1, A353272(n+1))` -/
def P14607573461485213398.Spec : Prop :=
  ∀ n, P14607573461485213398.a n = (A353275 (n + 1) : ℚ)

end A353275

/-! ## A353275.P8153530814335080961

`(n+1)/gcd(-A353273(n+1), A353270(n+1))`
-/

namespace A353275.P8153530814335080961
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (-A353273 (n + 1)) (A353270 (n + 1)) : ℚ)

end

end A353275.P8153530814335080961

namespace A353275

/-- `(n+1)/gcd(-A353273(n+1), A353270(n+1))` -/
def P8153530814335080961.Spec : Prop :=
  ∀ n, P8153530814335080961.a n = (A353275 (n + 1) : ℚ)

end A353275

/-! ## A353275.P12970460526345393220

`(n+1)/gcd(A118759(n+1), A347120(n+1))`
-/

namespace A353275.P12970460526345393220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (A118759 (n + 1)) (A347120 (n + 1)) : ℚ)

end

end A353275.P12970460526345393220

namespace A353275

/-- `(n+1)/gcd(A118759(n+1), A347120(n+1))` -/
def P12970460526345393220.Spec : Prop :=
  ∀ n, P12970460526345393220.a n = (A353275 (n + 1) : ℚ)

end A353275

/-! ## A353275.P16654738189698362569

`A055032(n+1)%A104788(A104766(n+1))`
-/

namespace A353275.P16654738189698362569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055032 (n + 1)) (A104788 (A104766 (n + 1)).toNat)

end

end A353275.P16654738189698362569

namespace A353275

/-- `A055032(n+1)%A104788(A104766(n+1))` -/
def P16654738189698362569.Spec : Prop :=
  ∀ n, P16654738189698362569.a n = A353275 (n + 1)

end A353275

/-!
# A353276: a(n) = phi(n) + tau(n)^omega(n) - sigma(n).

The programs for A353276, the canonical program `A353276.P10129707679809598286` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353276 has offset 1).

The definition of A353276 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A353276.anchor (n : ℕ) : (A353276 (n + 1) : ℚ) = (A000010 (n + 1) : ℚ) + (A000005 (n + 1) : ℚ) ^ (A001221 (n + 1) : ℤ) - (A000203 (n + 1) : ℚ)` in `Proof.A353.A353276`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A353276.P4699711645647838418

`A110088(n+1)-A051612(n+1)`
-/

namespace A353276.P4699711645647838418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110088 (n + 1) - A051612 (n + 1)

end

end A353276.P4699711645647838418

namespace A353276

/-- `A110088(n+1)-A051612(n+1)` -/
def P4699711645647838418.Spec : Prop :=
  ∀ n, P4699711645647838418.a n = A353276 (n + 1)

end A353276

/-! ## A353276.P10129707679809598286

`A000010(n+1)+A000005(n+1)^A001221(n+1)-A000203(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A353276

/-- `A000010(n+1)+A000005(n+1)^A001221(n+1)-A000203(n+1)` -/
def P10129707679809598286.Spec : Prop :=
  ∀ n, P10129707679809598286.a n = (A353276 (n + 1) : ℚ)

end A353276

/-! ## A353276.P3843806786763273098

`∏{p}[n+1, A000005(lcm(#, n+1))]-A051612(n+1)`
-/

namespace A353276.P3843806786763273098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A000005 (Nat.lcm p (n + 1)) - A051612 (n + 1)

end

end A353276.P3843806786763273098

namespace A353276

/-- `∏{p}[n+1, A000005(lcm(#, n+1))]-A051612(n+1)` -/
def P3843806786763273098.Spec : Prop :=
  ∀ n, P3843806786763273098.a n = A353276 (n + 1)

end A353276

/-! ## A353276.P7597303606230588068

`∏{e}[n+1, #+1]^∑{p}[n+1, A001222(#)]-A051612(n+1)`
-/

namespace A353276.P7597303606230588068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℚ) ^ (∑ p ∈ Nat.primeFactors (f2 n), A001222 p : ℤ) - (A051612 (n + 1) : ℚ)

end

end A353276.P7597303606230588068

namespace A353276

/-- `∏{e}[n+1, #+1]^∑{p}[n+1, A001222(#)]-A051612(n+1)` -/
def P7597303606230588068.Spec : Prop :=
  ∀ n, P7597303606230588068.a n = (A353276 (n + 1) : ℚ)

end A353276

/-! ## A353276.P3203564299743842041

`A000010(n+1)+A110088(n+1)-A000203(n+1)`
-/

namespace A353276.P3203564299743842041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + (A110088 (n + 1) - A000203 (n + 1))

end

end A353276.P3203564299743842041

namespace A353276

/-- `A000010(n+1)+A110088(n+1)-A000203(n+1)` -/
def P3203564299743842041.Spec : Prop :=
  ∀ n, P3203564299743842041.a n = A353276 (n + 1)

end A353276

/-! ## A353276.P14960572460715310094

`A000005(n+1)^A001221(n+1)-A051612(n+1)`
-/

namespace A353276.P14960572460715310094
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) ^ (A001221 (n + 1) : ℤ) - (A051612 (n + 1) : ℚ)

end

end A353276.P14960572460715310094

namespace A353276

/-- `A000005(n+1)^A001221(n+1)-A051612(n+1)` -/
def P14960572460715310094.Spec : Prop :=
  ∀ n, P14960572460715310094.a n = (A353276 (n + 1) : ℚ)

end A353276

/-! ## A353276.P10172073581060882265

`A000005(n+1)^A001221(n+1)-(A065387(n+1)-2*A000010(n+1))`
-/

namespace A353276.P10172073581060882265
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) ^ (A001221 (n + 1) : ℤ) - (A065387 (n + 1) - 2 * A000010 (n + 1) : ℚ)

end

end A353276.P10172073581060882265

namespace A353276

/-- `A000005(n+1)^A001221(n+1)-(A065387(n+1)-2*A000010(n+1))` -/
def P10172073581060882265.Spec : Prop :=
  ∀ n, P10172073581060882265.a n = (A353276 (n + 1) : ℚ)

end A353276

/-! ## A353276.P6397649884596158606

`A000005(n+1)^A106404(2*(n+1))-(A065387(n+1)-2*A000010(n+1))`
-/

namespace A353276.P6397649884596158606
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) ^ (A106404 (2 * (n + 1)) : ℤ) - (A065387 (n + 1) - 2 * A000010 (n + 1) : ℚ)

end

end A353276.P6397649884596158606

namespace A353276

/-- `A000005(n+1)^A106404(2*(n+1))-(A065387(n+1)-2*A000010(n+1))` -/
def P6397649884596158606.Spec : Prop :=
  ∀ n, P6397649884596158606.a n = (A353276 (n + 1) : ℚ)

end A353276

/-!
# A353278: Ordinal transform of the function f(n) = [A020639(n), A341353(n)] for n > 1, with f(1) = 1.

The programs for A353278, there is no canonical definition to state claims against.
-/

/-! ## A353278.P3463974658992004051

`gcd(A304106(n+1), A332014(A332031(n+1)))`
-/

namespace A353278.P3463974658992004051
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A304106 (n + 1)) (A332014 (A332031 (n + 1)).toNat)

end

end A353278.P3463974658992004051

/-! ## A353278.P6133494808319026208

`A120454(A294178(n)^A316557(n+1))`
-/

namespace A353278.P6133494808319026208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120454 (SequenceMachineLib.roundAway ((A294178 n : ℚ) ^ (A316557 (n + 1) : ℤ))).toNat

end

end A353278.P6133494808319026208

/-! ## A353278.P3882143903025816260

`A126759(n)-A336123(A222894(n+1))`
-/

namespace A353278.P3882143903025816260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126759 n - A336123 (A222894 (n + 1)).toNat

end

end A353278.P3882143903025816260

/-!
# A353279: Triangle read by rows, a Narayana related triangle whose rows are refinements of four times the Catalan numbers (for n >= 3).

The programs for A353279, there is no canonical definition to state claims against.
-/

/-! ## A353279.P7688501903176581308

`A353351(2^A352687(n))`
-/

namespace A353279.P7688501903176581308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353351 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A352687 n : ℤ))).toNat

end

end A353279.P7688501903176581308

/-! ## A353279.P11636953184009146036

`A163352(ceil(A123125(n)/ϕ))`
-/

namespace A353279.P11636953184009146036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163352 ⌈(A123125 n : ℝ) / Real.goldenRatio⌉.toNat

end

end A353279.P11636953184009146036

/-! ## A353279.P5917727807131213677

`∑{e}[A002183(A123125(n)+1), #]`
-/

namespace A353279.P5917727807131213677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002183 (A123125 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A353279.P5917727807131213677

/-! ## A353279.P16791320153557785467

`A000194(A000194(A123125(n)²))`
-/

namespace A353279.P16791320153557785467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A000194 (A123125 n ^ 2).toNat).toNat

end

end A353279.P16791320153557785467

/-!
# A353280: n is a term if n = 0 or n does not divide F(n, k) for all k >= 0, where F(n, k) are the Fibonacci numbers A352744.

The programs for A353280, there is no canonical definition to state claims against.
-/

/-! ## A353280.P10359556838071864833

`comp[A074215(1+n)]`
-/

namespace A353280.P10359556838071864833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074215 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A353280.P10359556838071864833

/-! ## A353280.P8844579212468112909

`comp[A270313(1+n)]`
-/

namespace A353280.P8844579212468112909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270313 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A353280.P8844579212468112909

/-! ## A353280.P16866085985489088808

`lt[0, xor(1, A104714(n))]`
-/

namespace A353280.P16866085985489088808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A104714 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A353280.P16866085985489088808

/-! ## A353280.P4081370376966266804

`∪[5*n, A037917(n+1)]`
-/

namespace A353280.P4081370376966266804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A353280.P4081370376966266804

/-! ## A353280.P8971994656198908258

`lt[1, abs(gcd(n, A000045(n))-1)+1]`
-/

namespace A353280.P8971994656198908258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Int.gcd (n : ℤ) (A000045 n) : ℤ) - 1| + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A353280.P8971994656198908258

/-! ## A353280.P14190160565473091804

`eq[0, A063524(A104714(n))]`
-/

namespace A353280.P14190160565473091804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A104714 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A353280.P14190160565473091804

/-! ## A353280.P6985787680458516997

`lt[A158388(n), A104714(n)]`
-/

namespace A353280.P6985787680458516997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104714 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A353280.P6985787680458516997

/-! ## A353280.P1191913758764898928

`∪[A037917(n+1), A008587(n)]`
-/

namespace A353280.P1191913758764898928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008587 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A353280.P1191913758764898928

/-!
# A353281: k is a term if 5 and 6 do not divide k and k does not divide F(n, j) for all j >= 0, where F(n, j) are the Fibonacci numbers.

The programs for A353281, there is no canonical definition to state claims against.
-/

/-! ## A353281.P6670708484845342552

`A102505(A276683(n+1)+A006995(2*n+5))`
-/

namespace A353281.P6670708484845342552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102505 (A276683 (n + 1) + A006995 (2 * n + 5)).toNat

end

end A353281.P6670708484845342552

/-!
# A353282: a(n) is the number of solutions (x,y) to the Diophantine equation S(x,y) = (x+y) + (x-y) + (x*y) + (x/y) = A013929(n) when x >= y > 1 and y | x.

The programs for A353282, the canonical program `A353282.P2459302831157781440` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353282 has offset 1).

The definition of A353282 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A013929, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A353282.P2459302831157781440

`A046951(A013929(n+1))-1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A353282

/-- `A046951(A013929(n+1))-1` -/
def P2459302831157781440.Spec : Prop :=
  ∀ n, P2459302831157781440.a n = A353282 (n + 1)

theorem P2459302831157781440.correct : P2459302831157781440.Spec := by
  intro n
  simp only [A353282, Nat.add_sub_cancel]

end A353282

/-! ## A353282.P8771949342803884047

`∏{e}[A013929(n+1), floor(#/2)+1]-1`
-/

namespace A353282.P8771949342803884047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (⌊(Nat.factorization (f1 n).natAbs p : ℚ) / 2⌋ + 1) - 1

end

end A353282.P8771949342803884047

namespace A353282

/-- `∏{e}[A013929(n+1), floor(#/2)+1]-1` -/
def P8771949342803884047.Spec : Prop :=
  ∀ n, P8771949342803884047.a n = A353282 (n + 1)

end A353282

/-! ## A353282.P12201758345800289277

`A032741(A087050(1+n))`
-/

namespace A353282.P12201758345800289277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A087050 (1 + n)).toNat

end

end A353282.P12201758345800289277

namespace A353282

/-- `A032741(A087050(1+n))` -/
def P12201758345800289277.Spec : Prop :=
  ∀ n, P12201758345800289277.a n = A353282 (n + 1)

end A353282

/-! ## A353282.P16335633034346132776

`A071325(A368040(1+n))`
-/

namespace A353282.P16335633034346132776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071325 (A368040 (1 + n)).toNat

end

end A353282.P16335633034346132776

namespace A353282

/-- `A071325(A368040(1+n))` -/
def P16335633034346132776.Spec : Prop :=
  ∀ n, P16335633034346132776.a n = A353282 (n + 1)

end A353282

/-! ## A353282.P6816760441098052383

`A071325(A013929(n+1))`
-/

namespace A353282.P6816760441098052383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071325 (A013929 (n + 1)).toNat

end

end A353282.P6816760441098052383

namespace A353282

/-- `A071325(A013929(n+1))` -/
def P6816760441098052383.Spec : Prop :=
  ∀ n, P6816760441098052383.a n = A353282 (n + 1)

end A353282

/-! ## A353282.P3179684355250136675

`A046951(lt[0, A105570(n)])-1`
-/

namespace A353282.P3179684355250136675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) - 1

end

end A353282.P3179684355250136675

namespace A353282

/-- `A046951(lt[0, A105570(n)])-1` -/
def P3179684355250136675.Spec : Prop :=
  ∀ n, P3179684355250136675.a n = A353282 (n + 1)

end A353282

/-!
# A353283: Minimum number of numbers to drop to determine whether n is a prime number using the Sieve of Eratosthenes algorithm.

The programs for A353283, there is no canonical definition to state claims against.
-/

/-! ## A353283.P2691853732129126699

`A143974(A165157(n+1))`
-/

namespace A353283.P2691853732129126699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143974 (A165157 (n + 1)).toNat

end

end A353283.P2691853732129126699

/-!
# A353284: Consider the number of divisors tau(k) of every composite k between prime p >= 3 and the next prime; if the largest tau(k) is a prime power, then p is in the sequence.

The programs for A353284, there is no canonical definition to state claims against.
-/

/-! ## A353284.P14440231139803276812

`p?[eq[0, A309766(n)]]`
-/

namespace A353284.P14440231139803276812
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309766 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A353284.P14440231139803276812

/-! ## A353284.P2964904266817553676

`p?[lt[A309766(n), A014306(n)]]`
-/

namespace A353284.P2964904266817553676
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309766 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014306 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A353284.P2964904266817553676

/-! ## A353284.P5154680519765087417

`eq[1, A309766(n)+A032741(n)]`
-/

namespace A353284.P5154680519765087417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309766 n + A032741 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A353284.P5154680519765087417

/-! ## A353284.P10184829049515759669

`p?[lt[A309766(n), A166123(n+1)]]`
-/

namespace A353284.P10184829049515759669
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309766 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166123 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A353284.P10184829049515759669

/-! ## A353284.P7176562191351018792

`eq[A160051(A032741(n)), A309766(n)]`
-/

namespace A353284.P7176562191351018792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160051 (A032741 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309766 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A353284.P7176562191351018792

/-!
# A353285: Consider the number of divisors tau(k) of every composite k between prime p >= 3 and the next prime; if the largest tau(k) is a square, then p is in the sequence.

The programs for A353285, there is no canonical definition to state claims against.
-/

/-! ## A353285.P1536249963087786526

`A000040(A038221(3*n+1)%A242889(2*(n+1)))`
-/

namespace A353285.P1536249963087786526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Int.tmod (A038221 (3 * n + 1)) (A242889 (2 * (n + 1)))).toNat

end

end A353285.P1536249963087786526

/-!
# A353288: a(n) = Sum_{k=0..floor(n/2)} k^(n-2*k) * Stirling2(n-k,k).

The programs for A353288, there is no canonical definition to state claims against.
-/

/-! ## A353288.P3098217754745137585

`A008618(A114710(n)+7)`
-/

namespace A353288.P3098217754745137585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 (A114710 n + 7).toNat

end

end A353288.P3098217754745137585

/-! ## A353288.P18110343970965323987

`A363947(A270995(n)-A363947(n))`
-/

namespace A353288.P18110343970965323987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363947 (A270995 n - A363947 n).toNat

end

end A353288.P18110343970965323987

/-! ## A353288.P11281187579588228765

`A083382(A219861(n+1)-A140253(n))`
-/

namespace A353288.P11281187579588228765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083382 (A219861 (n + 1) - A140253 n).toNat

end

end A353288.P11281187579588228765

/-!
# A353289: a(n) = Sum_{k=0..floor(n/2)} (n-k)^k * |Stirling1(n-k,k)|.

The programs for A353289, there is no canonical definition to state claims against.
-/

/-! ## A353289.P3559608774618735898

`A071681(A028342(n))+A000007(n)`
-/

namespace A353289.P3559608774618735898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071681 (A028342 n).toNat + A000007 n

end

end A353289.P3559608774618735898

/-! ## A353289.P13484206278128741982

`A103221(A274804(n)-A020052(n))`
-/

namespace A353289.P13484206278128741982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (A274804 n - A020052 n).toNat

end

end A353289.P13484206278128741982

/-! ## A353289.P7695185153285616889

`Δ[A076885(A001040(n))+A076885(2*n+3)]`
-/

namespace A353289.P7695185153285616889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076885 (A001040 n).toNat + A076885 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A353289.P7695185153285616889

/-!
# A353290: a(n) = Sum_{k=0..floor(n/2)} (n-k)^(n-2*k) * |Stirling1(n-k,k)|.

The programs for A353290, there is no canonical definition to state claims against.
-/

/-! ## A353290.P11272912385344566498

`A202047(a(n-1)+3)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2`
-/

namespace A353290.P11272912385344566498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 2] fun n a =>
  A202047 (a (n - 1) + 3).toNat

end

end A353290.P11272912385344566498

/-! ## A353290.P16057121146065531491

`A004280(8+C(a(n-1)+1, 2))` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2`
-/

namespace A353290.P16057121146065531491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 2] fun n a =>
  A004280 (8 + Nat.choose (a (n - 1) + 1).toNat 2)

end

end A353290.P16057121146065531491

/-!
# A353292: a(n) is the number of positive integers k <= n that have at least one common 1-bit with n.

The programs for A353292, the canonical program `A353292.P671757456821883615` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353292 has offset 0).

The definition of A353292 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A353292.P671757456821883615

`1+n-A080100(n)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A353292

/-- `1+n-A080100(n)` -/
def P671757456821883615.Spec : Prop :=
  ∀ n, P671757456821883615.a n = A353292 n

theorem P671757456821883615.correct : P671757456821883615.Spec := by
  intro n
  simp only [A353292]

end A353292

/-! ## A353292.P7129326858351555657

`round(Δ[A080572(n)/2])`
-/

namespace A353292.P7129326858351555657
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080572 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (n + 1) - f1 n)

end

end A353292.P7129326858351555657

namespace A353292

/-- `round(Δ[A080572(n)/2])` -/
def P7129326858351555657.Spec : Prop :=
  ∀ n, P7129326858351555657.a n = A353292 n

end A353292

/-! ## A353292.P9134455547862961800

`1+n-sqrt(A309074(n))`
-/

namespace A353292.P9134455547862961800
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (1 + n : ℝ) - Real.sqrt (A309074 n : ℝ)

end

end A353292.P9134455547862961800

namespace A353292

/-- `1+n-sqrt(A309074(n))` -/
def P9134455547862961800.Spec : Prop :=
  ∀ n, P9134455547862961800.a n = (A353292 n : ℝ)

end A353292

/-! ## A353292.P17428537757841704571

`1+n-2^A080791(n)`
-/

namespace A353292.P17428537757841704571
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) - (2 : ℚ) ^ (A080791 n : ℤ)

end

end A353292.P17428537757841704571

namespace A353292

/-- `1+n-2^A080791(n)` -/
def P17428537757841704571.Spec : Prop :=
  ∀ n, P17428537757841704571.a n = (A353292 n : ℚ)

end A353292

/-! ## A353292.P16660858165909642322

`n+1-round(A267584(n)/2)`
-/

namespace A353292.P16660858165909642322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - SequenceMachineLib.roundAway ((A267584 n : ℚ) / 2)

end

end A353292.P16660858165909642322

namespace A353292

/-- `n+1-round(A267584(n)/2)` -/
def P16660858165909642322.Spec : Prop :=
  ∀ n, P16660858165909642322.a n = A353292 n

end A353292

/-! ## A353292.P11727726641247063877

`A319650(n)+A006257(n)`
-/

namespace A353292.P11727726641247063877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319650 n + A006257 n

end

end A353292.P11727726641247063877

namespace A353292

/-- `A319650(n)+A006257(n)` -/
def P11727726641247063877.Spec : Prop :=
  ∀ n, P11727726641247063877.a n = A353292 n

end A353292

/-! ## A353292.P11859280357858338545

`n-A000225(A080791(n))`
-/

namespace A353292.P11859280357858338545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A000225 (A080791 n).toNat

end

end A353292.P11859280357858338545

namespace A353292

/-- `n-A000225(A080791(n))` -/
def P11859280357858338545.Spec : Prop :=
  ∀ n, P11859280357858338545.a n = A353292 n

end A353292

/-! ## A353292.P647840464090670182

`n-A001065(A080100(n))`
-/

namespace A353292.P647840464090670182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A001065 (A080100 n).toNat

end

end A353292.P647840464090670182

namespace A353292

/-- `n-A001065(A080100(n))` -/
def P647840464090670182.Spec : Prop :=
  ∀ n, P647840464090670182.a n = A353292 n

end A353292

/-! ## A353292.P5170110534858113228

`n-A233931(A073137(n))`
-/

namespace A353292.P5170110534858113228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A233931 (A073137 n).toNat

end

end A353292.P5170110534858113228

namespace A353292

/-- `n-A233931(A073137(n))` -/
def P5170110534858113228.Spec : Prop :=
  ∀ n, P5170110534858113228.a n = A353292 n

end A353292

/-! ## A353292.P16913303240106134551

`n-A000225(∑[A089263(n)])`
-/

namespace A353292.P16913303240106134551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089263 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A000225 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A353292.P16913303240106134551

namespace A353292

/-- `n-A000225(∑[A089263(n)])` -/
def P16913303240106134551.Spec : Prop :=
  ∀ n, P16913303240106134551.a n = A353292 n

end A353292

/-! ## A353292.P8449642501215494175

`1-A000010(A267584(n))+n`
-/

namespace A353292.P8449642501215494175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A000010 (A267584 n).toNat + (n : ℤ)

end

end A353292.P8449642501215494175

namespace A353292

/-- `1-A000010(A267584(n))+n` -/
def P8449642501215494175.Spec : Prop :=
  ∀ n, P8449642501215494175.a n = A353292 n

end A353292

/-! ## A353292.P4816910996464552339

`1-A267584(A025480(n))+n`
-/

namespace A353292.P4816910996464552339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A267584 (A025480 n).toNat + (n : ℤ)

end

end A353292.P4816910996464552339

namespace A353292

/-- `1-A267584(A025480(n))+n` -/
def P4816910996464552339.Spec : Prop :=
  ∀ n, P4816910996464552339.a n = A353292 n

end A353292

/-! ## A353292.P14643535188873335739

`n+1-A011782(A290251(n))`
-/

namespace A353292.P14643535188873335739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A011782 (A290251 n).toNat

end

end A353292.P14643535188873335739

namespace A353292

/-- `n+1-A011782(A290251(n))` -/
def P14643535188873335739.Spec : Prop :=
  ∀ n, P14643535188873335739.a n = A353292 n

end A353292

/-! ## A353292.P7148232331160718858

`n-A026741(A080100(n)-1)`
-/

namespace A353292.P7148232331160718858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A026741 (A080100 n - 1).toNat

end

end A353292.P7148232331160718858

namespace A353292

/-- `n-A026741(A080100(n)-1)` -/
def P7148232331160718858.Spec : Prop :=
  ∀ n, P7148232331160718858.a n = A353292 n

end A353292

/-! ## A353292.P9744016051644251340

`1-(A080100(A028310(n))-n)`
-/

namespace A353292.P9744016051644251340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A080100 (A028310 n).toNat - (n : ℤ))

end

end A353292.P9744016051644251340

namespace A353292

/-- `1-(A080100(A028310(n))-n)` -/
def P9744016051644251340.Spec : Prop :=
  ∀ n, P9744016051644251340.a n = A353292 n

end A353292

/-! ## A353292.P16246612639232226261

`n-A038573(A080100(n)-1)`
-/

namespace A353292.P16246612639232226261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A038573 (A080100 n - 1).toNat

end

end A353292.P16246612639232226261

namespace A353292

/-- `n-A038573(A080100(n)-1)` -/
def P16246612639232226261.Spec : Prop :=
  ∀ n, P16246612639232226261.a n = A353292 n

end A353292

/-! ## A353292.P10303514406533547723

`n-A073137(A080100(n)-1)`
-/

namespace A353292.P10303514406533547723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A073137 (A080100 n - 1).toNat

end

end A353292.P10303514406533547723

namespace A353292

/-- `n-A073137(A080100(n)-1)` -/
def P10303514406533547723.Spec : Prop :=
  ∀ n, P10303514406533547723.a n = A353292 n

end A353292

/-! ## A353292.P3849331268564442109

`n-A175920(A080100(n)-1)`
-/

namespace A353292.P3849331268564442109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A175920 (A080100 n - 1).toNat

end

end A353292.P3849331268564442109

namespace A353292

/-- `n-A175920(A080100(n)-1)` -/
def P3849331268564442109.Spec : Prop :=
  ∀ n, P3849331268564442109.a n = A353292 n

end A353292

/-! ## A353292.P5588590013793590417

`n-A268289(A080100(n)-1)`
-/

namespace A353292.P5588590013793590417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A268289 (A080100 n - 1).toNat

end

end A353292.P5588590013793590417

namespace A353292

/-- `n-A268289(A080100(n)-1)` -/
def P5588590013793590417.Spec : Prop :=
  ∀ n, P5588590013793590417.a n = A353292 n

end A353292

/-! ## A353292.P8744616240713166880

`n-A342126(A080100(n)-1)`
-/

namespace A353292.P8744616240713166880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A342126 (A080100 n - 1).toNat

end

end A353292.P8744616240713166880

namespace A353292

/-- `n-A342126(A080100(n)-1)` -/
def P8744616240713166880.Spec : Prop :=
  ∀ n, P8744616240713166880.a n = A353292 n

end A353292

/-!
# A353293: Irregular table T(n, k), n > 0, k = 1..A353292(n), read by rows: the n-th row contains in ascending order the distinct positive integers k <= n that have at least one common 1-bit with n.

The programs for A353293, the canonical program `A353293.P9603685169671466923` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353293 has offset 1).

The definition of A353293 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7163 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A353293.P9603685169671466923

`A002260(eq[0, A089885(n)])`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A353293

/-- `A002260(eq[0, A089885(n)])` -/
def P9603685169671466923.Spec : Prop :=
  ∀ n, P9603685169671466923.a n = A353293 (n + 1)

theorem P9603685169671466923.correct : P9603685169671466923.Spec := by
  intro n
  simp only [A353293, Nat.add_sub_cancel]

end A353293

/-! ## A353293.P3040396066199424470

`A002262(eq[0, A089885(n)])`
-/

namespace A353293.P3040396066199424470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089885 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A353293.P3040396066199424470

namespace A353293

/-- `A002262(eq[0, A089885(n)])` -/
def P3040396066199424470.Spec : Prop :=
  ∀ n, P3040396066199424470.a n = A353293 (n + 1)

end A353293

/-!
# A353294: A generator matrix for the Leech lattice, multiplied by sqrt(8), read by rows.

The programs for A353294, there is no canonical definition to state claims against.
-/

/-! ## A353294.P10781414992559101418

`A051762(3*n+1)*A253903(A350231(n+1))`
-/

namespace A353294.P10781414992559101418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051762 (3 * n + 1) * A253903 (A350231 (n + 1)).toNat

end

end A353294.P10781414992559101418

/-! ## A353294.P12018631962259410919

`and(A104347(A094728(n+1)), A321864(n+1))`
-/

namespace A353294.P12018631962259410919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A104347 (A094728 (n + 1)).toNat) (A321864 (n + 1))

end

end A353294.P12018631962259410919

/-! ## A353294.P2428730240639979627

`and(A002993(n+3), A318720(A172417(n+5)))`
-/

namespace A353294.P2428730240639979627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002993 (n + 3)) (A318720 (A172417 (n + 5)).toNat)

end

end A353294.P2428730240639979627

/-! ## A353294.P14798449839797273372

`A046113(A060948(n+2))`
-/

namespace A353294.P14798449839797273372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046113 (A060948 (n + 2)).toNat

end

end A353294.P14798449839797273372

/-! ## A353294.P1120569592943757638

`and(A321864(n+1), A358884(n+1))`
-/

namespace A353294.P1120569592943757638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A321864 (n + 1)) (A358884 (n + 1))

end

end A353294.P1120569592943757638

/-!
# A353295: Square nearest to the sum of the first n positive squares.

The programs for A353295, the canonical program `A353295.P5807671858517643059` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353295 has offset 0).

The definition of A353295 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A353295.P5807671858517643059

`A053187(A000330(n))`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A353295

/-- `A053187(A000330(n))` -/
def P5807671858517643059.Spec : Prop :=
  ∀ n, P5807671858517643059.a n = A353295 n

theorem P5807671858517643059.correct : P5807671858517643059.Spec := by
  intro n
  simp only [A353295]

end A353295

/-! ## A353295.P6611225278889137704

`round(sqrt(∑[n²]))²`
-/

namespace A353295.P6611225278889137704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)) ^ 2

end

end A353295.P6611225278889137704

namespace A353295

/-- `round(sqrt(∑[n²]))²` -/
def P6611225278889137704.Spec : Prop :=
  ∀ n, P6611225278889137704.a n = A353295 n

end A353295

/-! ## A353295.P11451253496667921879

`round(sqrt(∑[A000290(n)]))^(4/2)`
-/

namespace A353295.P11451253496667921879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway (Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ)) : ℝ) ^ ((4 : ℚ) / 2 : ℝ)

end

end A353295.P11451253496667921879

namespace A353295

/-- `round(sqrt(∑[A000290(n)]))^(4/2)` -/
def P11451253496667921879.Spec : Prop :=
  ∀ n, P11451253496667921879.a n = (A353295 n : ℝ)

end A353295

/-! ## A353295.P130350551846141593

`round(sqrt(A208950(2*n+1)))^2`
-/

namespace A353295.P130350551846141593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A208950 (2 * n + 1) : ℝ)) ^ 2

end

end A353295.P130350551846141593

namespace A353295

/-- `round(sqrt(A208950(2*n+1)))^2` -/
def P130350551846141593.Spec : Prop :=
  ∀ n, P130350551846141593.a n = A353295 n

end A353295

/-! ## A353295.P17721516840645316176

`A000290(round(sqrt(C(2*(n+1), 3)/4)))`
-/

namespace A353295.P17721516840645316176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (SequenceMachineLib.roundAway (Real.sqrt ((Nat.choose (2 * (n + 1)) 3 : ℚ) / 4 : ℝ))).toNat

end

end A353295.P17721516840645316176

namespace A353295

/-- `A000290(round(sqrt(C(2*(n+1), 3)/4)))` -/
def P17721516840645316176.Spec : Prop :=
  ∀ n, P17721516840645316176.a n = A353295 n

end A353295

/-!
# A353296: Pairs (i,j) of positive integers with at least one common 1-bit sorted first by i+j then by i.

The programs for A353296, there is no canonical definition to state claims against.
-/

/-! ## A353296.P17250421421506591869

`A353865(n)+A083905(A293364(n))`
-/

namespace A353296.P17250421421506591869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353865 n + A083905 (A293364 n).toNat

end

end A353296.P17250421421506591869

/-! ## A353296.P4634082405319541459

`A001222(A160608(n)+A097269(n+1))`
-/

namespace A353296.P4634082405319541459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A160608 n + A097269 (n + 1)).toNat

end

end A353296.P4634082405319541459

/-! ## A353296.P10523150769468309777

`A139351(A034856(n+1)*A072204(n+1))`
-/

namespace A353296.P10523150769468309777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139351 (A034856 (n + 1) * A072204 (n + 1)).toNat

end

end A353296.P10523150769468309777

/-!
# A353297: The i-values of pairs (i,j) listed in A353296.

The programs for A353297, the canonical program `A353297.P5129831878395689733` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353297 has offset 1).

The definition of A353297 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6196 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A353297.P13006200037878913366

`col(eq[0, xor(T(n-1,k), T(n-1,k-1))])` with `a(0)=1`
-/

namespace A353297.P13006200037878913366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  Nat.xor (SequenceMachineLib.triUp f2 n) (SequenceMachineLib.triUpLeft f2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A353297.P13006200037878913366

namespace A353297

/-- `col(eq[0, xor(T(n-1,k), T(n-1,k-1))])` -/
def P13006200037878913366.Spec : Prop :=
  ∀ n, (P13006200037878913366.a n : ℤ) = A353297 (n + 1)

end A353297

/-! ## A353297.P13980984327164956390

`col(eq[0, abs(T(n-1,k)-T(n-1,k-1))])` with `a(0)=1`
-/

namespace A353297.P13980984327164956390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  |SequenceMachineLib.triUp f2 n - SequenceMachineLib.triUpLeft f2 n|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A353297.P13980984327164956390

namespace A353297

/-- `col(eq[0, abs(T(n-1,k)-T(n-1,k-1))])` -/
def P13980984327164956390.Spec : Prop :=
  ∀ n, (P13980984327164956390.a n : ℤ) = A353297 (n + 1)

end A353297

/-! ## A353297.P1830785653210601387

`col(lt[-1, xor(T(n-1,k), T(n-1,k-1))])` with `a(0)=-1, a(1)=-1`
-/

namespace A353297.P1830785653210601387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1, -1] fun n f2 =>
  Int.xor (SequenceMachineLib.triUp f2 n) (SequenceMachineLib.triUpLeft f2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A353297.P1830785653210601387

namespace A353297

/-- `col(lt[-1, xor(T(n-1,k), T(n-1,k-1))])` -/
def P1830785653210601387.Spec : Prop :=
  ∀ n, (P1830785653210601387.a n : ℤ) = A353297 (n + 1)

end A353297

/-! ## A353297.P8007619579885412786

`col(eq[0, (T(n-1,k-1)+T(n-1,k))%2])` with `a(0)=1`
-/

namespace A353297.P8007619579885412786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  (SequenceMachineLib.triUpLeft f2 n + SequenceMachineLib.triUp f2 n) % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A353297.P8007619579885412786

namespace A353297

/-- `col(eq[0, (T(n-1,k-1)+T(n-1,k))%2])` -/
def P8007619579885412786.Spec : Prop :=
  ∀ n, (P8007619579885412786.a n : ℤ) = A353297 (n + 1)

end A353297

/-! ## A353297.P2691249127916278595

`col(lt[(T(n-1,k-1)+(-1)^col(n)*T(n-1,k))%2, 1])` with `a(0)=1, a(1)=1`
-/

namespace A353297.P2691249127916278595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  Int.tmod (SequenceMachineLib.triUpLeft f1 n + (-1) ^ SequenceMachineLib.triCol n * SequenceMachineLib.triUp f1 n) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A353297.P2691249127916278595

namespace A353297

/-- `col(lt[(T(n-1,k-1)+(-1)^col(n)*T(n-1,k))%2, 1])` -/
def P2691249127916278595.Spec : Prop :=
  ∀ n, (P2691249127916278595.a n : ℤ) = A353297 (n + 1)

end A353297

/-! ## A353297.P12867459263336045821

`A353296(Δ[n²])`
-/

namespace A353297.P12867459263336045821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353296 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A353297.P12867459263336045821

namespace A353297

/-- `A353296(Δ[n²])` -/
def P12867459263336045821.Spec : Prop :=
  ∀ n, P12867459263336045821.a n = A353297 (n + 1)

end A353297

/-! ## A353297.P3299779887970801947

`col(eq[0, A047999(n)])`
-/

namespace A353297.P3299779887970801947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047999 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A353297.P3299779887970801947

namespace A353297

/-- `col(eq[0, A047999(n)])` -/
def P3299779887970801947.Spec : Prop :=
  ∀ n, (P3299779887970801947.a n : ℤ) = A353297 (n + 1)

end A353297

/-! ## A353297.P12044579693391549600

`col(lt[A143333(n), 1])`
-/

namespace A353297.P12044579693391549600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143333 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A353297.P12044579693391549600

namespace A353297

/-- `col(lt[A143333(n), 1])` -/
def P12044579693391549600.Spec : Prop :=
  ∀ n, (P12044579693391549600.a n : ℤ) = A353297 (n + 1)

end A353297

/-! ## A353297.P4312653333475726596

`col(eq[0, A013610(n)%2])`
-/

namespace A353297.P4312653333475726596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A013610 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A353297.P4312653333475726596

namespace A353297

/-- `col(eq[0, A013610(n)%2])` -/
def P4312653333475726596.Spec : Prop :=
  ∀ n, (P4312653333475726596.a n : ℤ) = A353297 (n + 1)

end A353297

/-! ## A353297.P5129831878395689733

`A002260(A268232(n+1))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A353297

/-- `A002260(A268232(n+1))` -/
def P5129831878395689733.Spec : Prop :=
  ∀ n, P5129831878395689733.a n = A353297 (n + 1)

theorem P5129831878395689733.correct : P5129831878395689733.Spec := by
  intro n
  simp only [A353297, Nat.add_sub_cancel]

end A353297

/-! ## A353297.P15507030729268608020

`A002262(eq[0, A047999(n)])`
-/

namespace A353297.P15507030729268608020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A353297.P15507030729268608020

namespace A353297

/-- `A002262(eq[0, A047999(n)])` -/
def P15507030729268608020.Spec : Prop :=
  ∀ n, P15507030729268608020.a n = A353297 (n + 1)

end A353297

/-!
# A353298: The j-values of pairs (i,j) listed in A353296.

The programs for A353298, the canonical program `A353298.P11836175808020396336` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A353298 has offset 1).

The definition of A353298 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6196 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A353298.P11278256378267493533

`A353296(2*(n+1))`
-/

namespace A353298.P11278256378267493533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353296 (2 * (n + 1))

end

end A353298.P11278256378267493533

namespace A353298

/-- `A353296(2*(n+1))` -/
def P11278256378267493533.Spec : Prop :=
  ∀ n, P11278256378267493533.a n = A353298 (n + 1)

end A353298

/-! ## A353298.P11836175808020396336

`A025581(A268232(1+n))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A353298

/-- `A025581(A268232(1+n))` -/
def P11836175808020396336.Spec : Prop :=
  ∀ n, P11836175808020396336.a n = A353298 (n + 1)

theorem P11836175808020396336.correct : P11836175808020396336.Spec := by
  intro n
  simp only [A353298, Nat.add_sub_cancel]

end A353298

/-! ## A353298.P18161394744540740836

`A193739(A268232(n+1)+1)`
-/

namespace A353298.P18161394744540740836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193739 (A268232 (n + 1) + 1).toNat

end

end A353298.P18161394744540740836

namespace A353298

/-- `A193739(A268232(n+1)+1)` -/
def P18161394744540740836.Spec : Prop :=
  ∀ n, P18161394744540740836.a n = A353298 (n + 1)

end A353298

/-! ## A353298.P11042324126871021750

`A004736(A268232(n+1)+2)`
-/

namespace A353298.P11042324126871021750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A268232 (n + 1) + 2).toNat

end

end A353298.P11042324126871021750

namespace A353298

/-- `A004736(A268232(n+1)+2)` -/
def P11042324126871021750.Spec : Prop :=
  ∀ n, P11042324126871021750.a n = A353298 (n + 1)

end A353298

