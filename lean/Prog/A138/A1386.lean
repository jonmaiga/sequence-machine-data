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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C051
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
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B008.C000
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
import Seq.Opaque.C011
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
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A138604: Short legs of more than two primitive Pythagorean triangles.

The programs for A138604, there is no canonical definition to state claims against.
-/

/-! ## A138604.P1278866662417320899

`lt[2, A024359(n+1)]+1`
-/

namespace A138604.P1278866662417320899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024359 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A138604.P1278866662417320899

/-! ## A138604.P13021550360126991922

`lt[2, A024359(A028310(n))]`
-/

namespace A138604.P13021550360126991922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024359 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A138604.P13021550360126991922

/-! ## A138604.P915326027691387459

`A020725(lt[2, A024359(n+1)])`
-/

namespace A138604.P915326027691387459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024359 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A138604.P915326027691387459

/-! ## A138604.P14424474634364059281

`A153152(lt[2, A024359(n+1)])`
-/

namespace A138604.P14424474634364059281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024359 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A138604.P14424474634364059281

/-! ## A138604.P2285016611215344698

`lt[2, A024359(A233583(n+1))]`
-/

namespace A138604.P2285016611215344698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024359 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A138604.P2285016611215344698

/-!
# A138605: Short legs of more than 3 primitive Pythagorean triangles.

The programs for A138605, there is no canonical definition to state claims against.
-/

/-! ## A138605.P5367420943403960974

`A350140(A065514(n+5)*A250068(n+1))`
-/

namespace A138605.P5367420943403960974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350140 (A065514 (n + 5) * A250068 (n + 1)).toNat

end

end A138605.P5367420943403960974

/-!
# A138606: List first F(1) odd numbers, then first F(2) even numbers (starting from 2), then the next F(3) odd numbers, then the next F(4) even numbers, etc., where F(n) = A000045(n), the n-th Fibonacci number.

The programs for A138606, the canonical program `A138606.P3334702889482449947` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138606 has offset 1).

The definition of A138606 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A072649, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A138606.P3334702889482449947

`A166012(A072649(n+1)-1)+2*(n+1-A000045(1+A072649(n+1)))`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A138606

/-- `A166012(A072649(n+1)-1)+2*(n+1-A000045(1+A072649(n+1)))` -/
def P3334702889482449947.Spec : Prop :=
  ∀ n, P3334702889482449947.a n = A138606 (n + 1)

theorem P3334702889482449947.correct : P3334702889482449947.Spec := by
  intro n
  simp only [A138606, Nat.add_sub_cancel]

end A138606

/-! ## A138606.P16005071953963379858

`n+2-A062114(A072649(n+1))+n`
-/

namespace A138606.P16005071953963379858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A062114 (A072649 (n + 1)).toNat + (n : ℤ)

end

end A138606.P16005071953963379858

namespace A138606

/-- `n+2-A062114(A072649(n+1))+n` -/
def P16005071953963379858.Spec : Prop :=
  ∀ n, P16005071953963379858.a n = A138606 (n + 1)

end A138606

/-! ## A138606.P12451982431508658228

`A005408(n)-a(n-A194029(n+1))` with `a(0)=1`
-/

namespace A138606.P12451982431508658228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A005408 n - a ((n : ℤ) - A194029 (n + 1)).toNat

end

end A138606.P12451982431508658228

namespace A138606

/-- `A005408(n)-a(n-A194029(n+1))` -/
def P12451982431508658228.Spec : Prop :=
  ∀ n, P12451982431508658228.a n = A138606 (n + 1)

end A138606

/-! ## A138606.P15298773624851298038

`A317440(n+1)-A062114(A072649(n+1))`
-/

namespace A138606.P15298773624851298038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317440 (n + 1) - A062114 (A072649 (n + 1)).toNat

end

end A138606.P15298773624851298038

namespace A138606

/-- `A317440(n+1)-A062114(A072649(n+1))` -/
def P15298773624851298038.Spec : Prop :=
  ∀ n, P15298773624851298038.a n = A138606 (n + 1)

end A138606

/-! ## A138606.P16628297374549808141

`Δ[A027688(n)]-A062114(A072649(n+1))`
-/

namespace A138606.P16628297374549808141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027688 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A062114 (A072649 (n + 1)).toNat

end

end A138606.P16628297374549808141

namespace A138606

/-- `Δ[A027688(n)]-A062114(A072649(n+1))` -/
def P16628297374549808141.Spec : Prop :=
  ∀ n, P16628297374549808141.a n = A138606 (n + 1)

end A138606

/-! ## A138606.P8427015424918918713

`A005843(n+1)-A062114(Δ[A256967(n+1)])`
-/

namespace A138606.P8427015424918918713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256967 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (n + 1) - A062114 (f1 (n + 1) - f1 n).toNat

end

end A138606.P8427015424918918713

namespace A138606

/-- `A005843(n+1)-A062114(Δ[A256967(n+1)])` -/
def P8427015424918918713.Spec : Prop :=
  ∀ n, P8427015424918918713.a n = A138606 (n + 1)

end A138606

/-! ## A138606.P16186332003061876617

`A317440(n+1)-A062114(Δ[A256967(n+1)])`
-/

namespace A138606.P16186332003061876617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256967 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317440 (n + 1) - A062114 (f1 (n + 1) - f1 n).toNat

end

end A138606.P16186332003061876617

namespace A138606

/-- `A317440(n+1)-A062114(Δ[A256967(n+1)])` -/
def P16186332003061876617.Spec : Prop :=
  ∀ n, P16186332003061876617.a n = A138606 (n + 1)

end A138606

/-! ## A138606.P18231576810209785214

`fo[A166013(n+1)-1]+1`
-/

namespace A138606.P18231576810209785214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166013 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A138606.P18231576810209785214

namespace A138606

/-- `fo[A166013(n+1)-1]+1` -/
def P18231576810209785214.Spec : Prop :=
  ∀ n, (P18231576810209785214.a n : ℤ) = A138606 (n + 1)

end A138606

/-! ## A138606.P3659763754997551168

`A004442(2*n)+1-A062114(Δ[A256967(n+1)])`
-/

namespace A138606.P3659763754997551168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256967 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (2 * n) + (1 - A062114 (f1 (n + 1) - f1 n).toNat)

end

end A138606.P3659763754997551168

namespace A138606

/-- `A004442(2*n)+1-A062114(Δ[A256967(n+1)])` -/
def P3659763754997551168.Spec : Prop :=
  ∀ n, P3659763754997551168.a n = A138606 (n + 1)

end A138606

/-!
# A138607: List first A008578(1) odd numbers, then first A008578(2) even numbers, then the next A008578(3) odd numbers, then the next A008578(4) even numbers, etc.

The programs for A138607, there is no canonical definition to state claims against.
-/

/-! ## A138607.P3507554675121580021

`fo[A166014(n+1)-1]+1`
-/

namespace A138607.P3507554675121580021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166014 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A138607.P3507554675121580021

/-!
# A138608: List first F(1) numbers from A016777, then first F(2) numbers from A016789, then the first F(3) numbers from A008585 (starting from 3), then the next F(4) numbers from A016777, then the next F(5) numbers from A016789, then the next F(6) numbers from A008585, etc, where F(n) = A000045(n), the n-th Fibonacci number.

The programs for A138608, there is no canonical definition to state claims against.
-/

/-! ## A138608.P627033030678618415

`fo[A166015(n+1)-1]+1`
-/

namespace A138608.P627033030678618415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166015 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A138608.P627033030678618415

/-!
# A138609: List the first term from A042963, then 2 terms from A014601 (starting from 3), 3 terms from A042963, 4 terms from A014601, etc.

The programs for A138609, the canonical program `A138609.P859534551479299323` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138609 has offset 1).

The definition of A138609 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A138609.P859534551479299323

`A116966(A074147(n+1)-1)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A138609

/-- `A116966(A074147(n+1)-1)` -/
def P859534551479299323.Spec : Prop :=
  ∀ n, P859534551479299323.a n = A138609 (n + 1)

theorem P859534551479299323.correct : P859534551479299323.Spec := by
  intro n
  simp only [A138609, Nat.add_sub_cancel]

end A138609

/-! ## A138609.P10160072930832366302

`fo[A166016(n+1)-1]+1`
-/

namespace A138609.P10160072930832366302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166016 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A138609.P10160072930832366302

namespace A138609

/-- `fo[A166016(n+1)-1]+1` -/
def P10160072930832366302.Spec : Prop :=
  ∀ n, (P10160072930832366302.a n : ℤ) = A138609 (n + 1)

end A138609

/-! ## A138609.P9647487983834910737

`A080412(floor(∑[4*n]/∑[char[∑[n]]]²))+1`
-/

namespace A138609.P9647487983834910737
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080412 ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (((∑ j ∈ Finset.range (n + 1), f2 j) ^ 2 : ℕ) : ℚ)⌋.toNat + 1

end

end A138609.P9647487983834910737

namespace A138609

/-- `A080412(floor(∑[4*n]/∑[char[∑[n]]]²))+1` -/
def P9647487983834910737.Spec : Prop :=
  ∀ n, P9647487983834910737.a n = A138609 (n + 1)

end A138609

/-! ## A138609.P5254260526759502430

`A116966(A116941(n))`
-/

namespace A138609.P5254260526759502430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 (A116941 n).toNat

end

end A138609.P5254260526759502430

namespace A138609

/-- `A116966(A116941(n))` -/
def P5254260526759502430.Spec : Prop :=
  ∀ n, P5254260526759502430.a n = A138609 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5254260526759502430.correct : P5254260526759502430.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138609] [A138609.P5254260526759502430.a, A138609.P859534551479299323.a] [A074147, A074147.P10637095346269023434.a, A116941, A116941.P12886605417078057976.a, A116966, A116966.P7903116622855519725.a, A061925, A061925.P12870392969338772725.a]

end A138609

/-! ## A138609.P16354641383470051126

`A074147(A166016(A074147(n+1)))`
-/

namespace A138609.P16354641383470051126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074147 (A166016 (A074147 (n + 1)).toNat).toNat

end

end A138609.P16354641383470051126

namespace A138609

/-- `A074147(A166016(A074147(n+1)))` -/
def P16354641383470051126.Spec : Prop :=
  ∀ n, P16354641383470051126.a n = A138609 (n + 1)

end A138609

/-!
# A138610: Nonsquarefree numbers congruent to 3 mod 4.

The programs for A138610, the canonical program `A138610.P9467681443613857950` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138610 has offset 1).

The definition of A138610 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4733 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138610.P9467681443613857950

`filter[4*n+3, A359467(#)]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A138610

/-- `filter[4*n+3, A359467(#)]` -/
def P9467681443613857950.Spec : Prop :=
  ∀ n, (P9467681443613857950.a n : ℤ) = A138610 (n + 1)

theorem P9467681443613857950.correct : P9467681443613857950.Spec := by
  intro n
  simp only [A138610, Nat.add_sub_cancel]

end A138610

/-! ## A138610.P4558912688592849927

`filter[4*(n+1)-1, #^A008683(#)²]`
-/

namespace A138610.P4558912688592849927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (n + 1) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j : ℚ) ^ (A008683 (f1 j).toNat ^ 2 : ℤ) = 1) n)

end

end A138610.P4558912688592849927

namespace A138610

/-- `filter[4*(n+1)-1, #^A008683(#)²]` -/
def P4558912688592849927.Spec : Prop :=
  ∀ n, P4558912688592849927.a n = A138610 (n + 1)

end A138610

/-! ## A138610.P11721411754835986354

`filter[A013929(1+n), A373979(#)]`
-/

namespace A138610.P11721411754835986354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373979 (f1 j).toNat = 1) n)

end

end A138610.P11721411754835986354

namespace A138610

/-- `filter[A013929(1+n), A373979(#)]` -/
def P11721411754835986354.Spec : Prop :=
  ∀ n, P11721411754835986354.a n = A138610 (n + 1)

end A138610

/-! ## A138610.P14599704360828473576

`filter[A053850(1+n), A373979(#)]`
-/

namespace A138610.P14599704360828473576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053850 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373979 (f1 j).toNat = 1) n)

end

end A138610.P14599704360828473576

namespace A138610

/-- `filter[A053850(1+n), A373979(#)]` -/
def P14599704360828473576.Spec : Prop :=
  ∀ n, P14599704360828473576.a n = A138610 (n + 1)

end A138610

/-! ## A138610.P5702966995895929486

`filter[A068781(n+1), A373979(#)]`
-/

namespace A138610.P5702966995895929486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068781 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373979 (f1 j).toNat = 1) n)

end

end A138610.P5702966995895929486

namespace A138610

/-- `filter[A068781(n+1), A373979(#)]` -/
def P5702966995895929486.Spec : Prop :=
  ∀ n, P5702966995895929486.a n = A138610 (n + 1)

end A138610

/-! ## A138610.P1499194419057735161

`A068781(eq[3, and(3, A068781(n+1))]+1)`
-/

namespace A138610.P1499194419057735161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (A068781 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068781 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A138610.P1499194419057735161

namespace A138610

/-- `A068781(eq[3, and(3, A068781(n+1))]+1)` -/
def P1499194419057735161.Spec : Prop :=
  ∀ n, P1499194419057735161.a n = A138610 (n + 1)

end A138610

/-! ## A138610.P14798363176544869969

`∩[A013929(n+1), A016825(n)+1]`
-/

namespace A138610.P14798363176544869969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138610.P14798363176544869969

namespace A138610

/-- `∩[A013929(n+1), A016825(n)+1]` -/
def P14798363176544869969.Spec : Prop :=
  ∀ n, (P14798363176544869969.a n : ℤ) = A138610 (n + 1)

end A138610

/-! ## A138610.P5020718951296489803

`filter[A319927(n+1), A373979(#)]`
-/

namespace A138610.P5020718951296489803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319927 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373979 (f1 j).toNat = 1) n)

end

end A138610.P5020718951296489803

namespace A138610

/-- `filter[A319927(n+1), A373979(#)]` -/
def P5020718951296489803.Spec : Prop :=
  ∀ n, P5020718951296489803.a n = A138610 (n + 1)

end A138610

/-! ## A138610.P2201306367067636003

`filter[4*n+3, A087049(#)]`
-/

namespace A138610.P2201306367067636003
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j) = 1) n)

end

end A138610.P2201306367067636003

namespace A138610

/-- `filter[4*n+3, A087049(#)]` -/
def P2201306367067636003.Spec : Prop :=
  ∀ n, (P2201306367067636003.a n : ℤ) = A138610 (n + 1)

end A138610

/-! ## A138610.P9976690931197066196

`filter[4*(n+4)-1, A353626(#)]`
-/

namespace A138610.P9976690931197066196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (n + 4) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353626 (f1 j).toNat = 1) n)

end

end A138610.P9976690931197066196

namespace A138610

/-- `filter[4*(n+4)-1, A353626(#)]` -/
def P9976690931197066196.Spec : Prop :=
  ∀ n, P9976690931197066196.a n = A138610 (n + 1)

end A138610

/-! ## A138610.P13345782050626771874

`filter[n+3*(n+1), A353569(#)]`
-/

namespace A138610.P13345782050626771874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3 * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353569 (f1 j) = 1) n)

end

end A138610.P13345782050626771874

namespace A138610

/-- `filter[n+3*(n+1), A353569(#)]` -/
def P13345782050626771874.Spec : Prop :=
  ∀ n, (P13345782050626771874.a n : ℤ) = A138610 (n + 1)

end A138610

/-! ## A138610.P9460750991533341849

`filter[A013929(n+1), A371093(#)]`
-/

namespace A138610.P9460750991533341849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371093 (f1 j).toNat = 1) n)

end

end A138610.P9460750991533341849

namespace A138610

/-- `filter[A013929(n+1), A371093(#)]` -/
def P9460750991533341849.Spec : Prop :=
  ∀ n, P9460750991533341849.a n = A138610 (n + 1)

end A138610

/-! ## A138610.P13372428772250472378

`filter[A307579(n+1), A373979(#)]`
-/

namespace A138610.P13372428772250472378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307579 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373979 (f1 j).toNat = 1) n)

end

end A138610.P13372428772250472378

namespace A138610

/-- `filter[A307579(n+1), A373979(#)]` -/
def P13372428772250472378.Spec : Prop :=
  ∀ n, P13372428772250472378.a n = A138610 (n + 1)

end A138610

/-! ## A138610.P15758269771608915092

`filter[A038838(n+1), A373979(#)]`
-/

namespace A138610.P15758269771608915092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373979 (f1 j).toNat = 1) n)

end

end A138610.P15758269771608915092

namespace A138610

/-- `filter[A038838(n+1), A373979(#)]` -/
def P15758269771608915092.Spec : Prop :=
  ∀ n, P15758269771608915092.a n = A138610 (n + 1)

end A138610

/-! ## A138610.P13753169625093910243

`∩[A013929(n+1), A091236(n+1)]`
-/

namespace A138610.P13753169625093910243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091236 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138610.P13753169625093910243

namespace A138610

/-- `∩[A013929(n+1), A091236(n+1)]` -/
def P13753169625093910243.Spec : Prop :=
  ∀ n, (P13753169625093910243.a n : ℤ) = A138610 (n + 1)

end A138610

/-! ## A138610.P3732022858995199762

`∩[A038838(n+1), A091236(n+1)]`
-/

namespace A138610.P3732022858995199762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091236 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138610.P3732022858995199762

namespace A138610

/-- `∩[A038838(n+1), A091236(n+1)]` -/
def P3732022858995199762.Spec : Prop :=
  ∀ n, (P3732022858995199762.a n : ℤ) = A138610 (n + 1)

end A138610

/-! ## A138610.P1824911865455495324

`∩[A053850(n+1), A091236(n+1)]`
-/

namespace A138610.P1824911865455495324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053850 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091236 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138610.P1824911865455495324

namespace A138610

/-- `∩[A053850(n+1), A091236(n+1)]` -/
def P1824911865455495324.Spec : Prop :=
  ∀ n, (P1824911865455495324.a n : ℤ) = A138610 (n + 1)

end A138610

/-! ## A138610.P14356812216517767208

`∩[A068781(n+1), A091236(n+1)]`
-/

namespace A138610.P14356812216517767208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068781 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091236 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138610.P14356812216517767208

namespace A138610

/-- `∩[A068781(n+1), A091236(n+1)]` -/
def P14356812216517767208.Spec : Prop :=
  ∀ n, (P14356812216517767208.a n : ℤ) = A138610 (n + 1)

end A138610

/-! ## A138610.P7465384025118087762

`∩[A091236(n+1), A307579(n+1)]`
-/

namespace A138610.P7465384025118087762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307579 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138610.P7465384025118087762

namespace A138610

/-- `∩[A091236(n+1), A307579(n+1)]` -/
def P7465384025118087762.Spec : Prop :=
  ∀ n, (P7465384025118087762.a n : ℤ) = A138610 (n + 1)

end A138610

/-! ## A138610.P12559479223685494256

`∩[A091236(n+1), A319927(n+1)]`
-/

namespace A138610.P12559479223685494256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319927 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138610.P12559479223685494256

namespace A138610

/-- `∩[A091236(n+1), A319927(n+1)]` -/
def P12559479223685494256.Spec : Prop :=
  ∀ n, (P12559479223685494256.a n : ℤ) = A138610 (n + 1)

end A138610

/-!
# A138611: 6^n mod 4^n.

The programs for A138611, the canonical program `A138611.P13583842029711008042` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138611 has offset 0).

The definition of A138611 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(6^n)%(4^n)` (program `A138611.P13583842029711008042`, by `A138611.P13583842029711008042.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138611.P13583842029711008042

`(6^n)%(4^n)`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A138611

/-- `(6^n)%(4^n)` -/
def P13583842029711008042.Spec : Prop :=
  ∀ n, (P13583842029711008042.a n : ℤ) = A138611 n

theorem P13583842029711008042.correct : P13583842029711008042.Spec := by
  intro n
  simp only [A138611]

end A138611

/-! ## A138611.P16171131123845880623

`2^n*A002380(n)`
-/

namespace A138611.P16171131123845880623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A002380 n

end

end A138611.P16171131123845880623

namespace A138611

/-- `2^n*A002380(n)` -/
def P16171131123845880623.Spec : Prop :=
  ∀ n, P16171131123845880623.a n = A138611 n

end A138611

/-! ## A138611.P1591890752092041702

`A002380(n)*A000079(n)`
-/

namespace A138611.P1591890752092041702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002380 n * A000079 n

end

end A138611.P1591890752092041702

namespace A138611

/-- `A002380(n)*A000079(n)` -/
def P1591890752092041702.Spec : Prop :=
  ∀ n, P1591890752092041702.a n = A138611 n

end A138611

/-! ## A138611.P813813312656001238

`A002380(n)*A155559(n)`
-/

namespace A138611.P813813312656001238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002380 n * A155559 n

end

end A138611.P813813312656001238

namespace A138611

/-- `A002380(n)*A155559(n)` -/
def P813813312656001238.Spec : Prop :=
  ∀ n, P813813312656001238.a n = A138611 n

end A138611

/-! ## A138611.P15970495964684051430

`A002380(n)*A171449(n)`
-/

namespace A138611.P15970495964684051430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002380 n * A171449 n

end

end A138611.P15970495964684051430

namespace A138611

/-- `A002380(n)*A171449(n)` -/
def P15970495964684051430.Spec : Prop :=
  ∀ n, P15970495964684051430.a n = A138611 n

end A138611

/-! ## A138611.P12076764211459661665

`A002380(n)*A171559(n)`
-/

namespace A138611.P12076764211459661665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002380 n * A171559 n

end

end A138611.P12076764211459661665

namespace A138611

/-- `A002380(n)*A171559(n)` -/
def P12076764211459661665.Spec : Prop :=
  ∀ n, P12076764211459661665.a n = A138611 n

end A138611

/-! ## A138611.P11557780907779394850

`A002380(n)*A011782(n+1)`
-/

namespace A138611.P11557780907779394850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002380 n * A011782 (n + 1)

end

end A138611.P11557780907779394850

namespace A138611

/-- `A002380(n)*A011782(n+1)` -/
def P11557780907779394850.Spec : Prop :=
  ∀ n, P11557780907779394850.a n = A138611 n

end A138611

/-! ## A138611.P9772751731347048015

`2*A002380(n)*A011782(n)`
-/

namespace A138611.P9772751731347048015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A002380 n * A011782 n)

end

end A138611.P9772751731347048015

namespace A138611

/-- `2*A002380(n)*A011782(n)` -/
def P9772751731347048015.Spec : Prop :=
  ∀ n, P9772751731347048015.a n = A138611 n

end A138611

/-! ## A138611.P9444309062570259488

`A002380(n)*A171869(n+4)`
-/

namespace A138611.P9444309062570259488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002380 n * A171869 (n + 4)

end

end A138611.P9444309062570259488

namespace A138611

/-- `A002380(n)*A171869(n+4)` -/
def P9444309062570259488.Spec : Prop :=
  ∀ n, P9444309062570259488.a n = A138611 n

end A138611

/-! ## A138611.P8927677463642702451

`A002380(n)/2*Δ[A126646(n)]`
-/

namespace A138611.P8927677463642702451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002380 n : ℚ) / 2 * (f1 (n + 1) - f1 n : ℚ)

end

end A138611.P8927677463642702451

namespace A138611

/-- `A002380(n)/2*Δ[A126646(n)]` -/
def P8927677463642702451.Spec : Prop :=
  ∀ n, P8927677463642702451.a n = (A138611 n : ℚ)

end A138611

/-! ## A138611.P14113521075842775981

`A002380(n)/2*record[A135530(n)]`
-/

namespace A138611.P14113521075842775981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135530 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002380 n : ℚ) / 2 * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)

end

end A138611.P14113521075842775981

namespace A138611

/-- `A002380(n)/2*record[A135530(n)]` -/
def P14113521075842775981.Spec : Prop :=
  ∀ n, P14113521075842775981.a n = (A138611 n : ℚ)

end A138611

/-! ## A138611.P2220032322459351799

`A002380(n)*A135530(2*n+1)`
-/

namespace A138611.P2220032322459351799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002380 n * A135530 (2 * n + 1)

end

end A138611.P2220032322459351799

namespace A138611

/-- `A002380(n)*A135530(2*n+1)` -/
def P2220032322459351799.Spec : Prop :=
  ∀ n, P2220032322459351799.a n = A138611 n

end A138611

/-! ## A138611.P8522966842937776525

`A002380(n)+A000225(n)*A002380(n)`
-/

namespace A138611.P8522966842937776525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002380 n + A000225 n * A002380 n

end

end A138611.P8522966842937776525

namespace A138611

/-- `A002380(n)+A000225(n)*A002380(n)` -/
def P8522966842937776525.Spec : Prop :=
  ∀ n, P8522966842937776525.a n = A138611 n

end A138611

/-! ## A138611.P816815894208519503

`A005061(n)-A065622(n)`
-/

namespace A138611.P816815894208519503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005061 n - A065622 n

end

end A138611.P816815894208519503

namespace A138611

/-- `A005061(n)-A065622(n)` -/
def P816815894208519503.Spec : Prop :=
  ∀ n, P816815894208519503.a n = A138611 n

end A138611

/-! ## A138611.P1102920416559847351

`A167762(2*n)-A065622(n)`
-/

namespace A138611.P1102920416559847351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167762 (2 * n) - A065622 n

end

end A138611.P1102920416559847351

namespace A138611

/-- `A167762(2*n)-A065622(n)` -/
def P1102920416559847351.Spec : Prop :=
  ∀ n, P1102920416559847351.a n = A138611 n

end A138611

/-! ## A138611.P10130555588956570628

`A000225(n)+and(A000225(n)², A063766(n))`
-/

namespace A138611.P10130555588956570628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + Int.land (A000225 n ^ 2) (A063766 n)

end

end A138611.P10130555588956570628

namespace A138611

/-- `A000225(n)+and(A000225(n)², A063766(n))` -/
def P10130555588956570628.Spec : Prop :=
  ∀ n, P10130555588956570628.a n = A138611 n

end A138611

/-! ## A138611.P3235560118144968005

`sqrt(A001019(n))%A000079(n)*A000079(n)`
-/

namespace A138611.P3235560118144968005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (A001019 n : ℝ))) (A000079 n) * A000079 n

end

end A138611.P3235560118144968005

namespace A138611

/-- `sqrt(A001019(n))%A000079(n)*A000079(n)` -/
def P3235560118144968005.Spec : Prop :=
  ∀ n, P3235560118144968005.a n = A138611 n

end A138611

/-!
# A138612: Permutation of natural numbers generated with the sieve algorithm described in the comment lines.

The programs for A138612, there is no canonical definition to state claims against.
-/

/-! ## A138612.P14549578020041701650

`fo[A166017(n+1)-1]+1`
-/

namespace A138612.P14549578020041701650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166017 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A138612.P14549578020041701650

/-! ## A138612.P15339218310664731579

`A304584(n)+A270643(A001006(n))`
-/

namespace A138612.P15339218310664731579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304584 n + A270643 (A001006 n).toNat

end

end A138612.P15339218310664731579

/-!
# A138613: a(n) = sigma_2(a(n-1)): sum of squares of divisors of a(n-1) with a(1)=2.

The programs for A138613, there is no canonical definition to state claims against.
-/

/-! ## A138613.P11341622902578865221

`A001157(a(n-1))` with `a(0)=2`
-/

namespace A138613.P11341622902578865221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A001157 (a (n - 1)).toNat

end

end A138613.P11341622902578865221

/-!
# A138614: Expansion of (2*x-1)*(x^2-x-1) / ( 1-2*x^2+2*x^4 ).

The programs for A138614, the canonical program `A138614.P14557296219035577538` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138614 has offset 0).

The definition of A138614 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x-3x^2+2x^3)/(1-2x^2+2x^4))` (program `A138614.P14557296219035577538`, by `A138614.P14557296219035577538.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138614.P14557296219035577538

`ogf((1-x-3x^2+2x^3)/(1-2x^2+2x^4))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A138614

/-- `ogf((1-x-3x^2+2x^3)/(1-2x^2+2x^4))` -/
def P14557296219035577538.Spec : Prop :=
  ∀ n, P14557296219035577538.a n = A138614 n

theorem P14557296219035577538.correct : P14557296219035577538.Spec := by
  intro n
  simp only [A138614]

end A138614

/-! ## A138614.P16444557196922960541

`A138232(n)-A138231(n)`
-/

namespace A138614.P16444557196922960541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138232 n - A138231 n

end

end A138614.P16444557196922960541

namespace A138614

/-- `A138232(n)-A138231(n)` -/
def P16444557196922960541.Spec : Prop :=
  ∀ n, P16444557196922960541.a n = A138614 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16444557196922960541.correct : P16444557196922960541.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A138614, Nat.add_sub_cancel, A138614.P16444557196922960541.a, A138614.P14557296219035577538.a, A138231, A138231.P7497834536378262550.a, A138232, A138232.P12341274772574374079.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, -3, 2] [1, 0, -2, 0, 2] [1] [1, 0, -2, 0, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A138614

/-! ## A138614.P10707672986552750655

`A138231(n+1)-2*A138231(n)`
-/

namespace A138614.P10707672986552750655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138231 (n + 1) - 2 * A138231 n

end

end A138614.P10707672986552750655

namespace A138614

/-- `A138231(n+1)-2*A138231(n)` -/
def P10707672986552750655.Spec : Prop :=
  ∀ n, P10707672986552750655.a n = A138614 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10707672986552750655.correct : P10707672986552750655.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A138614, Nat.add_sub_cancel, A138614.P10707672986552750655.a, A138614.P14557296219035577538.a, A138231, A138231.P7497834536378262550.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, -3, 2] [1, 0, -2, 0, 2] [1] [1, 0, -2, 0, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A138614

/-! ## A138614.P17353912476818928527

`2*(a(n-2)-a(n-4))` with `a(0)=1, a(1)=-1, a(2)=-1, a(3)=0`
-/

namespace A138614.P17353912476818928527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, -1, 0] fun n a =>
  2 * (a (n - 2) - a (n - 4))

end

end A138614.P17353912476818928527

namespace A138614

/-- `2*(a(n-2)-a(n-4))` -/
def P17353912476818928527.Spec : Prop :=
  ∀ n, P17353912476818928527.a n = A138614 n

/-- Found by the tactic `generating_function`. -/
theorem P17353912476818928527.correct : P17353912476818928527.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A138614, Nat.add_sub_cancel, A138614.P17353912476818928527.a, A138614.P14557296219035577538.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A138614

/-! ## A138614.P8518459342995826399

`A138231(A165754(n))-A138231(n)`
-/

namespace A138614.P8518459342995826399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138231 (A165754 n).toNat - A138231 n

end

end A138614.P8518459342995826399

namespace A138614

/-- `A138231(A165754(n))-A138231(n)` -/
def P8518459342995826399.Spec : Prop :=
  ∀ n, P8518459342995826399.a n = A138614 n

end A138614

/-! ## A138614.P18045199682622186168

`Δ[A138231(A025480(2*n))]-A138231(n)`
-/

namespace A138614.P18045199682622186168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138231 (A025480 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A138231 n

end

end A138614.P18045199682622186168

namespace A138614

/-- `Δ[A138231(A025480(2*n))]-A138231(n)` -/
def P18045199682622186168.Spec : Prop :=
  ∀ n, P18045199682622186168.a n = A138614 n

end A138614

/-! ## A138614.P1764070850658668224

`Δ[A138232(n+1)+A138231(n+3)]`
-/

namespace A138614.P1764070850658668224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138232 (n + 1) + A138231 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A138614.P1764070850658668224

namespace A138614

/-- `Δ[A138232(n+1)+A138231(n+3)]` -/
def P1764070850658668224.Spec : Prop :=
  ∀ n, P1764070850658668224.a n = A138614 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1764070850658668224.correct : P1764070850658668224.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A138614, Nat.add_sub_cancel, A138614.P1764070850658668224.f1, A138614.P1764070850658668224.a, A138614.P14557296219035577538.a, A138231, A138231.P7497834536378262550.a, A138232, A138232.P12341274772574374079.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, -3, 2] [1, 0, -2, 0, 2] [1] [1, 0, -2, 0, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A138614

/-! ## A138614.P15807918912925952270

`A138232(n+3)+Δ[A138232(n+1)]`
-/

namespace A138614.P15807918912925952270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138232 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138232 (n + 3) + (f1 (n + 1) - f1 n)

end

end A138614.P15807918912925952270

namespace A138614

/-- `A138232(n+3)+Δ[A138232(n+1)]` -/
def P15807918912925952270.Spec : Prop :=
  ∀ n, P15807918912925952270.a n = A138614 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15807918912925952270.correct : P15807918912925952270.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A138614, Nat.add_sub_cancel, A138614.P15807918912925952270.f1, A138614.P15807918912925952270.a, A138614.P14557296219035577538.a, A138232, A138232.P12341274772574374079.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, -3, 2] [1, 0, -2, 0, 2] [1] [1, 0, -2, 0, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A138614

/-!
# A138615: Numbers of the form n^4 - m^2, where 0 < m < n^2.

The programs for A138615, there is no canonical definition to state claims against.
-/

/-! ## A138615.P1241533588187898972

`A177988(comp[A278041(2*n)]+2)`
-/

namespace A138615.P1241533588187898972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278041 (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177988 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2)

end

end A138615.P1241533588187898972

/-! ## A138615.P454031991143473314

`filter[A177988(n+2), A370598(#)]`
-/

namespace A138615.P454031991143473314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177988 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370598 (f1 j).toNat = 1) n)

end

end A138615.P454031991143473314

/-!
# A138616: a(n) = 7^n mod 2^n.

The programs for A138616, the canonical program `A138616.P246724273636561840` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138616 has offset 0).

The definition of A138616 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7^n)%(2^n)` (program `A138616.P246724273636561840`, by `A138616.P246724273636561840.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138616.P246724273636561840

`(7^n)%(2^n)`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A138616

/-- `(7^n)%(2^n)` -/
def P246724273636561840.Spec : Prop :=
  ∀ n, (P246724273636561840.a n : ℤ) = A138616 n

theorem P246724273636561840.correct : P246724273636561840.Spec := by
  intro n
  simp only [A138616]

end A138616

/-! ## A138616.P13520087295085323908

`and(A000225(n), A138654(n))`
-/

namespace A138616.P13520087295085323908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000225 n) (A138654 n)

end

end A138616.P13520087295085323908

namespace A138616

/-- `and(A000225(n), A138654(n))` -/
def P13520087295085323908.Spec : Prop :=
  ∀ n, P13520087295085323908.a n = A138616 n

end A138616

/-! ## A138616.P2602261934627035822

`and(A099393(n), A138654(n))`
-/

namespace A138616.P2602261934627035822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A099393 n) (A138654 n)

end

end A138616.P2602261934627035822

namespace A138616

/-- `and(A099393(n), A138654(n))` -/
def P2602261934627035822.Spec : Prop :=
  ∀ n, P2602261934627035822.a n = A138616 n

end A138616

/-! ## A138616.P8165397744613394813

`and(A138654(n), A255047(n))`
-/

namespace A138616.P8165397744613394813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A138654 n) (A255047 n)

end

end A138616.P8165397744613394813

namespace A138616

/-- `and(A138654(n), A255047(n))` -/
def P8165397744613394813.Spec : Prop :=
  ∀ n, P8165397744613394813.a n = A138616 n

end A138616

/-! ## A138616.P373237049604118810

`and(A092431(n+1), A138654(n))`
-/

namespace A138616.P373237049604118810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A092431 (n + 1)) (A138654 n)

end

end A138616.P373237049604118810

namespace A138616

/-- `and(A092431(n+1), A138654(n))` -/
def P373237049604118810.Spec : Prop :=
  ∀ n, P373237049604118810.a n = A138616 n

end A138616

/-! ## A138616.P5279280175808528332

`and(2^n-1, 7^n)`
-/

namespace A138616.P5279280175808528332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((2 ^ n : ℤ) - 1) (7 ^ n : ℤ)

end

end A138616.P5279280175808528332

namespace A138616

/-- `and(2^n-1, 7^n)` -/
def P5279280175808528332.Spec : Prop :=
  ∀ n, P5279280175808528332.a n = A138616 n

end A138616

/-! ## A138616.P9372747828256791206

`and(∑[2^n], A109808(n+1))/2`
-/

namespace A138616.P9372747828256791206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A109808 (n + 1)) : ℚ) / 2

end

end A138616.P9372747828256791206

namespace A138616

/-- `and(∑[2^n], A109808(n+1))/2` -/
def P9372747828256791206.Spec : Prop :=
  ∀ n, P9372747828256791206.a n = (A138616 n : ℚ)

end A138616

/-!
# A138617: a(n) = 7^n mod 3^n.

The programs for A138617, the canonical program `A138617.P1771556776334823177` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138617 has offset 0).

The definition of A138617 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7^n)%(3^n)` (program `A138617.P1771556776334823177`, by `A138617.P1771556776334823177.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138617.P1771556776334823177

`(7^n)%(3^n)`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A138617

/-- `(7^n)%(3^n)` -/
def P1771556776334823177.Spec : Prop :=
  ∀ n, (P1771556776334823177.a n : ℤ) = A138617 n

theorem P1771556776334823177.correct : P1771556776334823177.Spec := by
  intro n
  simp only [A138617]

end A138617

/-! ## A138617.P11751883957390255317

`A024076(n)%A000244(n)+n`
-/

namespace A138617.P11751883957390255317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A024076 n) (A000244 n) + (n : ℤ)

end

end A138617.P11751883957390255317

namespace A138617

/-- `A024076(n)%A000244(n)+n` -/
def P11751883957390255317.Spec : Prop :=
  ∀ n, P11751883957390255317.a n = A138617 n

end A138617

/-! ## A138617.P15612736568149789658

`A103458(n)%(A103453(n)+1)-1`
-/

namespace A138617.P15612736568149789658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A103458 n) (A103453 n + 1) - 1

end

end A138617.P15612736568149789658

namespace A138617

/-- `A103458(n)%(A103453(n)+1)-1` -/
def P15612736568149789658.Spec : Prop :=
  ∀ n, P15612736568149789658.a n = A138617 n

end A138617

/-! ## A138617.P2133950435268319521

`A000420(n)-A000244(n)*A094975(n)`
-/

namespace A138617.P2133950435268319521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 n - A000244 n * A094975 n

end

end A138617.P2133950435268319521

namespace A138617

/-- `A000420(n)-A000244(n)*A094975(n)` -/
def P2133950435268319521.Spec : Prop :=
  ∀ n, P2133950435268319521.a n = A138617 n

end A138617

/-!
# A138618: Triangle of exponentials of Mangoldt function M(n) read by rows, in which row products give the natural numbers.

The programs for A138618, the canonical program `A138618.P17518203585378134010` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138618 has offset 1).

The definition of A138618 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138618.P721262594289931832

`∏{d}[A140256(1+n), #]`
-/

namespace A138618.P721262594289931832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140256 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A138618.P721262594289931832

namespace A138618

/-- `∏{d}[A140256(1+n), #]` -/
def P721262594289931832.Spec : Prop :=
  ∀ n, (P721262594289931832.a n : ℤ) = A138618 (n + 1)

end A138618

/-! ## A138618.P15902904222528593871

`∏{d}[A141700(1+n), #]`
-/

namespace A138618.P15902904222528593871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141700 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A138618.P15902904222528593871

namespace A138618

/-- `∏{d}[A141700(1+n), #]` -/
def P15902904222528593871.Spec : Prop :=
  ∀ n, (P15902904222528593871.a n : ℤ) = A138618 (n + 1)

end A138618

/-! ## A138618.P13354029287044386932

`∏{p}[A054372(n+1), #]`
-/

namespace A138618.P13354029287044386932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054372 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A138618.P13354029287044386932

namespace A138618

/-- `∏{p}[A054372(n+1), #]` -/
def P13354029287044386932.Spec : Prop :=
  ∀ n, (P13354029287044386932.a n : ℤ) = A138618 (n + 1)

end A138618

/-! ## A138618.P8420711738843647238

`floor(3*A140256(n+1)/π)+1`
-/

namespace A138618.P8420711738843647238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * A140256 (n + 1) : ℝ) / Real.pi⌋ + 1

end

end A138618.P8420711738843647238

namespace A138618

/-- `floor(3*A140256(n+1)/π)+1` -/
def P8420711738843647238.Spec : Prop :=
  ∀ n, P8420711738843647238.a n = A138618 (n + 1)

end A138618

/-! ## A138618.P12346725343504567187

`A014963(A051537(n+1))`
-/

namespace A138618.P12346725343504567187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A051537 (n + 1)).toNat

end

end A138618.P12346725343504567187

namespace A138618

/-- `A014963(A051537(n+1))` -/
def P12346725343504567187.Spec : Prop :=
  ∀ n, P12346725343504567187.a n = A138618 (n + 1)

end A138618

/-! ## A138618.P17518203585378134010

`A072211(A085383(n+1))`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138618

/-- `A072211(A085383(n+1))` -/
def P17518203585378134010.Spec : Prop :=
  ∀ n, P17518203585378134010.a n = A138618 (n + 1)

theorem P17518203585378134010.correct : P17518203585378134010.Spec := by
  intro n
  simp only [A138618, Nat.add_sub_cancel]

end A138618

/-! ## A138618.P11302995695348569152

`A028310(A140256(n+1))`
-/

namespace A138618.P11302995695348569152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A140256 (n + 1)).toNat

end

end A138618.P11302995695348569152

namespace A138618

/-- `A028310(A140256(n+1))` -/
def P11302995695348569152.Spec : Prop :=
  ∀ n, P11302995695348569152.a n = A138618 (n + 1)

end A138618

/-! ## A138618.P554053896275975090

`A029579(A141700(n+1))`
-/

namespace A138618.P554053896275975090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 (A141700 (n + 1)).toNat

end

end A138618.P554053896275975090

namespace A138618

/-- `A029579(A141700(n+1))` -/
def P554053896275975090.Spec : Prop :=
  ∀ n, P554053896275975090.a n = A138618 (n + 1)

end A138618

/-! ## A138618.P1437011481582050972

`∏{p}[A140256(n+1), A006530(#)]`
-/

namespace A138618.P1437011481582050972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140256 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A006530 p

end

end A138618.P1437011481582050972

namespace A138618

/-- `∏{p}[A140256(n+1), A006530(#)]` -/
def P1437011481582050972.Spec : Prop :=
  ∀ n, P1437011481582050972.a n = A138618 (n + 1)

end A138618

/-! ## A138618.P14448729901681665809

`∏{p}[A141700(n+1), A006530(#)]`
-/

namespace A138618.P14448729901681665809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141700 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A006530 p

end

end A138618.P14448729901681665809

namespace A138618

/-- `∏{p}[A141700(n+1), A006530(#)]` -/
def P14448729901681665809.Spec : Prop :=
  ∀ n, P14448729901681665809.a n = A138618 (n + 1)

end A138618

/-! ## A138618.P1904653529310101787

`∏{p}[A140256(n+1), A020639(#)]`
-/

namespace A138618.P1904653529310101787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140256 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A020639 p

end

end A138618.P1904653529310101787

namespace A138618

/-- `∏{p}[A140256(n+1), A020639(#)]` -/
def P1904653529310101787.Spec : Prop :=
  ∀ n, P1904653529310101787.a n = A138618 (n + 1)

end A138618

/-! ## A138618.P3850643719745248056

`A140256(C(A140256(n+1), 2)+1)`
-/

namespace A138618.P3850643719745248056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140256 (Nat.choose (A140256 (n + 1)).toNat 2 + 1)

end

end A138618.P3850643719745248056

namespace A138618

/-- `A140256(C(A140256(n+1), 2)+1)` -/
def P3850643719745248056.Spec : Prop :=
  ∀ n, P3850643719745248056.a n = A138618 (n + 1)

end A138618

/-! ## A138618.P15973985127094584364

`gcd(A140256(n+1), A155031(n+1))`
-/

namespace A138618.P15973985127094584364
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A140256 (n + 1)) (A155031 (n + 1))

end

end A138618.P15973985127094584364

namespace A138618

/-- `gcd(A140256(n+1), A155031(n+1))` -/
def P15973985127094584364.Spec : Prop :=
  ∀ n, (P15973985127094584364.a n : ℤ) = A138618 (n + 1)

end A138618

/-! ## A138618.P13885844483640282410

`A006530(A054372(n+1)+A000005(8*n+9)%2)`
-/

namespace A138618.P13885844483640282410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A054372 (n + 1) + Int.tmod (A000005 (8 * n + 9)) 2).toNat

end

end A138618.P13885844483640282410

namespace A138618

/-- `A006530(A054372(n+1)+A000005(8*n+9)%2)` -/
def P13885844483640282410.Spec : Prop :=
  ∀ n, P13885844483640282410.a n = A138618 (n + 1)

end A138618

/-!
# A138619: Number of permutations of length n which are contained in a pin sequence.

The programs for A138619, the canonical program `A138619.P9564816341333764354` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138619 has offset 1).

The definition of A138619 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A138619.P9564816341333764354

`ogf((1-6x+9x^2-12x^3+4x^4+20x^5-8x^6)/(1-8x+19x^2-26x^3+14x^4-12x^5-8x^6+20x^7-8x^8))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A138619

/-- `ogf((1-6x+9x^2-12x^3+4x^4+20x^5-8x^6)/(1-8x+19x^2-26x^3+14x^4-12x^5-8x^6+20x^7-8x^8))` -/
def P9564816341333764354.Spec : Prop :=
  ∀ n, P9564816341333764354.a n = A138619 (n + 1)

theorem P9564816341333764354.correct : P9564816341333764354.Spec := by
  intro n
  simp only [A138619, Nat.add_sub_cancel]

end A138619

/-! ## A138619.P7349503641126601676

`A302492(A150288(n))`
-/

namespace A138619.P7349503641126601676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302492 (A150288 n).toNat

end

end A138619.P7349503641126601676

namespace A138619

/-- `A302492(A150288(n))` -/
def P7349503641126601676.Spec : Prop :=
  ∀ n, P7349503641126601676.a n = A138619 (n + 1)

end A138619

/-!
# A138620: Nonnegative integers n such that 12*n-1 is prime.

The programs for A138620, the canonical program `A138620.P17923396051978070447` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138620 has offset 1).

The definition of A138620 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138620.P1988378907035691933

`A167057(1+n)+1`
-/

namespace A138620.P1988378907035691933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167057 (1 + n) + 1

end

end A138620.P1988378907035691933

namespace A138620

/-- `A167057(1+n)+1` -/
def P1988378907035691933.Spec : Prop :=
  ∀ n, P1988378907035691933.a n = A138620 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1988378907035691933.correct : P1988378907035691933.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138620] [A138620.P1988378907035691933.a, A138620.P17923396051978070447.a] [A068231, A068231.P17213326245537033468.f1, A068231.P17213326245537033468.a, A167057, A167057.P16324188252696382236.a]

end A138620

/-! ## A138620.P17923396051978070447

`ceil(A068231(n+1)/12)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138620

/-- `ceil(A068231(n+1)/12)` -/
def P17923396051978070447.Spec : Prop :=
  ∀ n, P17923396051978070447.a n = A138620 (n + 1)

theorem P17923396051978070447.correct : P17923396051978070447.Spec := by
  intro n
  simp only [A138620, Nat.add_sub_cancel]

end A138620

/-! ## A138620.P13889215192306382106

`round(A068231(1+n)/12)`
-/

namespace A138620.P13889215192306382106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A068231 (1 + n) : ℚ) / 12)

end

end A138620.P13889215192306382106

namespace A138620

/-- `round(A068231(1+n)/12)` -/
def P13889215192306382106.Spec : Prop :=
  ∀ n, P13889215192306382106.a n = A138620 (n + 1)

end A138620

/-! ## A138620.P7500710993287515485

`record[gcd(n+1, A295012(n+1))]`
-/

namespace A138620.P7500710993287515485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A295012 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138620.P7500710993287515485

namespace A138620

/-- `record[gcd(n+1, A295012(n+1))]` -/
def P7500710993287515485.Spec : Prop :=
  ∀ n, (P7500710993287515485.a n : ℤ) = A138620 (n + 1)

end A138620

/-! ## A138620.P12819025408396711260

`record[A024898(n+1)/A020639(A024898(n+1))]`
-/

namespace A138620.P12819025408396711260
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024898 (n + 1) : ℚ) / (A020639 (A024898 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138620.P12819025408396711260

namespace A138620

/-- `record[A024898(n+1)/A020639(A024898(n+1))]` -/
def P12819025408396711260.Spec : Prop :=
  ∀ n, P12819025408396711260.a n = (A138620 (n + 1) : ℚ)

end A138620

/-! ## A138620.P3247436710724036256

`eq[0, A294614(n+1)]+1`
-/

namespace A138620.P3247436710724036256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294614 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A138620.P3247436710724036256

namespace A138620

/-- `eq[0, A294614(n+1)]+1` -/
def P3247436710724036256.Spec : Prop :=
  ∀ n, (P3247436710724036256.a n : ℤ) = A138620 (n + 1)

end A138620

/-! ## A138620.P14757741039270341266

`A260295(A167057(n+1))`
-/

namespace A138620.P14757741039270341266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260295 (A167057 (n + 1)).toNat

end

end A138620.P14757741039270341266

namespace A138620

/-- `A260295(A167057(n+1))` -/
def P14757741039270341266.Spec : Prop :=
  ∀ n, P14757741039270341266.a n = A138620 (n + 1)

end A138620

/-! ## A138620.P2571374309943668825

`A116563(A160593(n+1))`
-/

namespace A138620.P2571374309943668825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116563 (A160593 (n + 1)).toNat

end

end A138620.P2571374309943668825

namespace A138620

/-- `A116563(A160593(n+1))` -/
def P2571374309943668825.Spec : Prop :=
  ∀ n, P2571374309943668825.a n = A138620 (n + 1)

end A138620

/-! ## A138620.P16013089099665564401

`eq[1, A001222(abs(1-12*n))]`
-/

namespace A138620.P16013089099665564401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 |1 - (12 * n : ℤ)|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138620.P16013089099665564401

namespace A138620

/-- `eq[1, A001222(abs(1-12*n))]` -/
def P16013089099665564401.Spec : Prop :=
  ∀ n, (P16013089099665564401.a n : ℤ) = A138620 (n + 1)

end A138620

/-! ## A138620.P12978527300917244585

`eq[2, A000005(abs(1-12*n))]`
-/

namespace A138620.P12978527300917244585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 |1 - (12 * n : ℤ)|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138620.P12978527300917244585

namespace A138620

/-- `eq[2, A000005(abs(1-12*n))]` -/
def P12978527300917244585.Spec : Prop :=
  ∀ n, (P12978527300917244585.a n : ℤ) = A138620 (n + 1)

end A138620

/-! ## A138620.P17527654745387008129

`eq[1, A001222(12*n+11)]+1`
-/

namespace A138620.P17527654745387008129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (12 * n + 11)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A138620.P17527654745387008129

namespace A138620

/-- `eq[1, A001222(12*n+11)]+1` -/
def P17527654745387008129.Spec : Prop :=
  ∀ n, (P17527654745387008129.a n : ℤ) = A138620 (n + 1)

end A138620

/-! ## A138620.P13734983633740557486

`record[(n+1)*A101264(6*n+5)]`
-/

namespace A138620.P13734983633740557486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A101264 (6 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138620.P13734983633740557486

namespace A138620

/-- `record[(n+1)*A101264(6*n+5)]` -/
def P13734983633740557486.Spec : Prop :=
  ∀ n, P13734983633740557486.a n = A138620 (n + 1)

end A138620

/-! ## A138620.P14994391428290467423

`lt[A000005(A017629(n)+2), 3]+1`
-/

namespace A138620.P14994391428290467423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A017629 n + 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A138620.P14994391428290467423

namespace A138620

/-- `lt[A000005(A017629(n)+2), 3]+1` -/
def P14994391428290467423.Spec : Prop :=
  ∀ n, (P14994391428290467423.a n : ℤ) = A138620 (n + 1)

end A138620

/-! ## A138620.P359021354818024148

`lt[A000005(A017377(n)+n+n+2), 3]+1`
-/

namespace A138620.P359021354818024148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A017377 n + (n : ℤ) + (n + 2 : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A138620.P359021354818024148

namespace A138620

/-- `lt[A000005(A017377(n)+n+n+2), 3]+1` -/
def P359021354818024148.Spec : Prop :=
  ∀ n, (P359021354818024148.a n : ℤ) = A138620 (n + 1)

end A138620

/-! ## A138620.P968324299599411574

`lt[A017605(n), A000010(A017653(n))]+1`
-/

namespace A138620.P968324299599411574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017605 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A017653 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A138620.P968324299599411574

namespace A138620

/-- `lt[A017605(n), A000010(A017653(n))]+1` -/
def P968324299599411574.Spec : Prop :=
  ∀ n, (P968324299599411574.a n : ℤ) = A138620 (n + 1)

end A138620

/-! ## A138620.P568656502781072792

`eq[1, A046645(12*n+11)]+1`
-/

namespace A138620.P568656502781072792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046645 (12 * n + 11)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A138620.P568656502781072792

namespace A138620

/-- `eq[1, A046645(12*n+11)]+1` -/
def P568656502781072792.Spec : Prop :=
  ∀ n, (P568656502781072792.a n : ℤ) = A138620 (n + 1)

end A138620

/-! ## A138620.P6630403901536584369

`lt[A098098(A005408(n)), 2*(n+2)]+1`
-/

namespace A138620.P6630403901536584369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098098 (A005408 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A138620.P6630403901536584369

namespace A138620

/-- `lt[A098098(A005408(n)), 2*(n+2)]+1` -/
def P6630403901536584369.Spec : Prop :=
  ∀ n, (P6630403901536584369.a n : ℤ) = A138620 (n + 1)

end A138620

/-! ## A138620.P10650699579281877978

`lt[A001222(A016945(2*n+1)+2), 2]+1`
-/

namespace A138620.P10650699579281877978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A016945 (2 * n + 1) + 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A138620.P10650699579281877978

namespace A138620

/-- `lt[A001222(A016945(2*n+1)+2), 2]+1` -/
def P10650699579281877978.Spec : Prop :=
  ∀ n, (P10650699579281877978.a n : ℤ) = A138620 (n + 1)

end A138620

/-! ## A138620.P14243009857745503075

`eq[1, A121561(A008458(2*n))]`
-/

namespace A138620.P14243009857745503075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121561 (A008458 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138620.P14243009857745503075

namespace A138620

/-- `eq[1, A121561(A008458(2*n))]` -/
def P14243009857745503075.Spec : Prop :=
  ∀ n, (P14243009857745503075.a n : ℤ) = A138620 (n + 1)

end A138620

/-! ## A138620.P5631098948398176205

`A001617(A068231(n+1))`
-/

namespace A138620.P5631098948398176205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001617 (A068231 (n + 1)).toNat

end

end A138620.P5631098948398176205

namespace A138620

/-- `A001617(A068231(n+1))` -/
def P5631098948398176205.Spec : Prop :=
  ∀ n, P5631098948398176205.a n = A138620 (n + 1)

end A138620

/-!
# A138621: a(1)=2. For n >=2, a(n) = p(n) *(floor(a(n-1)/p(n)) +2), where p(n) is the n-th prime.

The programs for A138621, the canonical program `A138621.P6232032402828798630` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138621 has offset 1).

The definition of A138621 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+1)*(floor(a(n-1)/A000040(n+1))+2)` (program `A138621.P6232032402828798630`, by `A138621.P6232032402828798630.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138621.P6232032402828798630

`A000040(n+1)*(floor(a(n-1)/A000040(n+1))+2)` with `a(0)=2`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138621

/-- `A000040(n+1)*(floor(a(n-1)/A000040(n+1))+2)` -/
def P6232032402828798630.Spec : Prop :=
  ∀ n, P6232032402828798630.a n = A138621 (n + 1)

theorem P6232032402828798630.correct : P6232032402828798630.Spec := by
  intro n
  simp only [A138621, Nat.add_sub_cancel]

end A138621

/-! ## A138621.P7780045951817954855

`A000040(n+1)*A090529(floor(5*2^(n-2)))`
-/

namespace A138621.P7780045951817954855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A090529 ⌊5 * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)⌋.toNat

end

end A138621.P7780045951817954855

namespace A138621

/-- `A000040(n+1)*A090529(floor(5*2^(n-2)))` -/
def P7780045951817954855.Spec : Prop :=
  ∀ n, P7780045951817954855.a n = A138621 (n + 1)

end A138621

/-! ## A138621.P14020108370326440457

`A000040(n+1)*A100678(A110436(n+1))`
-/

namespace A138621.P14020108370326440457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A100678 (A110436 (n + 1)).toNat

end

end A138621.P14020108370326440457

namespace A138621

/-- `A000040(n+1)*A100678(A110436(n+1))` -/
def P14020108370326440457.Spec : Prop :=
  ∀ n, P14020108370326440457.a n = A138621 (n + 1)

end A138621

/-! ## A138621.P5167462575239015500

`A000040(n+1)*A358372(A275972(2*(n+1)))`
-/

namespace A138621.P5167462575239015500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A358372 (A275972 (2 * (n + 1))).toNat

end

end A138621.P5167462575239015500

namespace A138621

/-- `A000040(n+1)*A358372(A275972(2*(n+1)))` -/
def P5167462575239015500.Spec : Prop :=
  ∀ n, P5167462575239015500.a n = A138621 (n + 1)

end A138621

/-! ## A138621.P15543948499635303357

`A000040(n+1)*A130147(A297187(n))`
-/

namespace A138621.P15543948499635303357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A130147 (A297187 n).toNat

end

end A138621.P15543948499635303357

namespace A138621

/-- `A000040(n+1)*A130147(A297187(n))` -/
def P15543948499635303357.Spec : Prop :=
  ∀ n, P15543948499635303357.a n = A138621 (n + 1)

end A138621

/-!
# A138622: Nonnegative integers k such that 14*k-1 is prime.

The programs for A138622, the canonical program `A138622.P15762721331541914968` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138622 has offset 1).

The definition of A138622 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138622.P15762721331541914968

`ceil(A024900(1+n)/2)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A138622

/-- `ceil(A024900(1+n)/2)` -/
def P15762721331541914968.Spec : Prop :=
  ∀ n, P15762721331541914968.a n = A138622 (n + 1)

theorem P15762721331541914968.correct : P15762721331541914968.Spec := by
  intro n
  simp only [A138622, Nat.add_sub_cancel]

end A138622

/-! ## A138622.P2465701761458107496

`round(A024900(n+1)/2)`
-/

namespace A138622.P2465701761458107496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A024900 (n + 1) : ℚ) / 2)

end

end A138622.P2465701761458107496

namespace A138622

/-- `round(A024900(n+1)/2)` -/
def P2465701761458107496.Spec : Prop :=
  ∀ n, P2465701761458107496.a n = A138622 (n + 1)

end A138622

/-! ## A138622.P2744586286622001645

`(A045473(n+1)+1)/14`
-/

namespace A138622.P2744586286622001645
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045473 (n + 1) + 1 : ℚ) / 14

end

end A138622.P2744586286622001645

namespace A138622

/-- `(A045473(n+1)+1)/14` -/
def P2744586286622001645.Spec : Prop :=
  ∀ n, P2744586286622001645.a n = (A138622 (n + 1) : ℚ)

end A138622

/-! ## A138622.P4995438964916323075

`A108601(n+1)/2-65`
-/

namespace A138622.P4995438964916323075
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108601 (n + 1) : ℚ) / 2 - 65

end

end A138622.P4995438964916323075

namespace A138622

/-- `A108601(n+1)/2-65` -/
def P4995438964916323075.Spec : Prop :=
  ∀ n, P4995438964916323075.a n = (A138622 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4995438964916323075.correct : P4995438964916323075.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138622] [A138622.P4995438964916323075.a, A138622.P15762721331541914968.a] [A024900, A024900.P16158529172735019555.a, A108601, A108601.P12200663281726762755.a, A045473, A045473.P1625346727549730232.a, A045464, A045464.P2558349737237634099.f1, A045464.P2558349737237634099.a]

end A138622

/-! ## A138622.P10107534179555384457

`(eq[1, A001222(7*n+6)]+1)/2`
-/

namespace A138622.P10107534179555384457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (7 * n + 6)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1 : ℚ) / 2

end

end A138622.P10107534179555384457

namespace A138622

/-- `(eq[1, A001222(7*n+6)]+1)/2` -/
def P10107534179555384457.Spec : Prop :=
  ∀ n, P10107534179555384457.a n = (A138622 (n + 1) : ℚ)

end A138622

/-! ## A138622.P17032137270382580872

`(eq[2, A000005(5*(n+1)+2*n+1)]+1)/2`
-/

namespace A138622.P17032137270382580872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (5 * (n + 1) + (2 * n + 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1 : ℚ) / 2

end

end A138622.P17032137270382580872

namespace A138622

/-- `(eq[2, A000005(5*(n+1)+2*n+1)]+1)/2` -/
def P17032137270382580872.Spec : Prop :=
  ∀ n, P17032137270382580872.a n = (A138622 (n + 1) : ℚ)

end A138622

/-! ## A138622.P5376243723931794758

`lt[A001222(A008595(n+1)+n), 2]+1`
-/

namespace A138622.P5376243723931794758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A008595 (n + 1) + (n : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A138622.P5376243723931794758

namespace A138622

/-- `lt[A001222(A008595(n+1)+n), 2]+1` -/
def P5376243723931794758.Spec : Prop :=
  ∀ n, (P5376243723931794758.a n : ℤ) = A138622 (n + 1)

end A138622

/-! ## A138622.P11171151174416719014

`A000463(A024900(n+1))`
-/

namespace A138622.P11171151174416719014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A024900 (n + 1)).toNat

end

end A138622.P11171151174416719014

namespace A138622

/-- `A000463(A024900(n+1))` -/
def P11171151174416719014.Spec : Prop :=
  ∀ n, P11171151174416719014.a n = A138622 (n + 1)

end A138622

/-! ## A138622.P12859916038390904357

`A246277(eq[2, A000005(abs(n+1-8*n))])`
-/

namespace A138622.P12859916038390904357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 |(n + 1 : ℤ) - (8 * n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246277 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A138622.P12859916038390904357

namespace A138622

/-- `A246277(eq[2, A000005(abs(n+1-8*n))])` -/
def P12859916038390904357.Spec : Prop :=
  ∀ n, P12859916038390904357.a n = A138622 (n + 1)

end A138622

/-! ## A138622.P14673931997669267069

`(lt[A001222(A016969(n)+n+1), 2]+1)/2`
-/

namespace A138622.P14673931997669267069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A016969 n + (n + 1 : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1 : ℚ) / 2

end

end A138622.P14673931997669267069

namespace A138622

/-- `(lt[A001222(A016969(n)+n+1), 2]+1)/2` -/
def P14673931997669267069.Spec : Prop :=
  ∀ n, P14673931997669267069.a n = (A138622 (n + 1) : ℚ)

end A138622

/-! ## A138622.P7885718872346407355

`eq[2, A278223(7*(n+1))]+1`
-/

namespace A138622.P7885718872346407355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278223 (7 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A138622.P7885718872346407355

namespace A138622

/-- `eq[2, A278223(7*(n+1))]+1` -/
def P7885718872346407355.Spec : Prop :=
  ∀ n, (P7885718872346407355.a n : ℤ) = A138622 (n + 1)

end A138622

/-! ## A138622.P1577522109115236055

`eq[1, A175078(14*n+1)]`
-/

namespace A138622.P1577522109115236055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (14 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138622.P1577522109115236055

namespace A138622

/-- `eq[1, A175078(14*n+1)]` -/
def P1577522109115236055.Spec : Prop :=
  ∀ n, (P1577522109115236055.a n : ℤ) = A138622 (n + 1)

end A138622

/-! ## A138622.P4799988950628519703

`eq[2, A001222(Δ[(7*n+3)²])]+1`
-/

namespace A138622.P4799988950628519703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (7 * n + 3) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ((f3 (n + 1) : ℤ) - (f3 n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A138622.P4799988950628519703

namespace A138622

/-- `eq[2, A001222(Δ[(7*n+3)²])]+1` -/
def P4799988950628519703.Spec : Prop :=
  ∀ n, (P4799988950628519703.a n : ℤ) = A138622 (n + 1)

end A138622

/-! ## A138622.P15772190083321956790

`A106615(p?[7*n-1]+1)`
-/

namespace A138622.P15772190083321956790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106615 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1).toNat

end

end A138622.P15772190083321956790

namespace A138622

/-- `A106615(p?[7*n-1]+1)` -/
def P15772190083321956790.Spec : Prop :=
  ∀ n, P15772190083321956790.a n = A138622 (n + 1)

end A138622

/-! ## A138622.P9618279450618591007

`A008617(A045473(n+1))`
-/

namespace A138622.P9618279450618591007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008617 (A045473 (n + 1)).toNat

end

end A138622.P9618279450618591007

namespace A138622

/-- `A008617(A045473(n+1))` -/
def P9618279450618591007.Spec : Prop :=
  ∀ n, P9618279450618591007.a n = A138622 (n + 1)

end A138622

/-!
# A138623: Primes congruent to 5 mod 17.

The programs for A138623, the canonical program `A138623.P14695164853864982315` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138623 has offset 1).

The definition of A138623 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A138623.anchor (n : ℕ) (hn : 1 ≤ n) : A138623 n = (Nat.nth (fun p => p.Prime ∧ p % 17 ∈ ({5} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A138.A138623`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138623.P14695164853864982315

`∪[A142479(n+1), A142489(n+1)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138623

/-- `∪[A142479(n+1), A142489(n+1)]` -/
def P14695164853864982315.Spec : Prop :=
  ∀ n, (P14695164853864982315.a n : ℤ) = A138623 (n + 1)

theorem P14695164853864982315.correct : P14695164853864982315.Spec := by
  intro n
  simp only [A138623, Nat.add_sub_cancel]

end A138623

/-! ## A138623.P7046389615902399774

`p?[17*n+5]`
-/

namespace A138623.P7046389615902399774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17 * n + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138623.P7046389615902399774

namespace A138623

/-- `p?[17*n+5]` -/
def P7046389615902399774.Spec : Prop :=
  ∀ n, (P7046389615902399774.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P12230953264808272124

`or(1, p?[17*n-12])`
-/

namespace A138623.P12230953264808272124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (17 * n : ℤ) - 12

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A138623.P12230953264808272124

namespace A138623

/-- `or(1, p?[17*n-12])` -/
def P12230953264808272124.Spec : Prop :=
  ∀ n, P12230953264808272124.a n = A138623 (n + 1)

end A138623

/-! ## A138623.P6058162540102424746

`∩[A215132(n+1), A215169(n+1)]`
-/

namespace A138623.P6058162540102424746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215132 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215169 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P6058162540102424746

namespace A138623

/-- `∩[A215132(n+1), A215169(n+1)]` -/
def P6058162540102424746.Spec : Prop :=
  ∀ n, (P6058162540102424746.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P2033011918407180192

`∩[A215132(n+1), A215212(n+1)]`
-/

namespace A138623.P2033011918407180192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215132 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215212 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P2033011918407180192

namespace A138623

/-- `∩[A215132(n+1), A215212(n+1)]` -/
def P2033011918407180192.Spec : Prop :=
  ∀ n, (P2033011918407180192.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P5262872555658477230

`∩[A215132(n+1), A215273(n+1)]`
-/

namespace A138623.P5262872555658477230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215132 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215273 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P5262872555658477230

namespace A138623

/-- `∩[A215132(n+1), A215273(n+1)]` -/
def P5262872555658477230.Spec : Prop :=
  ∀ n, (P5262872555658477230.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P2138334961788844605

`∩[A038890(n+1), A215169(n+1)]`
-/

namespace A138623.P2138334961788844605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038890 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215169 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P2138334961788844605

namespace A138623

/-- `∩[A038890(n+1), A215169(n+1)]` -/
def P2138334961788844605.Spec : Prop :=
  ∀ n, (P2138334961788844605.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P8431275631695710513

`∩[A038890(n+1), A215273(n+1)]`
-/

namespace A138623.P8431275631695710513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038890 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215273 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P8431275631695710513

namespace A138623

/-- `∩[A038890(n+1), A215273(n+1)]` -/
def P8431275631695710513.Spec : Prop :=
  ∀ n, (P8431275631695710513.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P2270730713356832213

`or(p?[A242215(n)-n], A254651(n))`
-/

namespace A138623.P2270730713356832213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242215 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) (A254651 n)

end

end A138623.P2270730713356832213

namespace A138623

/-- `or(p?[A242215(n)-n], A254651(n))` -/
def P2270730713356832213.Spec : Prop :=
  ∀ n, P2270730713356832213.a n = A138623 (n + 1)

end A138623

/-! ## A138623.P637838677683058655

`∩[A038890(n+1), A154612(n)-2]`
-/

namespace A138623.P637838677683058655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038890 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P637838677683058655

namespace A138623

/-- `∩[A038890(n+1), A154612(n)-2]` -/
def P637838677683058655.Spec : Prop :=
  ∀ n, (P637838677683058655.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P1609196360127642341

`∩[A040140(n+1), A154612(n)-2]`
-/

namespace A138623.P1609196360127642341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040140 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P1609196360127642341

namespace A138623

/-- `∩[A040140(n+1), A154612(n)-2]` -/
def P1609196360127642341.Spec : Prop :=
  ∀ n, (P1609196360127642341.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P9451136768704051032

`∩[A215156(n+1), A154612(n)-2]`
-/

namespace A138623.P9451136768704051032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215156 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P9451136768704051032

namespace A138623

/-- `∩[A215156(n+1), A154612(n)-2]` -/
def P9451136768704051032.Spec : Prop :=
  ∀ n, (P9451136768704051032.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P17105550348008320334

`∩[A215161(n+1), A154612(n)-2]`
-/

namespace A138623.P17105550348008320334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215161 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P17105550348008320334

namespace A138623

/-- `∩[A215161(n+1), A154612(n)-2]` -/
def P17105550348008320334.Spec : Prop :=
  ∀ n, (P17105550348008320334.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P18257017374846266541

`∩[A215212(n+1), A154612(n)-2]`
-/

namespace A138623.P18257017374846266541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215212 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P18257017374846266541

namespace A138623

/-- `∩[A215212(n+1), A154612(n)-2]` -/
def P18257017374846266541.Spec : Prop :=
  ∀ n, (P18257017374846266541.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P16946882674564107935

`∩[A049549(n+1), A154612(n)-2]`
-/

namespace A138623.P16946882674564107935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049549 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P16946882674564107935

namespace A138623

/-- `∩[A049549(n+1), A154612(n)-2]` -/
def P16946882674564107935.Spec : Prop :=
  ∀ n, (P16946882674564107935.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P9968985951333797146

`∩[A261123(n+1), A154612(n)-2]`
-/

namespace A138623.P9968985951333797146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261123 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P9968985951333797146

namespace A138623

/-- `∩[A261123(n+1), A154612(n)-2]` -/
def P9968985951333797146.Spec : Prop :=
  ∀ n, (P9968985951333797146.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P5991080904235629426

`∩[A065396(n+1), A242215(n)-n]`
-/

namespace A138623.P5991080904235629426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242215 n - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P5991080904235629426

namespace A138623

/-- `∩[A065396(n+1), A242215(n)-n]` -/
def P5991080904235629426.Spec : Prop :=
  ∀ n, (P5991080904235629426.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P10519303880265613384

`∩[A261123(n+1), A242215(n)-n]`
-/

namespace A138623.P10519303880265613384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261123 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242215 n - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P10519303880265613384

namespace A138623

/-- `∩[A261123(n+1), A242215(n)-n]` -/
def P10519303880265613384.Spec : Prop :=
  ∀ n, (P10519303880265613384.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P18059035713159579096

`∩[A000040(n+1), A154612(n)-2]`
-/

namespace A138623.P18059035713159579096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P18059035713159579096

namespace A138623

/-- `∩[A000040(n+1), A154612(n)-2]` -/
def P18059035713159579096.Spec : Prop :=
  ∀ n, (P18059035713159579096.a n : ℤ) = A138623 (n + 1)

end A138623

/-! ## A138623.P6920402283154435618

`∩[A006005(n+1), A154612(n)-2]`
-/

namespace A138623.P6920402283154435618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138623.P6920402283154435618

namespace A138623

/-- `∩[A006005(n+1), A154612(n)-2]` -/
def P6920402283154435618.Spec : Prop :=
  ∀ n, (P6920402283154435618.a n : ℤ) = A138623 (n + 1)

end A138623

/-!
# A138624: Nonnegative integers k such that 17*k+5 is prime.

The programs for A138624, the canonical program `A138624.P18332291675084887682` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138624 has offset 1).

The definition of A138624 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138624.P18332291675084887682

`floor(A138623(1+n)/17)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A138624

/-- `floor(A138623(1+n)/17)` -/
def P18332291675084887682.Spec : Prop :=
  ∀ n, P18332291675084887682.a n = A138624 (n + 1)

theorem P18332291675084887682.correct : P18332291675084887682.Spec := by
  intro n
  simp only [A138624, Nat.add_sub_cancel]

end A138624

/-! ## A138624.P17142410719283195343

`floor(p?[a(n-1)+17]/17)` with `a(0)=5`
-/

namespace A138624.P17142410719283195343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5] fun n f1 =>
  f1 (n - 1) + 17

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 17⌋

end

end A138624.P17142410719283195343

namespace A138624

/-- `floor(p?[a(n-1)+17]/17)` -/
def P17142410719283195343.Spec : Prop :=
  ∀ n, P17142410719283195343.a n = A138624 (n + 1)

end A138624

/-! ## A138624.P9403096480217688478

`eq[1, A001222(17*n+5)]`
-/

namespace A138624.P9403096480217688478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (17 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138624.P9403096480217688478

namespace A138624

/-- `eq[1, A001222(17*n+5)]` -/
def P9403096480217688478.Spec : Prop :=
  ∀ n, (P9403096480217688478.a n : ℤ) = A138624 (n + 1)

end A138624

/-! ## A138624.P9053869730183297018

`eq[2, A000005(17*n+5)]`
-/

namespace A138624.P9053869730183297018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (17 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138624.P9053869730183297018

namespace A138624

/-- `eq[2, A000005(17*n+5)]` -/
def P9053869730183297018.Spec : Prop :=
  ∀ n, (P9053869730183297018.a n : ℤ) = A138624 (n + 1)

end A138624

/-! ## A138624.P15926478725984351355

`lt[A000005(34*n/2+5), 3]`
-/

namespace A138624.P15926478725984351355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway (34 * ((n : ℚ) / 2) + 5)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A138624.P15926478725984351355

namespace A138624

/-- `lt[A000005(34*n/2+5), 3]` -/
def P15926478725984351355.Spec : Prop :=
  ∀ n, (P15926478725984351355.a n : ℤ) = A138624 (n + 1)

end A138624

/-! ## A138624.P12742166636879592262

`eq[1, A003415(17*n+5)]`
-/

namespace A138624.P12742166636879592262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (17 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138624.P12742166636879592262

namespace A138624

/-- `eq[1, A003415(17*n+5)]` -/
def P12742166636879592262.Spec : Prop :=
  ∀ n, (P12742166636879592262.a n : ℤ) = A138624 (n + 1)

end A138624

/-! ## A138624.P14608470195791483954

`record[n%A014963(17*n+5)]`
-/

namespace A138624.P14608470195791483954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A014963 (17 * n + 5))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138624.P14608470195791483954

namespace A138624

/-- `record[n%A014963(17*n+5)]` -/
def P14608470195791483954.Spec : Prop :=
  ∀ n, P14608470195791483954.a n = A138624 (n + 1)

end A138624

/-! ## A138624.P14076164990592516481

`eq[A040000(n), A085099(A215137(n))]`
-/

namespace A138624.P14076164990592516481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085099 (A215137 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A138624.P14076164990592516481

namespace A138624

/-- `eq[A040000(n), A085099(A215137(n))]` -/
def P14076164990592516481.Spec : Prop :=
  ∀ n, (P14076164990592516481.a n : ℤ) = A138624 (n + 1)

end A138624

/-!
# A138625: Primes congruent to 12 mod 17.

The programs for A138625, the canonical program `A138625.P13957777743230489249` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138625 has offset 1).

The definition of A138625 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A138625.anchor (n : ℕ) (hn : 1 ≤ n) : A138625 n = (Nat.nth (fun p => p.Prime ∧ p % 17 ∈ ({12} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A138.A138625`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138625.P13957777743230489249

`∪[A142494(n+1), A142504(n+1)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138625

/-- `∪[A142494(n+1), A142504(n+1)]` -/
def P13957777743230489249.Spec : Prop :=
  ∀ n, (P13957777743230489249.a n : ℤ) = A138625 (n + 1)

theorem P13957777743230489249.correct : P13957777743230489249.Spec := by
  intro n
  simp only [A138625, Nat.add_sub_cancel]

end A138625

/-! ## A138625.P1152913156975901028

`p?[17*n-5]`
-/

namespace A138625.P1152913156975901028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (17 * n : ℤ) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138625.P1152913156975901028

namespace A138625

/-- `p?[17*n-5]` -/
def P1152913156975901028.Spec : Prop :=
  ∀ n, P1152913156975901028.a n = A138625 (n + 1)

end A138625

/-! ## A138625.P37720867269871874

`or(1, p?[17*n+12])`
-/

namespace A138625.P37720867269871874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17 * n + 12

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A138625.P37720867269871874

namespace A138625

/-- `or(1, p?[17*n+12])` -/
def P37720867269871874.Spec : Prop :=
  ∀ n, (P37720867269871874.a n : ℤ) = A138625 (n + 1)

end A138625

/-! ## A138625.P3198225113354003533

`A350963(A138626(n+1))`
-/

namespace A138625.P3198225113354003533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350963 (A138626 (n + 1)).toNat

end

end A138625.P3198225113354003533

namespace A138625

/-- `A350963(A138626(n+1))` -/
def P3198225113354003533.Spec : Prop :=
  ∀ n, P3198225113354003533.a n = A138625 (n + 1)

end A138625

/-! ## A138625.P8660333918962635911

`∩[A000040(n+1), A063305(n+2)-n]`
-/

namespace A138625.P8660333918962635911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063305 (n + 2) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138625.P8660333918962635911

namespace A138625

/-- `∩[A000040(n+1), A063305(n+2)-n]` -/
def P8660333918962635911.Spec : Prop :=
  ∀ n, (P8660333918962635911.a n : ℤ) = A138625 (n + 1)

end A138625

/-! ## A138625.P1776292266766475351

`∩[A083249(n+1), A063305(n+2)-n]`
-/

namespace A138625.P1776292266766475351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063305 (n + 2) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138625.P1776292266766475351

namespace A138625

/-- `∩[A083249(n+1), A063305(n+2)-n]` -/
def P1776292266766475351.Spec : Prop :=
  ∀ n, (P1776292266766475351.a n : ℤ) = A138625 (n + 1)

end A138625

/-! ## A138625.P12534954273820163066

`record[A006530(34*(n+1)-5)]`
-/

namespace A138625.P12534954273820163066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (34 * (n + 1) - 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138625.P12534954273820163066

namespace A138625

/-- `record[A006530(34*(n+1)-5)]` -/
def P12534954273820163066.Spec : Prop :=
  ∀ n, P12534954273820163066.a n = A138625 (n + 1)

end A138625

/-! ## A138625.P12009484625301901405

`filter[A350963(2*n), A010051(#)]`
-/

namespace A138625.P12009484625301901405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350963 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A138625.P12009484625301901405

namespace A138625

/-- `filter[A350963(2*n), A010051(#)]` -/
def P12009484625301901405.Spec : Prop :=
  ∀ n, P12009484625301901405.a n = A138625 (n + 1)

end A138625

/-! ## A138625.P5044824143691396963

`filter[A350963(2*n), A379969(#)]`
-/

namespace A138625.P5044824143691396963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350963 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379969 (f1 j).toNat = 1) n)

end

end A138625.P5044824143691396963

namespace A138625

/-- `filter[A350963(2*n), A379969(#)]` -/
def P5044824143691396963.Spec : Prop :=
  ∀ n, P5044824143691396963.a n = A138625 (n + 1)

end A138625

/-! ## A138625.P10587266641583989690

`record[A020639(A082285(n+1)+n)]`
-/

namespace A138625.P10587266641583989690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A082285 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138625.P10587266641583989690

namespace A138625

/-- `record[A020639(A082285(n+1)+n)]` -/
def P10587266641583989690.Spec : Prop :=
  ∀ n, P10587266641583989690.a n = A138625 (n + 1)

end A138625

/-! ## A138625.P1710719063116164418

`filter[A350963(2*n), A302777(#)]`
-/

namespace A138625.P1710719063116164418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350963 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A302777 (f1 j).toNat = 1) n)

end

end A138625.P1710719063116164418

namespace A138625

/-- `filter[A350963(2*n), A302777(#)]` -/
def P1710719063116164418.Spec : Prop :=
  ∀ n, P1710719063116164418.a n = A138625 (n + 1)

end A138625

/-! ## A138625.P18115420257338392858

`filter[A350963(2*n), A323153(#)]`
-/

namespace A138625.P18115420257338392858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350963 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A138625.P18115420257338392858

namespace A138625

/-- `filter[A350963(2*n), A323153(#)]` -/
def P18115420257338392858.Spec : Prop :=
  ∀ n, P18115420257338392858.a n = A138625 (n + 1)

end A138625

/-! ## A138625.P11356903823672792453

`filter[A350963(2*n), A353670(#)]`
-/

namespace A138625.P11356903823672792453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350963 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A138625.P11356903823672792453

namespace A138625

/-- `filter[A350963(2*n), A353670(#)]` -/
def P11356903823672792453.Spec : Prop :=
  ∀ n, P11356903823672792453.a n = A138625 (n + 1)

end A138625

/-!
# A138626: Nonnegative integers n such that 17*n-5 is prime.

The programs for A138626, the canonical program `A138626.P11894873266718302437` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138626 has offset 1).

The definition of A138626 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138626.P11894873266718302437

`ceil(A138625(1+n)/17)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A138626

/-- `ceil(A138625(1+n)/17)` -/
def P11894873266718302437.Spec : Prop :=
  ∀ n, P11894873266718302437.a n = A138626 (n + 1)

theorem P11894873266718302437.correct : P11894873266718302437.Spec := by
  intro n
  simp only [A138626, Nat.add_sub_cancel]

end A138626

/-! ## A138626.P12267303860634780843

`round(A138625(n+1)/17)`
-/

namespace A138626.P12267303860634780843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A138625 (n + 1) : ℚ) / 17)

end

end A138626.P12267303860634780843

namespace A138626

/-- `round(A138625(n+1)/17)` -/
def P12267303860634780843.Spec : Prop :=
  ∀ n, P12267303860634780843.a n = A138626 (n + 1)

end A138626

/-! ## A138626.P16727604351497107006

`record[(n+2)%A020639(A082285(n+1)+n)]`
-/

namespace A138626.P16727604351497107006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 2 : ℤ) (A020639 (A082285 (n + 1) + (n : ℤ)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138626.P16727604351497107006

namespace A138626

/-- `record[(n+2)%A020639(A082285(n+1)+n)]` -/
def P16727604351497107006.Spec : Prop :=
  ∀ n, P16727604351497107006.a n = A138626 (n + 1)

end A138626

/-! ## A138626.P14941434653668593728

`lt[A001222(A016969(n)+11*n+7), 2]+1`
-/

namespace A138626.P14941434653668593728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A016969 n + (11 * n : ℤ) + 7).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A138626.P14941434653668593728

namespace A138626

/-- `lt[A001222(A016969(n)+11*n+7), 2]+1` -/
def P14941434653668593728.Spec : Prop :=
  ∀ n, (P14941434653668593728.a n : ℤ) = A138626 (n + 1)

end A138626

/-! ## A138626.P20362025615470764

`eq[1, A385113(17*n+12)]+1`
-/

namespace A138626.P20362025615470764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385113 (17 * n + 12)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A138626.P20362025615470764

namespace A138626

/-- `eq[1, A385113(17*n+12)]+1` -/
def P20362025615470764.Spec : Prop :=
  ∀ n, (P20362025615470764.a n : ℤ) = A138626 (n + 1)

end A138626

/-!
# A138627: Primes congruent to 10 mod 17.

The programs for A138627, the canonical program `A138627.P4252768369542355220` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138627 has offset 1).

The definition of A138627 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A138627.anchor (n : ℕ) (hn : 1 ≤ n) : A138627 n = (Nat.nth (fun p => p.Prime ∧ p % 17 ∈ ({10} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A138.A138627`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138627.P4252768369542355220

`∪[A142482(n+1), A142503(n+1)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138627

/-- `∪[A142482(n+1), A142503(n+1)]` -/
def P4252768369542355220.Spec : Prop :=
  ∀ n, (P4252768369542355220.a n : ℤ) = A138627 (n + 1)

theorem P4252768369542355220.correct : P4252768369542355220.Spec := by
  intro n
  simp only [A138627, Nat.add_sub_cancel]

end A138627

/-! ## A138627.P9240088702156909881

`p?[17*n-7]`
-/

namespace A138627.P9240088702156909881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (17 * n : ℤ) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138627.P9240088702156909881

namespace A138627

/-- `p?[17*n-7]` -/
def P9240088702156909881.Spec : Prop :=
  ∀ n, P9240088702156909881.a n = A138627 (n + 1)

end A138627

/-! ## A138627.P9867782645094930520

`or(1, p?[A082286(n)-n])`
-/

namespace A138627.P9867782645094930520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082286 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A138627.P9867782645094930520

namespace A138627

/-- `or(1, p?[A082286(n)-n])` -/
def P9867782645094930520.Spec : Prop :=
  ∀ n, P9867782645094930520.a n = A138627 (n + 1)

end A138627

/-! ## A138627.P7355513321343204082

`filter[A212161(2*n+1), A010051(#)]`
-/

namespace A138627.P7355513321343204082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212161 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A138627.P7355513321343204082

namespace A138627

/-- `filter[A212161(2*n+1), A010051(#)]` -/
def P7355513321343204082.Spec : Prop :=
  ∀ n, P7355513321343204082.a n = A138627 (n + 1)

end A138627

/-! ## A138627.P16416207723281432760

`filter[A212161(2*n+1), A355937(#)]`
-/

namespace A138627.P16416207723281432760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212161 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355937 (f1 j).toNat = 1) n)

end

end A138627.P16416207723281432760

namespace A138627

/-- `filter[A212161(2*n+1), A355937(#)]` -/
def P16416207723281432760.Spec : Prop :=
  ∀ n, P16416207723281432760.a n = A138627 (n + 1)

end A138627

/-! ## A138627.P8832223860427950274

`record[p?[A105452(A016897(n))-n]]`
-/

namespace A138627.P8832223860427950274
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105452 (A016897 n).toNat - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138627.P8832223860427950274

namespace A138627

/-- `record[p?[A105452(A016897(n))-n]]` -/
def P8832223860427950274.Spec : Prop :=
  ∀ n, P8832223860427950274.a n = A138627 (n + 1)

end A138627

/-! ## A138627.P11267271036958979955

`filter[A212161(2*n+1), A302777(#)]`
-/

namespace A138627.P11267271036958979955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212161 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A302777 (f1 j).toNat = 1) n)

end

end A138627.P11267271036958979955

namespace A138627

/-- `filter[A212161(2*n+1), A302777(#)]` -/
def P11267271036958979955.Spec : Prop :=
  ∀ n, P11267271036958979955.a n = A138627 (n + 1)

end A138627

/-! ## A138627.P13471818290221069433

`filter[A212161(2*n+1), A323152(#)]`
-/

namespace A138627.P13471818290221069433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212161 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A138627.P13471818290221069433

namespace A138627

/-- `filter[A212161(2*n+1), A323152(#)]` -/
def P13471818290221069433.Spec : Prop :=
  ∀ n, P13471818290221069433.a n = A138627 (n + 1)

end A138627

/-! ## A138627.P3522279334672265054

`filter[A212161(2*n+1), A323153(#)]`
-/

namespace A138627.P3522279334672265054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212161 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A138627.P3522279334672265054

namespace A138627

/-- `filter[A212161(2*n+1), A323153(#)]` -/
def P3522279334672265054.Spec : Prop :=
  ∀ n, P3522279334672265054.a n = A138627 (n + 1)

end A138627

/-! ## A138627.P1055018079069350531

`record[A090368(A125169(n+1)+n)]`
-/

namespace A138627.P1055018079069350531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090368 (A125169 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138627.P1055018079069350531

namespace A138627

/-- `record[A090368(A125169(n+1)+n)]` -/
def P1055018079069350531.Spec : Prop :=
  ∀ n, P1055018079069350531.a n = A138627 (n + 1)

end A138627

/-!
# A138628: Positive integers k such that 17*k-7 is prime.

The programs for A138628, the canonical program `A138628.P16588064335616168637` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138628 has offset 1).

The definition of A138628 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138628.P16588064335616168637

`ceil(A138627(1+n)/17)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A138628

/-- `ceil(A138627(1+n)/17)` -/
def P16588064335616168637.Spec : Prop :=
  ∀ n, P16588064335616168637.a n = A138628 (n + 1)

theorem P16588064335616168637.correct : P16588064335616168637.Spec := by
  intro n
  simp only [A138628, Nat.add_sub_cancel]

end A138628

/-! ## A138628.P6210964409210966620

`round(A138627(n+1)/17)`
-/

namespace A138628.P6210964409210966620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A138627 (n + 1) : ℚ) / 17)

end

end A138628.P6210964409210966620

namespace A138628

/-- `round(A138627(n+1)/17)` -/
def P6210964409210966620.Spec : Prop :=
  ∀ n, P6210964409210966620.a n = A138628 (n + 1)

end A138628

/-! ## A138628.P17819068581890242720

`lt[A001222(A017569(ceil((3*n+1)/2))-n), 2]+1`
-/

namespace A138628.P17819068581890242720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A017569 ⌈(3 * n + 1 : ℚ) / 2⌉.toNat - (n : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A138628.P17819068581890242720

namespace A138628

/-- `lt[A001222(A017569(ceil((3*n+1)/2))-n), 2]+1` -/
def P17819068581890242720.Spec : Prop :=
  ∀ n, (P17819068581890242720.a n : ℤ) = A138628 (n + 1)

end A138628

/-!
# A138629: Primes of form 17*n+7.

The programs for A138629, the canonical program `A138629.P1510362924462901834` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138629 has offset 1).

The definition of A138629 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A138629.anchor (n : ℕ) (hn : 1 ≤ n) : A138629 n = (Nat.nth (fun p => p.Prime ∧ p % 17 ∈ ({7} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A138.A138629`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138629.P1510362924462901834

`∪[A142480(n+1), A142501(n+1)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138629

/-- `∪[A142480(n+1), A142501(n+1)]` -/
def P1510362924462901834.Spec : Prop :=
  ∀ n, (P1510362924462901834.a n : ℤ) = A138629 (n + 1)

theorem P1510362924462901834.correct : P1510362924462901834.Spec := by
  intro n
  simp only [A138629, Nat.add_sub_cancel]

end A138629

/-! ## A138629.P10480408564289008607

`p?[17*n+7]`
-/

namespace A138629.P10480408564289008607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17 * n + 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138629.P10480408564289008607

namespace A138629

/-- `p?[17*n+7]` -/
def P10480408564289008607.Spec : Prop :=
  ∀ n, (P10480408564289008607.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P3746306560415193623

`or(1, p?[17*n-10])`
-/

namespace A138629.P3746306560415193623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (17 * n : ℤ) - 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A138629.P3746306560415193623

namespace A138629

/-- `or(1, p?[17*n-10])` -/
def P3746306560415193623.Spec : Prop :=
  ∀ n, P3746306560415193623.a n = A138629 (n + 1)

end A138629

/-! ## A138629.P736842949495580789

`∩[A038890(n+1), A215208(n+1)]`
-/

namespace A138629.P736842949495580789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038890 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P736842949495580789

namespace A138629

/-- `∩[A038890(n+1), A215208(n+1)]` -/
def P736842949495580789.Spec : Prop :=
  ∀ n, (P736842949495580789.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P14102002106892327750

`A154612(A138630(1+n))`
-/

namespace A138629.P14102002106892327750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 (A138630 (1 + n)).toNat

end

end A138629.P14102002106892327750

namespace A138629

/-- `A154612(A138630(1+n))` -/
def P14102002106892327750.Spec : Prop :=
  ∀ n, P14102002106892327750.a n = A138629 (n + 1)

end A138629

/-! ## A138629.P7319400562056413945

`∩[A038890(n+1), A154612(n)]`
-/

namespace A138629.P7319400562056413945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038890 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P7319400562056413945

namespace A138629

/-- `∩[A038890(n+1), A154612(n)]` -/
def P7319400562056413945.Spec : Prop :=
  ∀ n, (P7319400562056413945.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P10815978985737033889

`∩[A040140(n+1), A154612(n)]`
-/

namespace A138629.P10815978985737033889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040140 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P10815978985737033889

namespace A138629

/-- `∩[A040140(n+1), A154612(n)]` -/
def P10815978985737033889.Spec : Prop :=
  ∀ n, (P10815978985737033889.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P111715723927932424

`∩[A215156(n+1), A154612(n)]`
-/

namespace A138629.P111715723927932424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215156 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P111715723927932424

namespace A138629

/-- `∩[A215156(n+1), A154612(n)]` -/
def P111715723927932424.Spec : Prop :=
  ∀ n, (P111715723927932424.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P464751119883221804

`∩[A215161(n+1), A154612(n)]`
-/

namespace A138629.P464751119883221804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215161 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P464751119883221804

namespace A138629

/-- `∩[A215161(n+1), A154612(n)]` -/
def P464751119883221804.Spec : Prop :=
  ∀ n, (P464751119883221804.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P10222286917732873761

`∩[A215208(n+1), A154612(n)]`
-/

namespace A138629.P10222286917732873761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215208 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P10222286917732873761

namespace A138629

/-- `∩[A215208(n+1), A154612(n)]` -/
def P10222286917732873761.Spec : Prop :=
  ∀ n, (P10222286917732873761.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P11752539247160936079

`∩[A215212(n+1), A154612(n)]`
-/

namespace A138629.P11752539247160936079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215212 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P11752539247160936079

namespace A138629

/-- `∩[A215212(n+1), A154612(n)]` -/
def P11752539247160936079.Spec : Prop :=
  ∀ n, (P11752539247160936079.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P12132977285607628846

`∩[A009087(n+1), A154612(n)]`
-/

namespace A138629.P12132977285607628846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P12132977285607628846

namespace A138629

/-- `∩[A009087(n+1), A154612(n)]` -/
def P12132977285607628846.Spec : Prop :=
  ∀ n, (P12132977285607628846.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P9855846958768966863

`∩[A138645(n+1), A154612(n)]`
-/

namespace A138629.P9855846958768966863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138645 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P9855846958768966863

namespace A138629

/-- `∩[A138645(n+1), A154612(n)]` -/
def P9855846958768966863.Spec : Prop :=
  ∀ n, (P9855846958768966863.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P16604875902063941979

`∩[A049549(n+1), A154612(n)]`
-/

namespace A138629.P16604875902063941979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049549 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P16604875902063941979

namespace A138629

/-- `∩[A049549(n+1), A154612(n)]` -/
def P16604875902063941979.Spec : Prop :=
  ∀ n, (P16604875902063941979.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P6942983558211199047

`∩[A070303(n+1), A154612(n)]`
-/

namespace A138629.P6942983558211199047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070303 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P6942983558211199047

namespace A138629

/-- `∩[A070303(n+1), A154612(n)]` -/
def P6942983558211199047.Spec : Prop :=
  ∀ n, (P6942983558211199047.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P2827481180793606961

`∩[A065376(n+1), A154612(n)]`
-/

namespace A138629.P2827481180793606961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065376 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P2827481180793606961

namespace A138629

/-- `∩[A065376(n+1), A154612(n)]` -/
def P2827481180793606961.Spec : Prop :=
  ∀ n, (P2827481180793606961.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P2427788894688758502

`∩[A261123(n+1), A154612(n)]`
-/

namespace A138629.P2427788894688758502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261123 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P2427788894688758502

namespace A138629

/-- `∩[A261123(n+1), A154612(n)]` -/
def P2427788894688758502.Spec : Prop :=
  ∀ n, (P2427788894688758502.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P15977610194463491638

`∩[A000040(n+1), A154612(n)]`
-/

namespace A138629.P15977610194463491638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P15977610194463491638

namespace A138629

/-- `∩[A000040(n+1), A154612(n)]` -/
def P15977610194463491638.Spec : Prop :=
  ∀ n, (P15977610194463491638.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P4056005378730260777

`∩[A004139(n+1), A154612(n)]`
-/

namespace A138629.P4056005378730260777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P4056005378730260777

namespace A138629

/-- `∩[A004139(n+1), A154612(n)]` -/
def P4056005378730260777.Spec : Prop :=
  ∀ n, (P4056005378730260777.a n : ℤ) = A138629 (n + 1)

end A138629

/-! ## A138629.P6211081551246131580

`∩[A006005(n+1), A154612(n)]`
-/

namespace A138629.P6211081551246131580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138629.P6211081551246131580

namespace A138629

/-- `∩[A006005(n+1), A154612(n)]` -/
def P6211081551246131580.Spec : Prop :=
  ∀ n, (P6211081551246131580.a n : ℤ) = A138629 (n + 1)

end A138629

/-!
# A138630: Nonnegative integers k such that 17*k+7 is prime.

The programs for A138630, the canonical program `A138630.P3926396253462298263` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138630 has offset 1).

The definition of A138630 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138630.P3926396253462298263

`floor(A138629(1+n)/17)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A138630

/-- `floor(A138629(1+n)/17)` -/
def P3926396253462298263.Spec : Prop :=
  ∀ n, P3926396253462298263.a n = A138630 (n + 1)

theorem P3926396253462298263.correct : P3926396253462298263.Spec := by
  intro n
  simp only [A138630, Nat.add_sub_cancel]

end A138630

/-! ## A138630.P10626139109552626084

`floor(p?[a(n-1)+17]/17)` with `a(0)=9, a(1)=7`
-/

namespace A138630.P10626139109552626084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [9, 7] fun n f1 =>
  f1 (n - 1) + 17

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 17⌋

end

end A138630.P10626139109552626084

namespace A138630

/-- `floor(p?[a(n-1)+17]/17)` -/
def P10626139109552626084.Spec : Prop :=
  ∀ n, P10626139109552626084.a n = A138630 (n + 1)

end A138630

/-! ## A138630.P6776832429969630324

`eq[1, A001222(17*n+7)]`
-/

namespace A138630.P6776832429969630324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (17 * n + 7)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138630.P6776832429969630324

namespace A138630

/-- `eq[1, A001222(17*n+7)]` -/
def P6776832429969630324.Spec : Prop :=
  ∀ n, (P6776832429969630324.a n : ℤ) = A138630 (n + 1)

end A138630

/-! ## A138630.P14277991364210768805

`eq[2, A000005(17*n+7)]`
-/

namespace A138630.P14277991364210768805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (17 * n + 7)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138630.P14277991364210768805

namespace A138630

/-- `eq[2, A000005(17*n+7)]` -/
def P14277991364210768805.Spec : Prop :=
  ∀ n, (P14277991364210768805.a n : ℤ) = A138630 (n + 1)

end A138630

/-! ## A138630.P12882439220466796145

`lt[A001222(16*n+n+7), 2]`
-/

namespace A138630.P12882439220466796145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (16 * n + n + 7)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A138630.P12882439220466796145

namespace A138630

/-- `lt[A001222(16*n+n+7), 2]` -/
def P12882439220466796145.Spec : Prop :=
  ∀ n, (P12882439220466796145.a n : ℤ) = A138630 (n + 1)

end A138630

/-! ## A138630.P14233566303590717399

`lt[A000005(A016969(2*n)+A016873(n)), 3]`
-/

namespace A138630.P14233566303590717399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A016969 (2 * n) + A016873 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A138630.P14233566303590717399

namespace A138630

/-- `lt[A000005(A016969(2*n)+A016873(n)), 3]` -/
def P14233566303590717399.Spec : Prop :=
  ∀ n, (P14233566303590717399.a n : ℤ) = A138630 (n + 1)

end A138630

/-! ## A138630.P8072475314127452729

`eq[2, A086489(A154612(n)-2)]`
-/

namespace A138630.P8072475314127452729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086489 (A154612 n - 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138630.P8072475314127452729

namespace A138630

/-- `eq[2, A086489(A154612(n)-2)]` -/
def P8072475314127452729.Spec : Prop :=
  ∀ n, (P8072475314127452729.a n : ℤ) = A138630 (n + 1)

end A138630

/-! ## A138630.P10578035182297111356

`record[n%A014963(A154612(n))]`
-/

namespace A138630.P10578035182297111356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A014963 (A154612 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138630.P10578035182297111356

namespace A138630

/-- `record[n%A014963(A154612(n))]` -/
def P10578035182297111356.Spec : Prop :=
  ∀ n, P10578035182297111356.a n = A138630 (n + 1)

end A138630

/-! ## A138630.P13303947901304361261

`eq[2, A085099(A215137(n)+2)]`
-/

namespace A138630.P13303947901304361261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085099 (A215137 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138630.P13303947901304361261

namespace A138630

/-- `eq[2, A085099(A215137(n)+2)]` -/
def P13303947901304361261.Spec : Prop :=
  ∀ n, (P13303947901304361261.a n : ℤ) = A138630 (n + 1)

end A138630

/-!
# A138631: Primes of the form 17*k + 9.

The programs for A138631, the canonical program `A138631.P2121086656400073767` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138631 has offset 1).

The definition of A138631 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A138631.anchor (n : ℕ) (hn : 1 ≤ n) : A138631 n = (Nat.nth (fun p => p.Prime ∧ p % 17 ∈ ({9} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A138.A138631`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138631.P2121086656400073767

`∪[A142492(n+1), A142502(n+1)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138631

/-- `∪[A142492(n+1), A142502(n+1)]` -/
def P2121086656400073767.Spec : Prop :=
  ∀ n, (P2121086656400073767.a n : ℤ) = A138631 (n + 1)

theorem P2121086656400073767.correct : P2121086656400073767.Spec := by
  intro n
  simp only [A138631, Nat.add_sub_cancel]

end A138631

/-! ## A138631.P17301006060428804535

`or(1, p?[17*n-8])`
-/

namespace A138631.P17301006060428804535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (17 * n : ℤ) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A138631.P17301006060428804535

namespace A138631

/-- `or(1, p?[17*n-8])` -/
def P17301006060428804535.Spec : Prop :=
  ∀ n, P17301006060428804535.a n = A138631 (n + 1)

end A138631

/-! ## A138631.P10275084542043951109

`p?[a(n-1)+17]` with `a(0)=9`
-/

namespace A138631.P10275084542043951109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [9] fun n f1 =>
  f1 (n - 1) + 17

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138631.P10275084542043951109

namespace A138631

/-- `p?[a(n-1)+17]` -/
def P10275084542043951109.Spec : Prop :=
  ∀ n, (P10275084542043951109.a n : ℤ) = A138631 (n + 1)

end A138631

/-! ## A138631.P4795687007919148977

`root(p?[17*n-8], 2)²`
-/

namespace A138631.P4795687007919148977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (17 * n : ℤ) - 8

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ) ^ (1 / (2 : ℝ))) ^ 2

end

end A138631.P4795687007919148977

namespace A138631

/-- `root(p?[17*n-8], 2)²` -/
def P4795687007919148977.Spec : Prop :=
  ∀ n, P4795687007919148977.a n = (A138631 (n + 1) : ℝ)

end A138631

/-! ## A138631.P7699789506832403920

`p?[ogf((9x+8x^2)/(1-2x+x^2))]`
-/

namespace A138631.P7699789506832403920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 9, 8] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138631.P7699789506832403920

namespace A138631

/-- `p?[ogf((9x+8x^2)/(1-2x+x^2))]` -/
def P7699789506832403920.Spec : Prop :=
  ∀ n, P7699789506832403920.a n = A138631 (n + 1)

end A138631

/-! ## A138631.P11680248684059780782

`p?[3*(6*n+3)-n]`
-/

namespace A138631.P11680248684059780782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * (6 * n + 3) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138631.P11680248684059780782

namespace A138631

/-- `p?[3*(6*n+3)-n]` -/
def P11680248684059780782.Spec : Prop :=
  ∀ n, P11680248684059780782.a n = A138631 (n + 1)

end A138631

/-! ## A138631.P9360785943851400885

`p?[17*n-8]%p?[17*n-8]²`
-/

namespace A138631.P9360785943851400885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (17 * n : ℤ) - 8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (17 * n : ℤ) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) ^ 2)

end

end A138631.P9360785943851400885

namespace A138631

/-- `p?[17*n-8]%p?[17*n-8]²` -/
def P9360785943851400885.Spec : Prop :=
  ∀ n, P9360785943851400885.a n = A138631 (n + 1)

end A138631

/-! ## A138631.P8024227815808902196

`p?[∑[(and(2, n)+3)²]]`
-/

namespace A138631.P8024227815808902196
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.land 2 n + 3) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138631.P8024227815808902196

namespace A138631

/-- `p?[∑[(and(2, n)+3)²]]` -/
def P8024227815808902196.Spec : Prop :=
  ∀ n, (P8024227815808902196.a n : ℤ) = A138631 (n + 1)

end A138631

/-! ## A138631.P3530375621970401454

`∩[A049549(n+1), A154612(n)+2]`
-/

namespace A138631.P3530375621970401454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049549 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138631.P3530375621970401454

namespace A138631

/-- `∩[A049549(n+1), A154612(n)+2]` -/
def P3530375621970401454.Spec : Prop :=
  ∀ n, (P3530375621970401454.a n : ℤ) = A138631 (n + 1)

end A138631

/-! ## A138631.P6699450271748957564

`∩[A065376(n+1), A154612(n)+2]`
-/

namespace A138631.P6699450271748957564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065376 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138631.P6699450271748957564

namespace A138631

/-- `∩[A065376(n+1), A154612(n)+2]` -/
def P6699450271748957564.Spec : Prop :=
  ∀ n, (P6699450271748957564.a n : ℤ) = A138631 (n + 1)

end A138631

/-! ## A138631.P3936926290368057451

`∩[A000040(n+1), A154612(n)+2]`
-/

namespace A138631.P3936926290368057451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138631.P3936926290368057451

namespace A138631

/-- `∩[A000040(n+1), A154612(n)+2]` -/
def P3936926290368057451.Spec : Prop :=
  ∀ n, (P3936926290368057451.a n : ℤ) = A138631 (n + 1)

end A138631

/-! ## A138631.P18039870543883364812

`∩[A004139(n+1), A154612(n)+2]`
-/

namespace A138631.P18039870543883364812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138631.P18039870543883364812

namespace A138631

/-- `∩[A004139(n+1), A154612(n)+2]` -/
def P18039870543883364812.Spec : Prop :=
  ∀ n, (P18039870543883364812.a n : ℤ) = A138631 (n + 1)

end A138631

/-! ## A138631.P15356130339229709321

`∩[A006005(n+1), A154612(n)+2]`
-/

namespace A138631.P15356130339229709321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138631.P15356130339229709321

namespace A138631

/-- `∩[A006005(n+1), A154612(n)+2]` -/
def P15356130339229709321.Spec : Prop :=
  ∀ n, (P15356130339229709321.a n : ℤ) = A138631 (n + 1)

end A138631

/-! ## A138631.P9805211153448577317

`∩[A008578(n+1), A154612(n)+2]`
-/

namespace A138631.P9805211153448577317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138631.P9805211153448577317

namespace A138631

/-- `∩[A008578(n+1), A154612(n)+2]` -/
def P9805211153448577317.Spec : Prop :=
  ∀ n, (P9805211153448577317.a n : ℤ) = A138631 (n + 1)

end A138631

/-! ## A138631.P4195455290782012063

`record[A020639(Δ[A022275(n+2)])]`
-/

namespace A138631.P4195455290782012063
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022275 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138631.P4195455290782012063

namespace A138631

/-- `record[A020639(Δ[A022275(n+2)])]` -/
def P4195455290782012063.Spec : Prop :=
  ∀ n, P4195455290782012063.a n = A138631 (n + 1)

end A138631

/-! ## A138631.P3248276097973617712

`∩[A004768(2*n)+n, A000040(n+2)]`
-/

namespace A138631.P3248276097973617712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004768 (2 * n) + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138631.P3248276097973617712

namespace A138631

/-- `∩[A004768(2*n)+n, A000040(n+2)]` -/
def P3248276097973617712.Spec : Prop :=
  ∀ n, (P3248276097973617712.a n : ℤ) = A138631 (n + 1)

end A138631

/-! ## A138631.P1577306765642145242

`∩[A017077(2*n+1)+n, A000040(n+2)]`
-/

namespace A138631.P1577306765642145242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017077 (2 * n + 1) + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138631.P1577306765642145242

namespace A138631

/-- `∩[A017077(2*n+1)+n, A000040(n+2)]` -/
def P1577306765642145242.Spec : Prop :=
  ∀ n, (P1577306765642145242.a n : ℤ) = A138631 (n + 1)

end A138631

/-! ## A138631.P11995856935034771274

`record[A006530(Δ[A282853(2*(n+1))])]`
-/

namespace A138631.P11995856935034771274
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282853 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138631.P11995856935034771274

namespace A138631

/-- `record[A006530(Δ[A282853(2*(n+1))])]` -/
def P11995856935034771274.Spec : Prop :=
  ∀ n, P11995856935034771274.a n = A138631 (n + 1)

end A138631

/-!
# A138632: Nonnegative integers k such that 17*k+9 is prime.

The programs for A138632, the canonical program `A138632.P17314360812561252367` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138632 has offset 1).

The definition of A138632 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138632.P17314360812561252367

`floor(A138631(1+n)/17)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A138632

/-- `floor(A138631(1+n)/17)` -/
def P17314360812561252367.Spec : Prop :=
  ∀ n, P17314360812561252367.a n = A138632 (n + 1)

theorem P17314360812561252367.correct : P17314360812561252367.Spec := by
  intro n
  simp only [A138632, Nat.add_sub_cancel]

end A138632

/-! ## A138632.P7963742967570256240

`floor(p?[a(n-1)+17]/17)` with `a(0)=9`
-/

namespace A138632.P7963742967570256240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [9] fun n f1 =>
  f1 (n - 1) + 17

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 17⌋

end

end A138632.P7963742967570256240

namespace A138632

/-- `floor(p?[a(n-1)+17]/17)` -/
def P7963742967570256240.Spec : Prop :=
  ∀ n, P7963742967570256240.a n = A138632 (n + 1)

end A138632

/-! ## A138632.P2301540838594769059

`eq[1, A001222(17*n+9)]`
-/

namespace A138632.P2301540838594769059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (17 * n + 9)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138632.P2301540838594769059

namespace A138632

/-- `eq[1, A001222(17*n+9)]` -/
def P2301540838594769059.Spec : Prop :=
  ∀ n, (P2301540838594769059.a n : ℤ) = A138632 (n + 1)

end A138632

/-! ## A138632.P10582553148079870206

`eq[2, A000005(17*n+9)]`
-/

namespace A138632.P10582553148079870206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (17 * n + 9)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138632.P10582553148079870206

namespace A138632

/-- `eq[2, A000005(17*n+9)]` -/
def P10582553148079870206.Spec : Prop :=
  ∀ n, (P10582553148079870206.a n : ℤ) = A138632 (n + 1)

end A138632

/-! ## A138632.P914010826754996820

`lt[A000005(8*n+9*(n+1)), 3]`
-/

namespace A138632.P914010826754996820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (8 * n + 9 * (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A138632.P914010826754996820

namespace A138632

/-- `lt[A000005(8*n+9*(n+1)), 3]` -/
def P914010826754996820.Spec : Prop :=
  ∀ n, (P914010826754996820.a n : ℤ) = A138632 (n + 1)

end A138632

/-! ## A138632.P4575326370248241280

`lt[A305809(17*(2*n+1)+1), 3]`
-/

namespace A138632.P4575326370248241280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305809 (17 * (2 * n + 1) + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A138632.P4575326370248241280

namespace A138632

/-- `lt[A305809(17*(2*n+1)+1), 3]` -/
def P4575326370248241280.Spec : Prop :=
  ∀ n, (P4575326370248241280.a n : ℤ) = A138632 (n + 1)

end A138632

/-! ## A138632.P13546442443703094422

`eq[2, A086489(A154612(n))]`
-/

namespace A138632.P13546442443703094422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086489 (A154612 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138632.P13546442443703094422

namespace A138632

/-- `eq[2, A086489(A154612(n))]` -/
def P13546442443703094422.Spec : Prop :=
  ∀ n, (P13546442443703094422.a n : ℤ) = A138632 (n + 1)

end A138632

/-!
# A138633: Primes of the form 17*k - 9.

The programs for A138633, the canonical program `A138633.P16398703878555134908` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138633 has offset 1).

The definition of A138633 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A138633.anchor (n : ℕ) (hn : 1 ≤ n) : A138633 n = (Nat.nth (fun p => p.Prime ∧ p % 17 ∈ ({8} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A138.A138633`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138633.P16398703878555134908

`∪[A142481(n+1), A142491(n+1)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138633

/-- `∪[A142481(n+1), A142491(n+1)]` -/
def P16398703878555134908.Spec : Prop :=
  ∀ n, (P16398703878555134908.a n : ℤ) = A138633 (n + 1)

theorem P16398703878555134908.correct : P16398703878555134908.Spec := by
  intro n
  simp only [A138633, Nat.add_sub_cancel]

end A138633

/-! ## A138633.P5564129985446677011

`p?[17*n+8]`
-/

namespace A138633.P5564129985446677011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17 * n + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138633.P5564129985446677011

namespace A138633

/-- `p?[17*n+8]` -/
def P5564129985446677011.Spec : Prop :=
  ∀ n, (P5564129985446677011.a n : ℤ) = A138633 (n + 1)

end A138633

/-! ## A138633.P10608891574784423457

`∩[A049549(n+1), A154612(n)+1]`
-/

namespace A138633.P10608891574784423457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049549 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138633.P10608891574784423457

namespace A138633

/-- `∩[A049549(n+1), A154612(n)+1]` -/
def P10608891574784423457.Spec : Prop :=
  ∀ n, (P10608891574784423457.a n : ℤ) = A138633 (n + 1)

end A138633

/-! ## A138633.P11676185000774342392

`∩[A070303(n+1), A154612(n)+1]`
-/

namespace A138633.P11676185000774342392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070303 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138633.P11676185000774342392

namespace A138633

/-- `∩[A070303(n+1), A154612(n)+1]` -/
def P11676185000774342392.Spec : Prop :=
  ∀ n, (P11676185000774342392.a n : ℤ) = A138633 (n + 1)

end A138633

/-! ## A138633.P240642854707777271

`∩[A000040(n+1), A154612(n)+1]`
-/

namespace A138633.P240642854707777271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138633.P240642854707777271

namespace A138633

/-- `∩[A000040(n+1), A154612(n)+1]` -/
def P240642854707777271.Spec : Prop :=
  ∀ n, (P240642854707777271.a n : ℤ) = A138633 (n + 1)

end A138633

/-! ## A138633.P10047305780416679530

`∩[A004139(n+1), A154612(n)+1]`
-/

namespace A138633.P10047305780416679530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138633.P10047305780416679530

namespace A138633

/-- `∩[A004139(n+1), A154612(n)+1]` -/
def P10047305780416679530.Spec : Prop :=
  ∀ n, (P10047305780416679530.a n : ℤ) = A138633 (n + 1)

end A138633

/-! ## A138633.P7427777173411711125

`∩[A006005(n+1), A154612(n)+1]`
-/

namespace A138633.P7427777173411711125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138633.P7427777173411711125

namespace A138633

/-- `∩[A006005(n+1), A154612(n)+1]` -/
def P7427777173411711125.Spec : Prop :=
  ∀ n, (P7427777173411711125.a n : ℤ) = A138633 (n + 1)

end A138633

/-! ## A138633.P8861792836537394576

`∩[A008578(n+1), A154612(n)+1]`
-/

namespace A138633.P8861792836537394576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138633.P8861792836537394576

namespace A138633

/-- `∩[A008578(n+1), A154612(n)+1]` -/
def P8861792836537394576.Spec : Prop :=
  ∀ n, (P8861792836537394576.a n : ℤ) = A138633 (n + 1)

end A138633

/-! ## A138633.P757213646868379087

`∩[A033946(n+1), A154612(n)+1]`
-/

namespace A138633.P757213646868379087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138633.P757213646868379087

namespace A138633

/-- `∩[A033946(n+1), A154612(n)+1]` -/
def P757213646868379087.Spec : Prop :=
  ∀ n, (P757213646868379087.a n : ℤ) = A138633 (n + 1)

end A138633

/-! ## A138633.P2583790550524849089

`∩[A067126(n+1), A154612(n)+1]`
-/

namespace A138633.P2583790550524849089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138633.P2583790550524849089

namespace A138633

/-- `∩[A067126(n+1), A154612(n)+1]` -/
def P2583790550524849089.Spec : Prop :=
  ∀ n, (P2583790550524849089.a n : ℤ) = A138633 (n + 1)

end A138633

/-! ## A138633.P2184219343979192387

`record[A020639(17*(n+1)+42)]`
-/

namespace A138633.P2184219343979192387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (17 * (n + 1) + 42)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138633.P2184219343979192387

namespace A138633

/-- `record[A020639(17*(n+1)+42)]` -/
def P2184219343979192387.Spec : Prop :=
  ∀ n, P2184219343979192387.a n = A138633 (n + 1)

end A138633

/-! ## A138633.P7318570188327876496

`filter[A154612(n)+1, A010051(#)]`
-/

namespace A138633.P7318570188327876496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154612 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A138633.P7318570188327876496

namespace A138633

/-- `filter[A154612(n)+1, A010051(#)]` -/
def P7318570188327876496.Spec : Prop :=
  ∀ n, P7318570188327876496.a n = A138633 (n + 1)

end A138633

/-! ## A138633.P11158476939052488126

`record[A006530(5*A017041(n+1)-(n+1))]`
-/

namespace A138633.P11158476939052488126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (5 * A017041 (n + 1) - (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138633.P11158476939052488126

namespace A138633

/-- `record[A006530(5*A017041(n+1)-(n+1))]` -/
def P11158476939052488126.Spec : Prop :=
  ∀ n, P11158476939052488126.a n = A138633 (n + 1)

end A138633

/-!
# A138634: Nonnegative integers k such that 17*k-9 is prime.

The programs for A138634, the canonical program `A138634.P7859391578108386486` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138634 has offset 1).

The definition of A138634 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138634.P7859391578108386486

`ceil(A138633(n+1)/17)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A138634

/-- `ceil(A138633(n+1)/17)` -/
def P7859391578108386486.Spec : Prop :=
  ∀ n, P7859391578108386486.a n = A138634 (n + 1)

theorem P7859391578108386486.correct : P7859391578108386486.Spec := by
  intro n
  simp only [A138634, Nat.add_sub_cancel]

end A138634

/-! ## A138634.P7414082784679511800

`floor(p?[a(n-1)+17]/17)+1` with `a(0)=9, a(1)=8`
-/

namespace A138634.P7414082784679511800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [9, 8] fun n f1 =>
  f1 (n - 1) + 17

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 17⌋ + 1

end

end A138634.P7414082784679511800

namespace A138634

/-- `floor(p?[a(n-1)+17]/17)+1` -/
def P7414082784679511800.Spec : Prop :=
  ∀ n, P7414082784679511800.a n = A138634 (n + 1)

end A138634

/-! ## A138634.P7284185415408347631

`lt[A001222(12*lt[n, A283443(n)]+2-n), 2]+1`
-/

namespace A138634.P7284185415408347631
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283443 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (12 * SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 2 - n)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f4 j : ℤ)) n + 1

end

end A138634.P7284185415408347631

namespace A138634

/-- `lt[A001222(12*lt[n, A283443(n)]+2-n), 2]+1` -/
def P7284185415408347631.Spec : Prop :=
  ∀ n, (P7284185415408347631.a n : ℤ) = A138634 (n + 1)

end A138634

/-! ## A138634.P10994206943319539525

`eq[1, A001222(A130824(A130824(n))+1+n)]`
-/

namespace A138634.P10994206943319539525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A130824 (A130824 n).toNat + 1 + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138634.P10994206943319539525

namespace A138634

/-- `eq[1, A001222(A130824(A130824(n))+1+n)]` -/
def P10994206943319539525.Spec : Prop :=
  ∀ n, (P10994206943319539525.a n : ℤ) = A138634 (n + 1)

end A138634

/-! ## A138634.P5765864107045211275

`eq[8, A000005(A018839(2*n))]`
-/

namespace A138634.P5765864107045211275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A018839 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138634.P5765864107045211275

namespace A138634

/-- `eq[8, A000005(A018839(2*n))]` -/
def P5765864107045211275.Spec : Prop :=
  ∀ n, (P5765864107045211275.a n : ℤ) = A138634 (n + 1)

end A138634

/-!
# A138635: a(n) =3*a(n-3)-3*a(n-6)+2*a(n-9).

The programs for A138635, the canonical program `A138635.P15297172901983410713` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138635 has offset 0).

The definition of A138635 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-3)-3*a(n-6)+2*a(n-9)` (program `A138635.P15297172901983410713`, by `A138635.P15297172901983410713.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138635.P15297172901983410713

`3*a(n-3)-3*a(n-6)+2*a(n-9)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=0, a(4)=1, a(5)=1, a(6)=1, a(7)=2, a(8)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A138635

/-- `3*a(n-3)-3*a(n-6)+2*a(n-9)` -/
def P15297172901983410713.Spec : Prop :=
  ∀ n, P15297172901983410713.a n = A138635 n

theorem P15297172901983410713.correct : P15297172901983410713.Spec := by
  intro n
  simp only [A138635]

end A138635

/-! ## A138635.P11450981631061285227

`ogf((x^2+x^4-2x^5+x^6-x^7+x^8)/(1-3x^3+3x^6-2x^9))`
-/

namespace A138635.P11450981631061285227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 0, 1, -2, 1, -1, 1] [1, 0, 0, -3, 0, 0, 3, 0, 0, -2] n

end

end A138635.P11450981631061285227

namespace A138635

/-- `ogf((x^2+x^4-2x^5+x^6-x^7+x^8)/(1-3x^3+3x^6-2x^9))` -/
def P11450981631061285227.Spec : Prop :=
  ∀ n, P11450981631061285227.a n = A138635 n

/-- Found by the tactic `generating_function`. -/
theorem P11450981631061285227.correct : P11450981631061285227.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A138635, Nat.add_sub_cancel, A138635.P11450981631061285227.a, A138635.P15297172901983410713.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A138635

/-! ## A138635.P8359252536808594480

`A024494(A047290(n+2))%(A052953(n+1)-1)`
-/

namespace A138635.P8359252536808594480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A024494 (A047290 (n + 2)).toNat) (A052953 (n + 1) - 1)

end

end A138635.P8359252536808594480

namespace A138635

/-- `A024494(A047290(n+2))%(A052953(n+1)-1)` -/
def P8359252536808594480.Spec : Prop :=
  ∀ n, P8359252536808594480.a n = A138635 n

end A138635

/-! ## A138635.P9013452486926609236

`A004396(A158745(n))-A173862(n+1)`
-/

namespace A138635.P9013452486926609236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A158745 n).toNat - A173862 (n + 1)

end

end A138635.P9013452486926609236

namespace A138635

/-- `A004396(A158745(n))-A173862(n+1)` -/
def P9013452486926609236.Spec : Prop :=
  ∀ n, P9013452486926609236.a n = A138635 n

end A138635

/-! ## A138635.P10592215770255679225

`A376647(2*A187829(n+1))`
-/

namespace A138635.P10592215770255679225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376647 (2 * A187829 (n + 1)).toNat

end

end A138635.P10592215770255679225

namespace A138635

/-- `A376647(2*A187829(n+1))` -/
def P10592215770255679225.Spec : Prop :=
  ∀ n, P10592215770255679225.a n = A138635 n

end A138635

/-!
# A138636: a(n) = 6 * prime(n).

The programs for A138636, the canonical program `A138636.P18275506092715506513` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138636 has offset 1).

The definition of A138636 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*A000040(n+1)` (program `A138636.P18275506092715506513`, by `A138636.P18275506092715506513.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138636.P18275506092715506513

`6*A000040(n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138636

/-- `6*A000040(n+1)` -/
def P18275506092715506513.Spec : Prop :=
  ∀ n, P18275506092715506513.a n = A138636 (n + 1)

theorem P18275506092715506513.correct : P18275506092715506513.Spec := by
  intro n
  simp only [A138636, Nat.add_sub_cancel]

end A138636

/-! ## A138636.P3084393635927371621

`6*p?[round(8*n/7)]`
-/

namespace A138636.P3084393635927371621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138636.P3084393635927371621

namespace A138636

/-- `6*p?[round(8*n/7)]` -/
def P3084393635927371621.Spec : Prop :=
  ∀ n, P3084393635927371621.a n = A138636 (n + 1)

end A138636

/-! ## A138636.P9543494831762500781

`Δ[6*A007504(n)]`
-/

namespace A138636.P9543494831762500781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A138636.P9543494831762500781

namespace A138636

/-- `Δ[6*A007504(n)]` -/
def P9543494831762500781.Spec : Prop :=
  ∀ n, P9543494831762500781.a n = A138636 (n + 1)

end A138636

/-! ## A138636.P9596881149752733904

`A330410(n+1)+1`
-/

namespace A138636.P9596881149752733904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330410 (n + 1) + 1

end

end A138636.P9596881149752733904

namespace A138636

/-- `A330410(n+1)+1` -/
def P9596881149752733904.Spec : Prop :=
  ∀ n, P9596881149752733904.a n = A138636 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9596881149752733904.correct : P9596881149752733904.Spec := by
  intro n
  simp only [A138636, Nat.add_sub_cancel, A138636.P9596881149752733904.a, A138636.P18275506092715506513.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A330410, A330410.P2415443686084045229.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138636

/-! ## A138636.P6463989055579997469

`2*A001748(1+n)`
-/

namespace A138636.P6463989055579997469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001748 (1 + n)

end

end A138636.P6463989055579997469

namespace A138636

/-- `2*A001748(1+n)` -/
def P6463989055579997469.Spec : Prop :=
  ∀ n, P6463989055579997469.a n = A138636 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6463989055579997469.correct : P6463989055579997469.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138636] [A138636.P6463989055579997469.a, A138636.P18275506092715506513.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a]

end A138636

/-! ## A138636.P13393284544244832418

`3*A100484(n+1)`
-/

namespace A138636.P13393284544244832418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A100484 (n + 1)

end

end A138636.P13393284544244832418

namespace A138636

/-- `3*A100484(n+1)` -/
def P13393284544244832418.Spec : Prop :=
  ∀ n, P13393284544244832418.a n = A138636 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13393284544244832418.correct : P13393284544244832418.Spec := by
  intro n
  simp only [A138636, Nat.add_sub_cancel, A138636.P13393284544244832418.a, A138636.P18275506092715506513.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A100484, A100484.P9678625670825099636.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138636

/-! ## A138636.P15417604304241428878

`A129071(n+1)-7`
-/

namespace A138636.P15417604304241428878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129071 (n + 1) - 7

end

end A138636.P15417604304241428878

namespace A138636

/-- `A129071(n+1)-7` -/
def P15417604304241428878.Spec : Prop :=
  ∀ n, P15417604304241428878.a n = A138636 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15417604304241428878.correct : P15417604304241428878.Spec := by
  intro n
  simp only [A138636, Nat.add_sub_cancel, A138636.P15417604304241428878.a, A138636.P18275506092715506513.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129071, A129071.P12117128813833994904.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138636

/-! ## A138636.P17042995978635131506

`3*sqrt(A069262(n+1))`
-/

namespace A138636.P17042995978635131506
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  3 * Real.sqrt (A069262 (n + 1) : ℝ)

end

end A138636.P17042995978635131506

namespace A138636

/-- `3*sqrt(A069262(n+1))` -/
def P17042995978635131506.Spec : Prop :=
  ∀ n, P17042995978635131506.a n = (A138636 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17042995978635131506.correct : P17042995978635131506.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138636] [A138636.P17042995978635131506.a, A138636.P18275506092715506513.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A069262, A069262.P1637468412186767431.a]

end A138636

/-! ## A138636.P15478411675251632814

`3*(A037168(n+1)+2)`
-/

namespace A138636.P15478411675251632814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A037168 (n + 1) + 2)

end

end A138636.P15478411675251632814

namespace A138636

/-- `3*(A037168(n+1)+2)` -/
def P15478411675251632814.Spec : Prop :=
  ∀ n, P15478411675251632814.a n = A138636 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15478411675251632814.correct : P15478411675251632814.Spec := by
  intro n
  simp only [A138636, Nat.add_sub_cancel, A138636.P15478411675251632814.a, A138636.P18275506092715506513.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A037168, A037168.P225285487484933431.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138636

/-! ## A138636.P649515361206162762

`3*(A072055(n+1)-1)`
-/

namespace A138636.P649515361206162762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A072055 (n + 1) - 1)

end

end A138636.P649515361206162762

namespace A138636

/-- `3*(A072055(n+1)-1)` -/
def P649515361206162762.Spec : Prop :=
  ∀ n, P649515361206162762.a n = A138636 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P649515361206162762.correct : P649515361206162762.Spec := by
  intro n
  simp only [A138636, Nat.add_sub_cancel, A138636.P649515361206162762.a, A138636.P18275506092715506513.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A072055, A072055.P8252801676711237860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138636

/-! ## A138636.P4582922597397614146

`3*(A089241(n+1)-2)`
-/

namespace A138636.P4582922597397614146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A089241 (n + 1) - 2)

end

end A138636.P4582922597397614146

namespace A138636

/-- `3*(A089241(n+1)-2)` -/
def P4582922597397614146.Spec : Prop :=
  ∀ n, P4582922597397614146.a n = A138636 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4582922597397614146.correct : P4582922597397614146.Spec := by
  intro n
  simp only [A138636, Nat.add_sub_cancel, A138636.P4582922597397614146.a, A138636.P18275506092715506513.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089241, A089241.P14705987553220613803.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138636

/-! ## A138636.P8691321023798411313

`3*(A131426(n+1)+3)`
-/

namespace A138636.P8691321023798411313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A131426 (n + 1) + 3)

end

end A138636.P8691321023798411313

namespace A138636

/-- `3*(A131426(n+1)+3)` -/
def P8691321023798411313.Spec : Prop :=
  ∀ n, P8691321023798411313.a n = A138636 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8691321023798411313.correct : P8691321023798411313.Spec := by
  intro n
  simp only [A138636, Nat.add_sub_cancel, A138636.P8691321023798411313.a, A138636.P18275506092715506513.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A131426, A131426.P1992533446428371945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138636

/-! ## A138636.P16985835590111330515

`3/2*A001749(n+1)`
-/

namespace A138636.P16985835590111330515
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 2 * (A001749 (n + 1) : ℚ)

end

end A138636.P16985835590111330515

namespace A138636

/-- `3/2*A001749(n+1)` -/
def P16985835590111330515.Spec : Prop :=
  ∀ n, P16985835590111330515.a n = (A138636 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16985835590111330515.correct : P16985835590111330515.Spec := by
  intro n
  simp only [A138636, Nat.add_sub_cancel, A138636.P16985835590111330515.a, A138636.P18275506092715506513.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138636

/-! ## A138636.P14429430550931699626

`3*(2*A040976(n+1)+3)+3`
-/

namespace A138636.P14429430550931699626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (2 * A040976 (n + 1) + 3) + 3

end

end A138636.P14429430550931699626

namespace A138636

/-- `3*(2*A040976(n+1)+3)+3` -/
def P14429430550931699626.Spec : Prop :=
  ∀ n, P14429430550931699626.a n = A138636 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14429430550931699626.correct : P14429430550931699626.Spec := by
  intro n
  simp only [A138636, Nat.add_sub_cancel, A138636.P14429430550931699626.a, A138636.P18275506092715506513.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138636

/-! ## A138636.P12985691819829682922

`2*3*A000040(2*n-(n-1))`
-/

namespace A138636.P12985691819829682922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (3 * A000040 ((2 * n : ℤ) - ((n : ℤ) - 1)).toNat)

end

end A138636.P12985691819829682922

namespace A138636

/-- `2*3*A000040(2*n-(n-1))` -/
def P12985691819829682922.Spec : Prop :=
  ∀ n, P12985691819829682922.a n = A138636 (n + 1)

end A138636

/-! ## A138636.P18483606822278904

`A010693(n)*A107620(n+1)`
-/

namespace A138636.P18483606822278904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010693 n * A107620 (n + 1)

end

end A138636.P18483606822278904

namespace A138636

/-- `A010693(n)*A107620(n+1)` -/
def P18483606822278904.Spec : Prop :=
  ∀ n, P18483606822278904.a n = A138636 (n + 1)

end A138636

/-! ## A138636.P16802728680547171269

`A107621(n+1)*A176059(n)`
-/

namespace A138636.P16802728680547171269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107621 (n + 1) * A176059 n

end

end A138636.P16802728680547171269

namespace A138636

/-- `A107621(n+1)*A176059(n)` -/
def P16802728680547171269.Spec : Prop :=
  ∀ n, P16802728680547171269.a n = A138636 (n + 1)

end A138636

/-! ## A138636.P12245014531947692043

`lcm(A010704(n), A107621(n+1))`
-/

namespace A138636.P12245014531947692043
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010704 n) (A107621 (n + 1))

end

end A138636.P12245014531947692043

namespace A138636

/-- `lcm(A010704(n), A107621(n+1))` -/
def P12245014531947692043.Spec : Prop :=
  ∀ n, (P12245014531947692043.a n : ℤ) = A138636 (n + 1)

end A138636

/-! ## A138636.P13182054823612675530

`A001750(n+1)+A000040(n+1)`
-/

namespace A138636.P13182054823612675530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001750 (n + 1) + A000040 (n + 1)

end

end A138636.P13182054823612675530

namespace A138636

/-- `A001750(n+1)+A000040(n+1)` -/
def P13182054823612675530.Spec : Prop :=
  ∀ n, P13182054823612675530.a n = A138636 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13182054823612675530.correct : P13182054823612675530.Spec := by
  intro n
  simp only [A138636, Nat.add_sub_cancel, A138636.P13182054823612675530.a, A138636.P18275506092715506513.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001750, A001750.P4133817528224649628.f1, A001750.P4133817528224649628.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138636

/-! ## A138636.P368362237978599197

`A001748(n+1)+A001748(n+1)`
-/

namespace A138636.P368362237978599197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001748 (n + 1) + A001748 (n + 1)

end

end A138636.P368362237978599197

namespace A138636

/-- `A001748(n+1)+A001748(n+1)` -/
def P368362237978599197.Spec : Prop :=
  ∀ n, P368362237978599197.a n = A138636 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P368362237978599197.correct : P368362237978599197.Spec := by
  intro n
  simp only [A138636, Nat.add_sub_cancel, A138636.P368362237978599197.a, A138636.P18275506092715506513.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138636

/-!
# A138637: Products of prime quadruples.

The programs for A138637, there is no canonical definition to state claims against.
-/

/-! ## A138637.P16648603558361527126

`(A056777(n+1)+12)*A056777(n+1)`
-/

namespace A138637.P16648603558361527126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A056777 (n + 1) + 12) * A056777 (n + 1)

end

end A138637.P16648603558361527126

/-! ## A138637.P15337421793192793202

`A046302(A064026(n+2))`
-/

namespace A138637.P15337421793192793202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046302 (A064026 (n + 2)).toNat

end

end A138637.P15337421793192793202

/-!
# A138638: Primes of form 19*n-1.

The programs for A138638, the canonical program `A138638.P12754287615835535040` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138638 has offset 1).

The definition of A138638 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A138638.anchor (n : ℕ) (hn : 1 ≤ n) : A138638 n = (Nat.nth (fun p => p.Prime ∧ p % 19 ∈ ({18} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A138.A138638`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138638.P12754287615835535040

`∪[A142688(n+1), A142700(n+1)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138638

/-- `∪[A142688(n+1), A142700(n+1)]` -/
def P12754287615835535040.Spec : Prop :=
  ∀ n, (P12754287615835535040.a n : ℤ) = A138638 (n + 1)

theorem P12754287615835535040.correct : P12754287615835535040.Spec := by
  intro n
  simp only [A138638, Nat.add_sub_cancel]

end A138638

/-! ## A138638.P8941716964127137519

`p?[19*n-1]`
-/

namespace A138638.P8941716964127137519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (19 * n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138638.P8941716964127137519

namespace A138638

/-- `p?[19*n-1]` -/
def P8941716964127137519.Spec : Prop :=
  ∀ n, P8941716964127137519.a n = A138638 (n + 1)

end A138638

/-! ## A138638.P7309223423581186296

`or(1, p?[37*(n+1)+n])`
-/

namespace A138638.P7309223423581186296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  37 * (n + 1) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A138638.P7309223423581186296

namespace A138638

/-- `or(1, p?[37*(n+1)+n])` -/
def P7309223423581186296.Spec : Prop :=
  ∀ n, (P7309223423581186296.a n : ℤ) = A138638 (n + 1)

end A138638

/-! ## A138638.P8845410363267464964

`record[A020639(19*(n+1)+18)]`
-/

namespace A138638.P8845410363267464964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (19 * (n + 1) + 18)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138638.P8845410363267464964

namespace A138638

/-- `record[A020639(19*(n+1)+18)]` -/
def P8845410363267464964.Spec : Prop :=
  ∀ n, P8845410363267464964.a n = A138638 (n + 1)

end A138638

/-! ## A138638.P2248557886493502408

`record[A006530(38*(n+1)-1)]`
-/

namespace A138638.P2248557886493502408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (38 * (n + 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138638.P2248557886493502408

namespace A138638

/-- `record[A006530(38*(n+1)-1)]` -/
def P2248557886493502408.Spec : Prop :=
  ∀ n, P2248557886493502408.a n = A138638 (n + 1)

end A138638

/-! ## A138638.P12058527587618597705

`filter[19*(n+1)-1, A010051(#)]`
-/

namespace A138638.P12058527587618597705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (19 * (n + 1) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A138638.P12058527587618597705

namespace A138638

/-- `filter[19*(n+1)-1, A010051(#)]` -/
def P12058527587618597705.Spec : Prop :=
  ∀ n, P12058527587618597705.a n = A138638 (n + 1)

end A138638

/-! ## A138638.P1666099069172915438

`filter[A113541(2*(n+1)), A355937(#)]`
-/

namespace A138638.P1666099069172915438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113541 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355937 (f1 j).toNat = 1) n)

end

end A138638.P1666099069172915438

namespace A138638

/-- `filter[A113541(2*(n+1)), A355937(#)]` -/
def P1666099069172915438.Spec : Prop :=
  ∀ n, P1666099069172915438.a n = A138638 (n + 1)

end A138638

/-! ## A138638.P12696709945765703475

`∩[A113541(n+1), A191063(n+1)]`
-/

namespace A138638.P12696709945765703475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113541 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191063 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138638.P12696709945765703475

namespace A138638

/-- `∩[A113541(n+1), A191063(n+1)]` -/
def P12696709945765703475.Spec : Prop :=
  ∀ n, (P12696709945765703475.a n : ℤ) = A138638 (n + 1)

end A138638

/-! ## A138638.P14199605880014328567

`filter[A113541(2*(n+1)), A302777(#)]`
-/

namespace A138638.P14199605880014328567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113541 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A302777 (f1 j).toNat = 1) n)

end

end A138638.P14199605880014328567

namespace A138638

/-- `filter[A113541(2*(n+1)), A302777(#)]` -/
def P14199605880014328567.Spec : Prop :=
  ∀ n, P14199605880014328567.a n = A138638 (n + 1)

end A138638

/-! ## A138638.P5524504776658728763

`filter[A113541(2*(n+1)), A323152(#)]`
-/

namespace A138638.P5524504776658728763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113541 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A138638.P5524504776658728763

namespace A138638

/-- `filter[A113541(2*(n+1)), A323152(#)]` -/
def P5524504776658728763.Spec : Prop :=
  ∀ n, P5524504776658728763.a n = A138638 (n + 1)

end A138638

/-! ## A138638.P4581762933837620421

`filter[A113541(2*(n+1)), A323153(#)]`
-/

namespace A138638.P4581762933837620421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113541 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A138638.P4581762933837620421

namespace A138638

/-- `filter[A113541(2*(n+1)), A323153(#)]` -/
def P4581762933837620421.Spec : Prop :=
  ∀ n, P4581762933837620421.a n = A138638 (n + 1)

end A138638

/-! ## A138638.P8536344656588430336

`filter[A113541(2*(n+1)), A174275(#)]`
-/

namespace A138638.P8536344656588430336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113541 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174275 (f1 j).toNat = 1) n)

end

end A138638.P8536344656588430336

namespace A138638

/-- `filter[A113541(2*(n+1)), A174275(#)]` -/
def P8536344656588430336.Spec : Prop :=
  ∀ n, P8536344656588430336.a n = A138638 (n + 1)

end A138638

/-!
# A138639: Nonnegative integers n such that 19*n-1 is prime.

The programs for A138639, the canonical program `A138639.P4190226665619492302` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138639 has offset 1).

The definition of A138639 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138639.P4190226665619492302

`ceil(A138638(n+1)/19)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A138639

/-- `ceil(A138638(n+1)/19)` -/
def P4190226665619492302.Spec : Prop :=
  ∀ n, P4190226665619492302.a n = A138639 (n + 1)

theorem P4190226665619492302.correct : P4190226665619492302.Spec := by
  intro n
  simp only [A138639, Nat.add_sub_cancel]

end A138639

/-! ## A138639.P13052354618890817416

`round(A138638(1+n)/19)`
-/

namespace A138639.P13052354618890817416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A138638 (1 + n) : ℚ) / 19)

end

end A138639.P13052354618890817416

namespace A138639

/-- `round(A138638(1+n)/19)` -/
def P13052354618890817416.Spec : Prop :=
  ∀ n, P13052354618890817416.a n = A138639 (n + 1)

end A138639

/-! ## A138639.P16705508411202145374

`ceil(p?[19*n-1]/19)`
-/

namespace A138639.P16705508411202145374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (19 * n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 19⌉

end

end A138639.P16705508411202145374

namespace A138639

/-- `ceil(p?[19*n-1]/19)` -/
def P16705508411202145374.Spec : Prop :=
  ∀ n, P16705508411202145374.a n = A138639 (n + 1)

end A138639

/-! ## A138639.P10479338262340884726

`A014681(floor(A138638(n+1)/19))`
-/

namespace A138639.P10479338262340884726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 ⌊(A138638 (n + 1) : ℚ) / 19⌋.toNat

end

end A138639.P10479338262340884726

namespace A138639

/-- `A014681(floor(A138638(n+1)/19))` -/
def P10479338262340884726.Spec : Prop :=
  ∀ n, P10479338262340884726.a n = A138639 (n + 1)

end A138639

/-! ## A138639.P157910795814069091

`eq[1, A001222(abs(n+1-20*n))]`
-/

namespace A138639.P157910795814069091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 |(n + 1 : ℤ) - (20 * n : ℤ)|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138639.P157910795814069091

namespace A138639

/-- `eq[1, A001222(abs(n+1-20*n))]` -/
def P157910795814069091.Spec : Prop :=
  ∀ n, (P157910795814069091.a n : ℤ) = A138639 (n + 1)

end A138639

/-! ## A138639.P1442215457614477491

`lt[A001222(18*(n+1)+n), 2]+1`
-/

namespace A138639.P1442215457614477491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (18 * (n + 1) + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A138639.P1442215457614477491

namespace A138639

/-- `lt[A001222(18*(n+1)+n), 2]+1` -/
def P1442215457614477491.Spec : Prop :=
  ∀ n, (P1442215457614477491.a n : ℤ) = A138639 (n + 1)

end A138639

/-! ## A138639.P17280699412670150253

`lt[A000005(18*(n+1)+n)², 14]+1`
-/

namespace A138639.P17280699412670150253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (18 * (n + 1) + n) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  14

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A138639.P17280699412670150253

namespace A138639

/-- `lt[A000005(18*(n+1)+n)², 14]+1` -/
def P17280699412670150253.Spec : Prop :=
  ∀ n, (P17280699412670150253.a n : ℤ) = A138639 (n + 1)

end A138639

/-! ## A138639.P17322791937570370624

`eq[A059841(n), A175078(A215144(n))]`
-/

namespace A138639.P17322791937570370624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (A215144 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A138639.P17322791937570370624

namespace A138639

/-- `eq[A059841(n), A175078(A215144(n))]` -/
def P17322791937570370624.Spec : Prop :=
  ∀ n, (P17322791937570370624.a n : ℤ) = A138639 (n + 1)

end A138639

/-!
# A138640: Primes of form 19*n-2.

The programs for A138640, the canonical program `A138640.P14203383669018237772` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138640 has offset 1).

The definition of A138640 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A138640.anchor (n : ℕ) (hn : 1 ≤ n) : A138640 n = (Nat.nth (fun p => p.Prime ∧ p % 19 ∈ ({17} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A138.A138640`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138640.P14203383669018237772

`∪[A142676(n+1), A142699(n+1)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138640

/-- `∪[A142676(n+1), A142699(n+1)]` -/
def P14203383669018237772.Spec : Prop :=
  ∀ n, (P14203383669018237772.a n : ℤ) = A138640 (n + 1)

theorem P14203383669018237772.correct : P14203383669018237772.Spec := by
  intro n
  simp only [A138640, Nat.add_sub_cancel]

end A138640

/-! ## A138640.P9350302756732324170

`p?[19*n-2]`
-/

namespace A138640.P9350302756732324170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (19 * n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138640.P9350302756732324170

namespace A138640

/-- `p?[19*n-2]` -/
def P9350302756732324170.Spec : Prop :=
  ∀ n, P9350302756732324170.a n = A138640 (n + 1)

end A138640

/-! ## A138640.P4804421893235727360

`∩[A004139(n+1), A239129(n+1)+n]`
-/

namespace A138640.P4804421893235727360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239129 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138640.P4804421893235727360

namespace A138640

/-- `∩[A004139(n+1), A239129(n+1)+n]` -/
def P4804421893235727360.Spec : Prop :=
  ∀ n, (P4804421893235727360.a n : ℤ) = A138640 (n + 1)

end A138640

/-! ## A138640.P10203768083040837239

`∩[A157996(n+1), A239129(n+1)+n]`
-/

namespace A138640.P10203768083040837239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157996 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239129 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138640.P10203768083040837239

namespace A138640

/-- `∩[A157996(n+1), A239129(n+1)+n]` -/
def P10203768083040837239.Spec : Prop :=
  ∀ n, (P10203768083040837239.a n : ℤ) = A138640 (n + 1)

end A138640

/-! ## A138640.P3374274222475461825

`record[A020639(19*n+17)]`
-/

namespace A138640.P3374274222475461825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (19 * n + 17)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138640.P3374274222475461825

namespace A138640

/-- `record[A020639(19*n+17)]` -/
def P3374274222475461825.Spec : Prop :=
  ∀ n, P3374274222475461825.a n = A138640 (n + 1)

end A138640

/-! ## A138640.P1788371320204135531

`filter[19*(n+1)-2, A010051(#)]`
-/

namespace A138640.P1788371320204135531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (19 * (n + 1) : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A138640.P1788371320204135531

namespace A138640

/-- `filter[19*(n+1)-2, A010051(#)]` -/
def P1788371320204135531.Spec : Prop :=
  ∀ n, P1788371320204135531.a n = A138640 (n + 1)

end A138640

/-! ## A138640.P10156230021134316728

`A000265(p?[A195035(n+1)+2*(n+1)])`
-/

namespace A138640.P10156230021134316728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195035 (n + 1) + (2 * (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A138640.P10156230021134316728

namespace A138640

/-- `A000265(p?[A195035(n+1)+2*(n+1)])` -/
def P10156230021134316728.Spec : Prop :=
  ∀ n, P10156230021134316728.a n = A138640 (n + 1)

end A138640

/-! ## A138640.P1723793135551803147

`∩[A017353(2*n+1)-n, A000040(n+2)]`
-/

namespace A138640.P1723793135551803147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017353 (2 * n + 1) - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138640.P1723793135551803147

namespace A138640

/-- `∩[A017353(2*n+1)-n, A000040(n+2)]` -/
def P1723793135551803147.Spec : Prop :=
  ∀ n, (P1723793135551803147.a n : ℤ) = A138640 (n + 1)

end A138640

/-! ## A138640.P8253864331653726922

`∩[A106863(n+1), A315676(n)]`
-/

namespace A138640.P8253864331653726922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106863 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315676 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138640.P8253864331653726922

namespace A138640

/-- `∩[A106863(n+1), A315676(n)]` -/
def P8253864331653726922.Spec : Prop :=
  ∀ n, (P8253864331653726922.a n : ℤ) = A138640 (n + 1)

end A138640

/-! ## A138640.P8637509318062384758

`∩[A191019(n+1), A315676(n)]`
-/

namespace A138640.P8637509318062384758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191019 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315676 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138640.P8637509318062384758

namespace A138640

/-- `∩[A191019(n+1), A315676(n)]` -/
def P8637509318062384758.Spec : Prop :=
  ∀ n, (P8637509318062384758.a n : ℤ) = A138640 (n + 1)

end A138640

/-!
# A138641: Nonnegative integers n such that 19*n-2 is prime.

The programs for A138641, the canonical program `A138641.P4169465508074254617` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138641 has offset 1).

The definition of A138641 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138641.P4169465508074254617

`A108977(1+n)+1`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A138641

/-- `A108977(1+n)+1` -/
def P4169465508074254617.Spec : Prop :=
  ∀ n, P4169465508074254617.a n = A138641 (n + 1)

theorem P4169465508074254617.correct : P4169465508074254617.Spec := by
  intro n
  simp only [A138641, Nat.add_sub_cancel]

end A138641

/-! ## A138641.P3096592796794026411

`ceil(A138640(1+n)/19)`
-/

namespace A138641.P3096592796794026411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A138640 (1 + n) : ℚ) / 19⌉

end

end A138641.P3096592796794026411

namespace A138641

/-- `ceil(A138640(1+n)/19)` -/
def P3096592796794026411.Spec : Prop :=
  ∀ n, P3096592796794026411.a n = A138641 (n + 1)

end A138641

/-! ## A138641.P11620135192592309832

`round(A138640(n+1)/19)`
-/

namespace A138641.P11620135192592309832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A138640 (n + 1) : ℚ) / 19)

end

end A138641.P11620135192592309832

namespace A138641

/-- `round(A138640(n+1)/19)` -/
def P11620135192592309832.Spec : Prop :=
  ∀ n, P11620135192592309832.a n = A138641 (n + 1)

end A138641

/-! ## A138641.P13092219383780641712

`ceil(p?[19*n-2]/19)`
-/

namespace A138641.P13092219383780641712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (19 * n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 19⌉

end

end A138641.P13092219383780641712

namespace A138641

/-- `ceil(p?[19*n-2]/19)` -/
def P13092219383780641712.Spec : Prop :=
  ∀ n, P13092219383780641712.a n = A138641 (n + 1)

end A138641

/-! ## A138641.P17128801028889753680

`round(p?[19*n-2]/19)`
-/

namespace A138641.P17128801028889753680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (19 * n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 19)

end

end A138641.P17128801028889753680

namespace A138641

/-- `round(p?[19*n-2]/19)` -/
def P17128801028889753680.Spec : Prop :=
  ∀ n, P17128801028889753680.a n = A138641 (n + 1)

end A138641

/-! ## A138641.P18303743454514215323

`floor(p?[19*n-2]/19)+1`
-/

namespace A138641.P18303743454514215323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (19 * n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 19⌋ + 1

end

end A138641.P18303743454514215323

namespace A138641

/-- `floor(p?[19*n-2]/19)+1` -/
def P18303743454514215323.Spec : Prop :=
  ∀ n, P18303743454514215323.a n = A138641 (n + 1)

end A138641

/-! ## A138641.P15565677272956783002

`A004442(A108977(n+1))`
-/

namespace A138641.P15565677272956783002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A108977 (n + 1)).toNat

end

end A138641.P15565677272956783002

namespace A138641

/-- `A004442(A108977(n+1))` -/
def P15565677272956783002.Spec : Prop :=
  ∀ n, P15565677272956783002.a n = A138641 (n + 1)

end A138641

/-! ## A138641.P7576373836221723265

`eq[1, A061358(19*n)]`
-/

namespace A138641.P7576373836221723265
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061358 (19 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138641.P7576373836221723265

namespace A138641

/-- `eq[1, A061358(19*n)]` -/
def P7576373836221723265.Spec : Prop :=
  ∀ n, (P7576373836221723265.a n : ℤ) = A138641 (n + 1)

end A138641

/-!
# A138642: Primes of form 19*n-3.

The programs for A138642, the canonical program `A138642.P13385308254066036135` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138642 has offset 1).

The definition of A138642 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A138642.anchor (n : ℕ) (hn : 1 ≤ n) : A138642 n = (Nat.nth (fun p => p.Prime ∧ p % 19 ∈ ({16} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A138.A138642`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138642.P3677119116695559245

`19*A138643(n+1)-3`
-/

namespace A138642.P3677119116695559245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  19 * A138643 (n + 1) - 3

end

end A138642.P3677119116695559245

namespace A138642

/-- `19*A138643(n+1)-3` -/
def P3677119116695559245.Spec : Prop :=
  ∀ n, P3677119116695559245.a n = A138642 (n + 1)

end A138642

/-! ## A138642.P13385308254066036135

`∪[A142675(n+1), A142687(n+1)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138642

/-- `∪[A142675(n+1), A142687(n+1)]` -/
def P13385308254066036135.Spec : Prop :=
  ∀ n, (P13385308254066036135.a n : ℤ) = A138642 (n + 1)

theorem P13385308254066036135.correct : P13385308254066036135.Spec := by
  intro n
  simp only [A138642, Nat.add_sub_cancel]

end A138642

/-! ## A138642.P10657879056374436500

`p?[19*n-3]`
-/

namespace A138642.P10657879056374436500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (19 * n : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138642.P10657879056374436500

namespace A138642

/-- `p?[19*n-3]` -/
def P10657879056374436500.Spec : Prop :=
  ∀ n, P10657879056374436500.a n = A138642 (n + 1)

end A138642

/-! ## A138642.P7284980834968100098

`or(1, p?[19*n+16])`
-/

namespace A138642.P7284980834968100098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  19 * n + 16

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A138642.P7284980834968100098

namespace A138642

/-- `or(1, p?[19*n+16])` -/
def P7284980834968100098.Spec : Prop :=
  ∀ n, (P7284980834968100098.a n : ℤ) = A138642 (n + 1)

end A138642

/-! ## A138642.P14735623609087077798

`A000027(p?[n+1+3*A016969(n)])`
-/

namespace A138642.P14735623609087077798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + 3 * A016969 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A138642.P14735623609087077798

namespace A138642

/-- `A000027(p?[n+1+3*A016969(n)])` -/
def P14735623609087077798.Spec : Prop :=
  ∀ n, P14735623609087077798.a n = A138642 (n + 1)

end A138642

/-! ## A138642.P16590091334762324325

`∩[A004139(n+2), A239129(n+2)+n]`
-/

namespace A138642.P16590091334762324325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239129 (n + 2) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138642.P16590091334762324325

namespace A138642

/-- `∩[A004139(n+2), A239129(n+2)+n]` -/
def P16590091334762324325.Spec : Prop :=
  ∀ n, (P16590091334762324325.a n : ℤ) = A138642 (n + 1)

end A138642

/-! ## A138642.P13592806515779637675

`∩[A157996(n+2), A239129(n+2)+n]`
-/

namespace A138642.P13592806515779637675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157996 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239129 (n + 2) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138642.P13592806515779637675

namespace A138642

/-- `∩[A157996(n+2), A239129(n+2)+n]` -/
def P13592806515779637675.Spec : Prop :=
  ∀ n, (P13592806515779637675.a n : ℤ) = A138642 (n + 1)

end A138642

/-! ## A138642.P17741332455066125547

`filter[19*(n+1)-3, A010051(#)]`
-/

namespace A138642.P17741332455066125547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (19 * (n + 1) : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A138642.P17741332455066125547

namespace A138642

/-- `filter[19*(n+1)-3, A010051(#)]` -/
def P17741332455066125547.Spec : Prop :=
  ∀ n, P17741332455066125547.a n = A138642 (n + 1)

end A138642

/-! ## A138642.P2049752654964099492

`record[A006530(18*(n+4)+n+1)]`
-/

namespace A138642.P2049752654964099492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (18 * (n + 4) + (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138642.P2049752654964099492

namespace A138642

/-- `record[A006530(18*(n+4)+n+1)]` -/
def P2049752654964099492.Spec : Prop :=
  ∀ n, P2049752654964099492.a n = A138642 (n + 1)

end A138642

/-! ## A138642.P9313622121514069878

`record[A020639(A161705(n+4)+n)]`
-/

namespace A138642.P9313622121514069878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A161705 (n + 4) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138642.P9313622121514069878

namespace A138642

/-- `record[A020639(A161705(n+4)+n)]` -/
def P9313622121514069878.Spec : Prop :=
  ∀ n, P9313622121514069878.a n = A138642 (n + 1)

end A138642

/-! ## A138642.P7478657522556518852

`∩[A160912(2*n+1)-n, A000040(n+2)]`
-/

namespace A138642.P7478657522556518852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160912 (2 * n + 1) - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138642.P7478657522556518852

namespace A138642

/-- `∩[A160912(2*n+1)-n, A000040(n+2)]` -/
def P7478657522556518852.Spec : Prop :=
  ∀ n, (P7478657522556518852.a n : ℤ) = A138642 (n + 1)

end A138642

/-!
# A138643: Nonnegative integers k such that 19*k-3 is prime.

The programs for A138643, the canonical program `A138643.P7182174637944108036` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138643 has offset 1).

The definition of A138643 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138643.P7182174637944108036

`ceil(A138642(1+n)/19)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A138643

/-- `ceil(A138642(1+n)/19)` -/
def P7182174637944108036.Spec : Prop :=
  ∀ n, P7182174637944108036.a n = A138643 (n + 1)

theorem P7182174637944108036.correct : P7182174637944108036.Spec := by
  intro n
  simp only [A138643, Nat.add_sub_cancel]

end A138643

/-! ## A138643.P10489226068826976930

`round(A138642(n+1)/19)`
-/

namespace A138643.P10489226068826976930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A138642 (n + 1) : ℚ) / 19)

end

end A138643.P10489226068826976930

namespace A138643

/-- `round(A138642(n+1)/19)` -/
def P10489226068826976930.Spec : Prop :=
  ∀ n, P10489226068826976930.a n = A138643 (n + 1)

end A138643

/-! ## A138643.P8215528644889464456

`eq[2, A001222(A306331(2*(n+1))+1)]+1`
-/

namespace A138643.P8215528644889464456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A306331 (2 * (n + 1)) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A138643.P8215528644889464456

namespace A138643

/-- `eq[2, A001222(A306331(2*(n+1))+1)]+1` -/
def P8215528644889464456.Spec : Prop :=
  ∀ n, (P8215528644889464456.a n : ℤ) = A138643 (n + 1)

end A138643

/-!
# A138644: Primes p such that 5*p+2 is composite.

The programs for A138644, there is no canonical definition to state claims against.
-/

/-! ## A138644.P14328584246850666167

`A000040(lt[A280720(1+n), 1]+1)`
-/

namespace A138644.P14328584246850666167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280720 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1)

end

end A138644.P14328584246850666167

/-! ## A138644.P7200032751030357007

`record[gcd(A000040(n+1), A280720(n+1))]`
-/

namespace A138644.P7200032751030357007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000040 (n + 1)) (A280720 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138644.P7200032751030357007

/-! ## A138644.P2032547656867093582

`p?[A000040(n+2)-A280720(n+2)²]`
-/

namespace A138644.P2032547656867093582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) - A280720 (n + 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138644.P2032547656867093582

/-! ## A138644.P17822010671201673163

`p?[A010051(A017353(n))+A005408(n)]`
-/

namespace A138644.P17822010671201673163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A017353 n).toNat + A005408 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138644.P17822010671201673163

/-! ## A138644.P16880196330540023956

`p?[A323162(A017353(n))+A005843(n)]`
-/

namespace A138644.P16880196330540023956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323162 (A017353 n).toNat + A005843 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138644.P16880196330540023956

/-! ## A138644.P2956179553258678324

`p?[lt[1, A001222(5*n+2)]]`
-/

namespace A138644.P2956179553258678324
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (5 * n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138644.P2956179553258678324

/-! ## A138644.P4495373996549147521

`record[A006530(lt[1, A001222(4*(n+1)+3+n)]+1)]`
-/

namespace A138644.P4495373996549147521
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (4 * (n + 1) + 3 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138644.P4495373996549147521

/-! ## A138644.P3965587264668288727

`lt[A107393(n), A107393(A008587(n)+2)]`
-/

namespace A138644.P3965587264668288727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 (A008587 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A138644.P3965587264668288727

/-! ## A138644.P3089933189324901453

`p?[n*A208645(5*n)]`
-/

namespace A138644.P3089933189324901453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A208645 (5 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138644.P3089933189324901453

/-! ## A138644.P10819909008439690165

`p?[lt[A014963(5*(n+1)+2), n+2]+1]`
-/

namespace A138644.P10819909008439690165
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (5 * (n + 1) + 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138644.P10819909008439690165

/-! ## A138644.P10940441282115480006

`p?[n-A055671(A008587(n)+2)]`
-/

namespace A138644.P10940441282115480006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A055671 (A008587 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138644.P10940441282115480006

/-! ## A138644.P418649513357692595

`p?[A208645(A008574(n+1)+n+1)+n]`
-/

namespace A138644.P418649513357692595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208645 (A008574 (n + 1) + (n + 1 : ℤ)).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138644.P418649513357692595

/-! ## A138644.P5087011134855807019

`p?[n-A174956(A017317(n))]`
-/

namespace A138644.P5087011134855807019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A174956 (A017317 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138644.P5087011134855807019

/-! ## A138644.P6693828760353441612

`p?[gcd(n, A046926(A017341(n)))]`
-/

namespace A138644.P6693828760353441612
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A046926 (A017341 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138644.P6693828760353441612

/-!
# A138645: Primes p such that 7*p+2 is composite.

The programs for A138645, the canonical program `A138645.P15363821371440670128` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138645 has offset 1).

The definition of A138645 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1420 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138645.P15363821371440670128

`p?[A010051(7*n+2)+n]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138645

/-- `p?[A010051(7*n+2)+n]` -/
def P15363821371440670128.Spec : Prop :=
  ∀ n, P15363821371440670128.a n = A138645 (n + 1)

theorem P15363821371440670128.correct : P15363821371440670128.Spec := by
  intro n
  simp only [A138645, Nat.add_sub_cancel]

end A138645

/-! ## A138645.P16222276244313655743

`p?[A153351(n+1)]`
-/

namespace A138645.P16222276244313655743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153351 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138645.P16222276244313655743

namespace A138645

/-- `p?[A153351(n+1)]` -/
def P16222276244313655743.Spec : Prop :=
  ∀ n, P16222276244313655743.a n = A138645 (n + 1)

end A138645

/-! ## A138645.P862647127204290244

`p?[comp[A105772(n+1)]]`
-/

namespace A138645.P862647127204290244
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105772 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138645.P862647127204290244

namespace A138645

/-- `p?[comp[A105772(n+1)]]` -/
def P862647127204290244.Spec : Prop :=
  ∀ n, (P862647127204290244.a n : ℤ) = A138645 (n + 1)

end A138645

/-! ## A138645.P13346210988029868213

`p?[lt[1, A001222(7*n+2)]]`
-/

namespace A138645.P13346210988029868213
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (7 * n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138645.P13346210988029868213

namespace A138645

/-- `p?[lt[1, A001222(7*n+2)]]` -/
def P13346210988029868213.Spec : Prop :=
  ∀ n, (P13346210988029868213.a n : ℤ) = A138645 (n + 1)

end A138645

/-! ## A138645.P529322398527881306

`record[A020639(A153351(n+2))]`
-/

namespace A138645.P529322398527881306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A153351 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138645.P529322398527881306

namespace A138645

/-- `record[A020639(A153351(n+2))]` -/
def P529322398527881306.Spec : Prop :=
  ∀ n, P529322398527881306.a n = A138645 (n + 1)

end A138645

/-! ## A138645.P9361967103538976409

`filter[A153351(n+1), A010051(#)]`
-/

namespace A138645.P9361967103538976409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153351 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A138645.P9361967103538976409

namespace A138645

/-- `filter[A153351(n+1), A010051(#)]` -/
def P9361967103538976409.Spec : Prop :=
  ∀ n, P9361967103538976409.a n = A138645 (n + 1)

end A138645

/-! ## A138645.P17623068628092011890

`∩[A000040(n+1), A153351(n+1)]`
-/

namespace A138645.P17623068628092011890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153351 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138645.P17623068628092011890

namespace A138645

/-- `∩[A000040(n+1), A153351(n+1)]` -/
def P17623068628092011890.Spec : Prop :=
  ∀ n, (P17623068628092011890.a n : ℤ) = A138645 (n + 1)

end A138645

/-! ## A138645.P383044823460950868

`∩[A045319(n+1), A153351(n+1)]`
-/

namespace A138645.P383044823460950868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153351 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138645.P383044823460950868

namespace A138645

/-- `∩[A045319(n+1), A153351(n+1)]` -/
def P383044823460950868.Spec : Prop :=
  ∀ n, (P383044823460950868.a n : ℤ) = A138645 (n + 1)

end A138645

/-! ## A138645.P7122390624233913082

`∩[A045344(n+1), A153351(n+1)]`
-/

namespace A138645.P7122390624233913082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153351 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138645.P7122390624233913082

namespace A138645

/-- `∩[A045344(n+1), A153351(n+1)]` -/
def P7122390624233913082.Spec : Prop :=
  ∀ n, (P7122390624233913082.a n : ℤ) = A138645 (n + 1)

end A138645

/-! ## A138645.P675092653836593499

`∩[A153351(n+1), A182986(n+1)]`
-/

namespace A138645.P675092653836593499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153351 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138645.P675092653836593499

namespace A138645

/-- `∩[A153351(n+1), A182986(n+1)]` -/
def P675092653836593499.Spec : Prop :=
  ∀ n, (P675092653836593499.a n : ℤ) = A138645 (n + 1)

end A138645

/-! ## A138645.P250817836720087304

`filter[A153351(n+2), A080339(#)]`
-/

namespace A138645.P250817836720087304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153351 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A138645.P250817836720087304

namespace A138645

/-- `filter[A153351(n+2), A080339(#)]` -/
def P250817836720087304.Spec : Prop :=
  ∀ n, P250817836720087304.a n = A138645 (n + 1)

end A138645

/-! ## A138645.P9736874638346598615

`p?[n*A005171(7*n+2)]`
-/

namespace A138645.P9736874638346598615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A005171 (7 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138645.P9736874638346598615

namespace A138645

/-- `p?[n*A005171(7*n+2)]` -/
def P9736874638346598615.Spec : Prop :=
  ∀ n, P9736874638346598615.a n = A138645 (n + 1)

end A138645

/-! ## A138645.P15647267594863579412

`∩[A153351(n+1), A240960(n+1)]`
-/

namespace A138645.P15647267594863579412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153351 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240960 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138645.P15647267594863579412

namespace A138645

/-- `∩[A153351(n+1), A240960(n+1)]` -/
def P15647267594863579412.Spec : Prop :=
  ∀ n, (P15647267594863579412.a n : ℤ) = A138645 (n + 1)

end A138645

/-! ## A138645.P14328075387235574474

`p?[A080339(7*n+2)+n]`
-/

namespace A138645.P14328075387235574474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080339 (7 * n + 2) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138645.P14328075387235574474

namespace A138645

/-- `p?[A080339(7*n+2)+n]` -/
def P14328075387235574474.Spec : Prop :=
  ∀ n, P14328075387235574474.a n = A138645 (n + 1)

end A138645

/-! ## A138645.P1418720380215538562

`p?[n-A055672(7*n+2)]`
-/

namespace A138645.P1418720380215538562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A055672 (7 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138645.P1418720380215538562

namespace A138645

/-- `p?[n-A055672(7*n+2)]` -/
def P1418720380215538562.Spec : Prop :=
  ∀ n, P1418720380215538562.a n = A138645 (n + 1)

end A138645

/-!
# A138646: Primes p such that 5*p-2 is composite.

The programs for A138646, there is no canonical definition to state claims against.
-/

/-! ## A138646.P14200605202449538577

`p?[lt[2, A000005(5*n+3)]+1]`
-/

namespace A138646.P14200605202449538577
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (5 * n + 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138646.P14200605202449538577

/-! ## A138646.P11333045335679475697

`p?[n+1-A061397(5*n+3)]`
-/

namespace A138646.P11333045335679475697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A061397 (5 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138646.P11333045335679475697

/-! ## A138646.P11226210015050755053

`p?[lcm(n+2, A014963(5*n+8))]`
-/

namespace A138646.P11226210015050755053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 2 : ℤ) (A014963 (5 * n + 8))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138646.P11226210015050755053

/-! ## A138646.P109250404134847349

`p?[lt[A014963(5*n+3), n+2]+1]`
-/

namespace A138646.P109250404134847349
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (5 * n + 3)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138646.P109250404134847349

/-! ## A138646.P10885662111366097253

`p?[A285701(5*n+3)+C(xor(1, n), n)]`
-/

namespace A138646.P10885662111366097253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285701 (5 * n + 3) + (Nat.choose (Nat.xor 1 n) n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138646.P10885662111366097253

/-! ## A138646.P7471326017215146214

`p?[A010051(5*n+3)+gcd(n+1, n%2)]`
-/

namespace A138646.P7471326017215146214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (5 * n + 3) + (Nat.gcd (n + 1) (n % 2) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138646.P7471326017215146214

/-! ## A138646.P14188513488839651857

`p?[n-A055671(A019428(n))]`
-/

namespace A138646.P14188513488839651857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A055671 (A019428 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138646.P14188513488839651857

/-! ## A138646.P12375638066471588386

`p?[lt[1, A001222(A016885(n))]+1]`
-/

namespace A138646.P12375638066471588386
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A016885 n).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138646.P12375638066471588386

/-! ## A138646.P3317780567534991333

`p?[A014963(A063206(n+1))+n]`
-/

namespace A138646.P3317780567534991333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A063206 (n + 1)).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138646.P3317780567534991333

/-! ## A138646.P10810512078651607494

`p?[n*A014963(A019428(n+1))+1]`
-/

namespace A138646.P10810512078651607494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A014963 (A019428 (n + 1)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138646.P10810512078651607494

/-!
# A138648: 7^n mod 5^n.

The programs for A138648, the canonical program `A138648.P8869332298152923980` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138648 has offset 0).

The definition of A138648 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7^n)%(5^n)` (program `A138648.P8869332298152923980`, by `A138648.P8869332298152923980.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138648.P8869332298152923980

`(7^n)%(5^n)`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A138648

/-- `(7^n)%(5^n)` -/
def P8869332298152923980.Spec : Prop :=
  ∀ n, (P8869332298152923980.a n : ℤ) = A138648 n

theorem P8869332298152923980.correct : P8869332298152923980.Spec := by
  intro n
  simp only [A138648]

end A138648

/-! ## A138648.P1911377046589422514

`A057427(n)+A024075(n)%A000351(n)`
-/

namespace A138648.P1911377046589422514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + Int.tmod (A024075 n) (A000351 n)

end

end A138648.P1911377046589422514

namespace A138648

/-- `A057427(n)+A024075(n)%A000351(n)` -/
def P1911377046589422514.Spec : Prop :=
  ∀ n, P1911377046589422514.a n = A138648 n

end A138648

/-! ## A138648.P4150381105582504775

`A001047(n)+A135162(n)%A000351(n)`
-/

namespace A138648.P4150381105582504775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 n + Int.tmod (A135162 n) (A000351 n)

end

end A138648.P4150381105582504775

namespace A138648

/-- `A001047(n)+A135162(n)%A000351(n)` -/
def P4150381105582504775.Spec : Prop :=
  ∀ n, P4150381105582504775.a n = A138648 n

end A138648

/-!
# A138649: a(n) = 6^n mod 5^n.

The programs for A138649, the canonical program `A138649.P10023842156466070747` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138649 has offset 0).

The definition of A138649 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(6^n)%(5^n)` (program `A138649.P10023842156466070747`, by `A138649.P10023842156466070747.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138649.P10023842156466070747

`(6^n)%(5^n)`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A138649

/-- `(6^n)%(5^n)` -/
def P10023842156466070747.Spec : Prop :=
  ∀ n, (P10023842156466070747.a n : ℤ) = A138649 n

theorem P10023842156466070747.correct : P10023842156466070747.Spec := by
  intro n
  simp only [A138649]

end A138649

/-! ## A138649.P17999040991330987651

`abs((A024049(n)-A024062(n))%A000351(n))`
-/

namespace A138649.P17999040991330987651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (A024049 n - A024062 n) (A000351 n)|

end

end A138649.P17999040991330987651

namespace A138649

/-- `abs((A024049(n)-A024062(n))%A000351(n))` -/
def P17999040991330987651.Spec : Prop :=
  ∀ n, P17999040991330987651.a n = A138649 n

end A138649

/-! ## A138649.P3420310002182111531

`-((A000351(n)-A000400(n))%A000351(n))`
-/

namespace A138649.P3420310002182111531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.tmod (A000351 n - A000400 n) (A000351 n)

end

end A138649.P3420310002182111531

namespace A138649

/-- `-((A000351(n)-A000400(n))%A000351(n))` -/
def P3420310002182111531.Spec : Prop :=
  ∀ n, P3420310002182111531.a n = A138649 n

end A138649

/-! ## A138649.P17443069702526864300

`A001027(n)%A001024(n)/A000244(n)`
-/

namespace A138649.P17443069702526864300
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A001027 n) (A001024 n) : ℚ) / (A000244 n : ℚ)

end

end A138649.P17443069702526864300

namespace A138649

/-- `A001027(n)%A001024(n)/A000244(n)` -/
def P17443069702526864300.Spec : Prop :=
  ∀ n, P17443069702526864300.a n = (A138649 n : ℚ)

end A138649

/-!
# A138650: Table where T(n,k) is the number of unordered trees with n edges (n+1 nodes) whose node out-degrees form the k-th partition of the integer n (in Mathematica order).

The programs for A138650, there is no canonical definition to state claims against.
-/

/-! ## A138650.P18274811414590212269

`A358372(A072811(n)!)`
-/

namespace A138650.P18274811414590212269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358372 (Nat.factorial (A072811 n).toNat)

end

end A138650.P18274811414590212269

/-! ## A138650.P7994694473806013074

`A258594(5^A072811(n))`
-/

namespace A138650.P7994694473806013074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258594 (SequenceMachineLib.roundAway ((5 : ℚ) ^ (A072811 n : ℤ))).toNat

end

end A138650.P7994694473806013074

/-! ## A138650.P15426504980366362138

`A341434(5^A072811(n))`
-/

namespace A138650.P15426504980366362138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341434 (SequenceMachineLib.roundAway ((5 : ℚ) ^ (A072811 n : ℤ))).toNat

end

end A138650.P15426504980366362138

/-! ## A138650.P5651987079519611560

`A007694(A048996(n)%A174217(n+1))`
-/

namespace A138650.P5651987079519611560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007694 (Int.tmod (A048996 n) (A174217 (n + 1))).toNat

end

end A138650.P5651987079519611560

/-!
# A138651: Number of distinct values obtained when each of the operators # in the expression 1#2#3#...#n is replaced by + (add) or x (multiply) in all possible ways, for n=1,2,3,...

The programs for A138651, there is no canonical definition to state claims against.
-/

/-! ## A138651.P16958166827874907544

`A354166(A239484(2*(n+4))+A038056(n+1))`
-/

namespace A138651.P16958166827874907544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354166 (A239484 (2 * (n + 4)) + A038056 (n + 1)).toNat

end

end A138651.P16958166827874907544

/-! ## A138651.P5888162962745975011

`A230490(2^n)`
-/

namespace A138651.P5888162962745975011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230490 (2 ^ n)

end

end A138651.P5888162962745975011

/-! ## A138651.P7797935410585057417

`Δ[round(log(A051185(n+1)))]`
-/

namespace A138651.P7797935410585057417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (A051185 (n + 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A138651.P7797935410585057417

/-! ## A138651.P4394105394733580099

`A063712(A122449(n))`
-/

namespace A138651.P4394105394733580099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063712 (A122449 n).toNat

end

end A138651.P4394105394733580099

/-!
# A138652: Number of differences (not all necessarily distinct) between consecutive divisors of 2n which are also divisors of 2n.

The programs for A138652, there is no canonical definition to state claims against.
-/

/-! ## A138652.P10568697635905734758

`A066660(n+1)-A360118(2*(n+1))`
-/

namespace A138652.P10568697635905734758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066660 (n + 1) - A360118 (2 * (n + 1))

end

end A138652.P10568697635905734758

/-! ## A138652.P3108158537256403479

`Δ[A113241(n)]-A360118(2*(n+1))`
-/

namespace A138652.P3108158537256403479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113241 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A360118 (2 * (n + 1))

end

end A138652.P3108158537256403479

/-! ## A138652.P14393441912977031119

`∏{e}[2*(n+1), #+1]-A378282(A055932(n+1))`
-/

namespace A138652.P14393441912977031119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) - A378282 (A055932 (n + 1)).toNat

end

end A138652.P14393441912977031119

/-! ## A138652.P12471266436474871375

`∑{d}[n+1, A007424(A000051(#))]`
-/

namespace A138652.P12471266436474871375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007424 (A000051 d).toNat

end

end A138652.P12471266436474871375

/-! ## A138652.P5539796270129358264

`A000005(2*(n+1))-A275811(A000792(2*(n+2)))`
-/

namespace A138652.P5539796270129358264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (2 * (n + 1)) - A275811 (A000792 (2 * (n + 2))).toNat

end

end A138652.P5539796270129358264

/-!
# A138653: a(n) = 3*a(n-1)-3*a(n-2)+a(n-3)+a(n-4).

The programs for A138653, the canonical program `A138653.P1433887018691917698` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138653 has offset 0).

The definition of A138653 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)-3*a(n-2)+a(n-3)+a(n-4)` (program `A138653.P1433887018691917698`, by `A138653.P1433887018691917698.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138653.P11674230984065468243

`ogf((1-x+x^2+x^3)/(1-3x+3x^2-x^3-x^4))`
-/

namespace A138653.P11674230984065468243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1, 1] [1, -3, 3, -1, -1] n

end

end A138653.P11674230984065468243

namespace A138653

/-- `ogf((1-x+x^2+x^3)/(1-3x+3x^2-x^3-x^4))` -/
def P11674230984065468243.Spec : Prop :=
  ∀ n, P11674230984065468243.a n = A138653 n

/-- Found by the tactic `generating_function`. -/
theorem P11674230984065468243.correct : P11674230984065468243.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A138653, Nat.add_sub_cancel, A138653.P11674230984065468243.a, A138653.P1433887018691917698.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A138653

/-! ## A138653.P1433887018691917698

`3*a(n-1)-3*a(n-2)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A138653

/-- `3*a(n-1)-3*a(n-2)+a(n-3)+a(n-4)` -/
def P1433887018691917698.Spec : Prop :=
  ∀ n, P1433887018691917698.a n = A138653 n

theorem P1433887018691917698.correct : P1433887018691917698.Spec := by
  intro n
  simp only [A138653]

end A138653

/-! ## A138653.P4095618751560212656

`A079398(3*n+4)`
-/

namespace A138653.P4095618751560212656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079398 (3 * n + 4)

end

end A138653.P4095618751560212656

namespace A138653

/-- `A079398(3*n+4)` -/
def P4095618751560212656.Spec : Prop :=
  ∀ n, P4095618751560212656.a n = A138653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4095618751560212656.correct : P4095618751560212656.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138653] [A138653.P4095618751560212656.a, A138653.P1433887018691917698.a] [A079398, A079398.P2434766597343284975.a]

end A138653

/-! ## A138653.P7868093155083571055

`A122521(6*n+7)`
-/

namespace A138653.P7868093155083571055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122521 (6 * n + 7)

end

end A138653.P7868093155083571055

namespace A138653

/-- `A122521(6*n+7)` -/
def P7868093155083571055.Spec : Prop :=
  ∀ n, P7868093155083571055.a n = A138653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7868093155083571055.correct : P7868093155083571055.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138653] [A138653.P7868093155083571055.a, A138653.P1433887018691917698.a] [A122521, A122521.P7746566168653688867.a]

end A138653

/-! ## A138653.P3328257966324068531

`A385106(n)+a(n-1)` with `a(0)=1`
-/

namespace A138653.P3328257966324068531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A385106 n + a (n - 1)

end

end A138653.P3328257966324068531

namespace A138653

/-- `A385106(n)+a(n-1)` -/
def P3328257966324068531.Spec : Prop :=
  ∀ n, P3328257966324068531.a n = A138653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3328257966324068531.correct : P3328257966324068531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138653] [A138653.P3328257966324068531.a, A138653.P1433887018691917698.a] [A385106, A385106.P9784392135801434795.a]

end A138653

/-! ## A138653.P8074908200300353109

`∑[A079398(A008486(n))]`
-/

namespace A138653.P8074908200300353109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079398 (A008486 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A138653.P8074908200300353109

namespace A138653

/-- `∑[A079398(A008486(n))]` -/
def P8074908200300353109.Spec : Prop :=
  ∀ n, P8074908200300353109.a n = A138653 n

end A138653

/-! ## A138653.P10126751743685568007

`∑[A122521(A008458(n))]`
-/

namespace A138653.P10126751743685568007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122521 (A008458 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A138653.P10126751743685568007

namespace A138653

/-- `∑[A122521(A008458(n))]` -/
def P10126751743685568007.Spec : Prop :=
  ∀ n, P10126751743685568007.a n = A138653 n

end A138653

/-! ## A138653.P6082860542718242368

`∑[A079398(A004278(n+2)+n)]`
-/

namespace A138653.P6082860542718242368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079398 (A004278 (n + 2) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A138653.P6082860542718242368

namespace A138653

/-- `∑[A079398(A004278(n+2)+n)]` -/
def P6082860542718242368.Spec : Prop :=
  ∀ n, P6082860542718242368.a n = A138653 n

end A138653

/-! ## A138653.P15908439438090291427

`Δ[A123552(3*n)]`
-/

namespace A138653.P15908439438090291427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123552 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A138653.P15908439438090291427

namespace A138653

/-- `Δ[A123552(3*n)]` -/
def P15908439438090291427.Spec : Prop :=
  ∀ n, P15908439438090291427.a n = A138653 n

end A138653

/-! ## A138653.P7056294347702488474

`Δ[Δ[A385106(n+2)]]`
-/

namespace A138653.P7056294347702488474
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385106 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A138653.P7056294347702488474

namespace A138653

/-- `Δ[Δ[A385106(n+2)]]` -/
def P7056294347702488474.Spec : Prop :=
  ∀ n, P7056294347702488474.a n = A138653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7056294347702488474.correct : P7056294347702488474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138653] [A138653.P7056294347702488474.f2, A138653.P7056294347702488474.f1, A138653.P7056294347702488474.a, A138653.P1433887018691917698.a] [A385106, A385106.P9784392135801434795.a]

end A138653

/-!
# A138654: 7^n mod 4^n.

The programs for A138654, the canonical program `A138654.P17408833288183830298` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138654 has offset 0).

The definition of A138654 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7^n)%(4^n)` (program `A138654.P17408833288183830298`, by `A138654.P17408833288183830298.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138654.P17408833288183830298

`(7^n)%(4^n)`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A138654

/-- `(7^n)%(4^n)` -/
def P17408833288183830298.Spec : Prop :=
  ∀ n, (P17408833288183830298.a n : ℤ) = A138654 n

theorem P17408833288183830298.correct : P17408833288183830298.Spec := by
  intro n
  simp only [A138654]

end A138654

/-! ## A138654.P12303559722503107493

`and(4^n-1, 7^n)`
-/

namespace A138654.P12303559722503107493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((4 ^ n : ℤ) - 1) (7 ^ n : ℤ)

end

end A138654.P12303559722503107493

namespace A138654

/-- `and(4^n-1, 7^n)` -/
def P12303559722503107493.Spec : Prop :=
  ∀ n, P12303559722503107493.a n = A138654 n

end A138654

/-! ## A138654.P2191977269881215288

`A156266(n)%A151403(n)/A000108(n)`
-/

namespace A138654.P2191977269881215288
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A156266 n) (A151403 n) : ℚ) / (A000108 n : ℚ)

end

end A138654.P2191977269881215288

namespace A138654

/-- `A156266(n)%A151403(n)/A000108(n)` -/
def P2191977269881215288.Spec : Prop :=
  ∀ n, P2191977269881215288.a n = (A138654 n : ℚ)

end A138654

/-!
# A138655: Primes p such that 36*p-1 and 36*p+1 are twin primes.

The programs for A138655, there is no canonical definition to state claims against.
-/

/-! ## A138655.P16939017932528665419

`record[p?[A007913(A045753(n+3))]]`
-/

namespace A138655.P16939017932528665419
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A045753 (n + 3)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138655.P16939017932528665419

/-! ## A138655.P5036753490836821446

`p?[lt[A137876(2*(n+1)), 3]+1]`
-/

namespace A138655.P5036753490836821446
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137876 (2 * (n + 1))

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138655.P5036753490836821446

/-! ## A138655.P1285839033731986010

`p?[A006370(A137877(n+1))]`
-/

namespace A138655.P1285839033731986010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A137877 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138655.P1285839033731986010

/-! ## A138655.P4913952460877154853

`p?[A029578(A137877(n+2))]`
-/

namespace A138655.P4913952460877154853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (A137877 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138655.P4913952460877154853

/-! ## A138655.P44836773614348953

`eq[A003415(n), A182481(A008458(n))]`
-/

namespace A138655.P44836773614348953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182481 (A008458 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A138655.P44836773614348953

/-!
# A138656: Primes p such that 42*p - 1 and 42*p + 1 are twin primes.

The programs for A138656, there is no canonical definition to state claims against.
-/

/-! ## A138656.P5681743724940443074

`p?[A255591(A173904(n+1))]`
-/

namespace A138656.P5681743724940443074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255591 (A173904 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138656.P5681743724940443074

/-! ## A138656.P9148023359289767589

`p?[A323912(A124520(n+1))]`
-/

namespace A138656.P9148023359289767589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323912 (A124520 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138656.P9148023359289767589

/-!
# A138657: Primes p such that 48*p - 1 and 48*p + 1 are twin primes.

The programs for A138657, there is no canonical definition to state claims against.
-/

/-! ## A138657.P15779744018279397237

`p?[A137920(n+1)-A006530(A137920(n+1))]`
-/

namespace A138657.P15779744018279397237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137920 (n + 1) - A006530 (A137920 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138657.P15779744018279397237

/-! ## A138657.P11838349783728043858

`p?[A072480(A137920(n+1))]`
-/

namespace A138657.P11838349783728043858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072480 (A137920 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138657.P11838349783728043858

/-! ## A138657.P15257401701569397696

`p?[A072480(A124065(n+1)/3)]`
-/

namespace A138657.P15257401701569397696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072480 (SequenceMachineLib.roundAway ((A124065 (n + 1) : ℚ) / 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138657.P15257401701569397696

/-! ## A138657.P6748731144112712477

`p?[A255591(2*A124521(n+1))]`
-/

namespace A138657.P6748731144112712477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255591 (2 * A124521 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138657.P6748731144112712477

/-!
# A138658: Primes p such that 54*p-1 and 54*p+1 are twin primes.

The programs for A138658, there is no canonical definition to state claims against.
-/

/-! ## A138658.P16279570552600348241

`p?[record[A263390(A137877(n+1))]]`
-/

namespace A138658.P16279570552600348241
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263390 (A137877 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138658.P16279570552600348241

/-! ## A138658.P14251676248967380532

`eq[n, A049559(A137876(3*(n+1))+n)]+1`
-/

namespace A138658.P14251676248967380532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049559 (A137876 (3 * (n + 1)) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A138658.P14251676248967380532

/-!
# A138659: Primes p such that 60*p - 1 and 60*p + 1 are twin primes.

The programs for A138659, there is no canonical definition to state claims against.
-/

/-! ## A138659.P7801300366289716378

`record[A020639(A093411(A124518(n+1)))]`
-/

namespace A138659.P7801300366289716378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A093411 (A124518 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138659.P7801300366289716378

/-! ## A138659.P16220586843091187547

`p?[A006370(A176114(n+1))]`
-/

namespace A138659.P16220586843091187547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A176114 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138659.P16220586843091187547

/-! ## A138659.P10380978926957862906

`p?[A001281(A176114(n+2))]`
-/

namespace A138659.P10380978926957862906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A176114 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138659.P10380978926957862906

/-! ## A138659.P3958804586538171178

`record[p?[A090395(A153877(n+1))]]`
-/

namespace A138659.P3958804586538171178
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090395 (A153877 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138659.P3958804586538171178

/-! ## A138659.P11298920316834752588

`p?[A000217(A124518(n+1))%A176114(n+1)]`
-/

namespace A138659.P11298920316834752588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000217 (A124518 (n + 1)).toNat) (A176114 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138659.P11298920316834752588

/-!
# A138660: Primes p such that (12*p - 1, 12*p + 1) and (18*p - 1, 18*p + 1) are twin primes.

The programs for A138660, the canonical program `A138660.P7096998422197970140` is in `Seq.B011.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138660 has offset 1).

The definition of A138660 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 223 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138660.P7096998422197970140

`∩[A138242(n+1), A138248(n+1)]`

The canonical program, it is in `Seq.B011.C000`.
-/

namespace A138660

/-- `∩[A138242(n+1), A138248(n+1)]` -/
def P7096998422197970140.Spec : Prop :=
  ∀ n, (P7096998422197970140.a n : ℤ) = A138660 (n + 1)

theorem P7096998422197970140.correct : P7096998422197970140.Spec := by
  intro n
  simp only [A138660, Nat.add_sub_cancel]

end A138660

/-! ## A138660.P5940218077435060295

`p?[∩[A124519(n+1), A137877(n+1)]]`
-/

namespace A138660.P5940218077435060295
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124519 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137877 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A138660.P5940218077435060295

namespace A138660

/-- `p?[∩[A124519(n+1), A137877(n+1)]]` -/
def P5940218077435060295.Spec : Prop :=
  ∀ n, (P5940218077435060295.a n : ℤ) = A138660 (n + 1)

end A138660

/-!
# A138662: First term of the first run of at least n consecutive numbers in A137292.

The programs for A138662, there is no canonical definition to state claims against.
-/

/-! ## A138662.P18002204658788576433

`or(A065515(n+1), A339354((n+1)*((n+1)^n-n^(n+1)/(n+1))))`
-/

namespace A138662.P18002204658788576433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A065515 (n + 1)) (A339354 (SequenceMachineLib.roundAway ((n + 1 : ℚ) * (((n + 1) ^ n : ℚ) - (n ^ (n + 1) : ℚ) / (n + 1 : ℚ)))).toNat)

end

end A138662.P18002204658788576433

/-!
# A138663: a(n) = number of positive integers k, k <= n, where the number of ones in the binary representation of each k is coprime to n.

The programs for A138663, there is no canonical definition to state claims against.
-/

/-! ## A138663.P7220117076914641610

`A134198(n+1)+A016389(A004769(n))`
-/

namespace A138663.P7220117076914641610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134198 (n + 1) + A016389 (A004769 n).toNat

end

end A138663.P7220117076914641610

/-! ## A138663.P2962542252079234447

`A277030(n+1)+A043289(A137199(n))`
-/

namespace A138663.P2962542252079234447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277030 (n + 1) + A043289 (A137199 n).toNat

end

end A138663.P2962542252079234447

/-! ## A138663.P11807768489502628793

`A039649(n+1)-A014702(A232163(n))`
-/

namespace A138663.P11807768489502628793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (n + 1) - A014702 (A232163 n).toNat

end

end A138663.P11807768489502628793

/-! ## A138663.P17149472530549821221

`A134198(n+1)-A003982(A209621(n))`
-/

namespace A138663.P17149472530549821221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134198 (n + 1) - A003982 (A209621 n).toNat

end

end A138663.P17149472530549821221

/-! ## A138663.P15507649240512647167

`A269242(A283286(n+1))+A000010(n+1)`
-/

namespace A138663.P15507649240512647167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269242 (A283286 (n + 1)).toNat + A000010 (n + 1)

end

end A138663.P15507649240512647167

/-!
# A138664: a(n) = number of positive integers k, k <= n, where the number of one's in the binary representation of each k divides n.

The programs for A138664, there is no canonical definition to state claims against.
-/

/-! ## A138664.P3682723497056533237

`A051953(n+1)+A001221(A288476(n))`
-/

namespace A138664.P3682723497056533237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 1) + A001221 (A288476 n).toNat

end

end A138664.P3682723497056533237

/-! ## A138664.P17988653333425016602

`A051953(n+1)+A043566(A007283(n))`
-/

namespace A138664.P17988653333425016602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 1) + A043566 (A007283 n).toNat

end

end A138664.P17988653333425016602

/-! ## A138664.P12199800394168614227

`A237442(A001333(n))+A051953(n+1)`
-/

namespace A138664.P12199800394168614227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237442 (A001333 n).toNat + A051953 (n + 1)

end

end A138664.P12199800394168614227

/-! ## A138664.P4803481912084725797

`A060129(A099515(n))-A051950(n+2)`
-/

namespace A138664.P4803481912084725797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060129 (A099515 n).toNat - A051950 (n + 2)

end

end A138664.P4803481912084725797

/-!
# A138665: Primes of the form 2*p(k)+3*p(k+1)+4*p(k+2) for some k, where p(k)=A000040(k).

The programs for A138665, there is no canonical definition to state claims against.
-/

/-! ## A138665.P4196124075258510970

`A354442(A049094(2*n+3)+2)`
-/

namespace A138665.P4196124075258510970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354442 (A049094 (2 * n + 3) + 2).toNat

end

end A138665.P4196124075258510970

/-!
# A138666: Numbers n such that every sum of consecutive positive numbers ending in n is not prime.

The programs for A138666, the canonical program `A138666.P6051759932238396872` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138666 has offset 1).

The definition of A138666 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138666.P14334925328780116346

`lt[n*A056563(n), n]`
-/

namespace A138666.P14334925328780116346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A056563 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A138666.P14334925328780116346

namespace A138666

/-- `lt[n*A056563(n), n]` -/
def P14334925328780116346.Spec : Prop :=
  ∀ n, (P14334925328780116346.a n : ℤ) = A138666 (n + 1)

end A138666

/-! ## A138666.P7214409579992027044

`lt[A056563(1+n), 1]+1`
-/

namespace A138666.P7214409579992027044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056563 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A138666.P7214409579992027044

namespace A138666

/-- `lt[A056563(1+n), 1]+1` -/
def P7214409579992027044.Spec : Prop :=
  ∀ n, (P7214409579992027044.a n : ℤ) = A138666 (n + 1)

end A138666

/-! ## A138666.P11473906446490615575

`A166602(n+1)+char[gcd(floor((n+1)/2), n+1)]`
-/

namespace A138666.P11473906446490615575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌊(n + 1 : ℚ) / 2⌋ (n + 1 : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166602 (n + 1) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A138666.P11473906446490615575

namespace A138666

/-- `A166602(n+1)+char[gcd(floor((n+1)/2), n+1)]` -/
def P11473906446490615575.Spec : Prop :=
  ∀ n, P11473906446490615575.a n = A138666 (n + 1)

end A138666

/-! ## A138666.P6051759932238396872

`A065475(A166602(n+1))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A138666

/-- `A065475(A166602(n+1))` -/
def P6051759932238396872.Spec : Prop :=
  ∀ n, P6051759932238396872.a n = A138666 (n + 1)

theorem P6051759932238396872.correct : P6051759932238396872.Spec := by
  intro n
  simp only [A138666, Nat.add_sub_cancel]

end A138666

/-! ## A138666.P1018735361644692906

`eq[A000007(n), A056563(n)]`
-/

namespace A138666.P1018735361644692906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056563 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A138666.P1018735361644692906

namespace A138666

/-- `eq[A000007(n), A056563(n)]` -/
def P1018735361644692906.Spec : Prop :=
  ∀ n, (P1018735361644692906.a n : ℤ) = A138666 (n + 1)

end A138666

/-! ## A138666.P15781015228633987856

`eq[A000038(n), A056563(n)]`
-/

namespace A138666.P15781015228633987856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056563 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A138666.P15781015228633987856

namespace A138666

/-- `eq[A000038(n), A056563(n)]` -/
def P15781015228633987856.Spec : Prop :=
  ∀ n, (P15781015228633987856.a n : ℤ) = A138666 (n + 1)

end A138666

/-! ## A138666.P18430433404457843406

`A014684(A166602(n+1)+1)`
-/

namespace A138666.P18430433404457843406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014684 (A166602 (n + 1) + 1).toNat

end

end A138666.P18430433404457843406

namespace A138666

/-- `A014684(A166602(n+1)+1)` -/
def P18430433404457843406.Spec : Prop :=
  ∀ n, P18430433404457843406.a n = A138666 (n + 1)

end A138666

/-! ## A138666.P2405271317098069785

`A166602(n+1)+A057427(n)`
-/

namespace A138666.P2405271317098069785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166602 (n + 1) + A057427 n

end

end A138666.P2405271317098069785

namespace A138666

/-- `A166602(n+1)+A057427(n)` -/
def P2405271317098069785.Spec : Prop :=
  ∀ n, P2405271317098069785.a n = A138666 (n + 1)

end A138666

/-! ## A138666.P218772289444295291

`A166602(n+1)-A057428(n)`
-/

namespace A138666.P218772289444295291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166602 (n + 1) - A057428 n

end

end A138666.P218772289444295291

namespace A138666

/-- `A166602(n+1)-A057428(n)` -/
def P218772289444295291.Spec : Prop :=
  ∀ n, P218772289444295291.a n = A138666 (n + 1)

end A138666

/-! ## A138666.P18322632557119678928

`filter[A104275(n+1), A005171(#)]`
-/

namespace A138666.P18322632557119678928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104275 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A138666.P18322632557119678928

namespace A138666

/-- `filter[A104275(n+1), A005171(#)]` -/
def P18322632557119678928.Spec : Prop :=
  ∀ n, P18322632557119678928.a n = A138666 (n + 1)

end A138666

/-! ## A138666.P13261385700286504665

`eq[A056563(n), A154281(n+1)]`
-/

namespace A138666.P13261385700286504665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056563 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154281 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A138666.P13261385700286504665

namespace A138666

/-- `eq[A056563(n), A154281(n+1)]` -/
def P13261385700286504665.Spec : Prop :=
  ∀ n, (P13261385700286504665.a n : ℤ) = A138666 (n + 1)

end A138666

/-! ## A138666.P13978388024948780973

`A166602(n+1)+1-A000007(n)`
-/

namespace A138666.P13978388024948780973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166602 (n + 1) + (1 - A000007 n)

end

end A138666.P13978388024948780973

namespace A138666

/-- `A166602(n+1)+1-A000007(n)` -/
def P13978388024948780973.Spec : Prop :=
  ∀ n, P13978388024948780973.a n = A138666 (n + 1)

end A138666

/-! ## A138666.P9254032894493636524

`∩[A018252(n+1), A104275(n+1)]`
-/

namespace A138666.P9254032894493636524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104275 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138666.P9254032894493636524

namespace A138666

/-- `∩[A018252(n+1), A104275(n+1)]` -/
def P9254032894493636524.Spec : Prop :=
  ∀ n, (P9254032894493636524.a n : ℤ) = A138666 (n + 1)

end A138666

/-! ## A138666.P10817387290712497839

`∩[A056653(n+1), A104275(n+1)]`
-/

namespace A138666.P10817387290712497839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104275 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138666.P10817387290712497839

namespace A138666

/-- `∩[A056653(n+1), A104275(n+1)]` -/
def P10817387290712497839.Spec : Prop :=
  ∀ n, (P10817387290712497839.a n : ℤ) = A138666 (n + 1)

end A138666

/-! ## A138666.P16284121579665109969

`∩[A065090(n+1), A104275(n+1)]`
-/

namespace A138666.P16284121579665109969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104275 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138666.P16284121579665109969

namespace A138666

/-- `∩[A065090(n+1), A104275(n+1)]` -/
def P16284121579665109969.Spec : Prop :=
  ∀ n, (P16284121579665109969.a n : ℤ) = A138666 (n + 1)

end A138666

/-! ## A138666.P5240535850325608595

`∩[A104275(n+1), A141468(n+1)]`
-/

namespace A138666.P5240535850325608595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104275 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138666.P5240535850325608595

namespace A138666

/-- `∩[A104275(n+1), A141468(n+1)]` -/
def P5240535850325608595.Spec : Prop :=
  ∀ n, (P5240535850325608595.a n : ℤ) = A138666 (n + 1)

end A138666

/-! ## A138666.P17249478968379861879

`∩[A104275(n+1), A171581(n+1)]`
-/

namespace A138666.P17249478968379861879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104275 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138666.P17249478968379861879

namespace A138666

/-- `∩[A104275(n+1), A171581(n+1)]` -/
def P17249478968379861879.Spec : Prop :=
  ∀ n, (P17249478968379861879.a n : ℤ) = A138666 (n + 1)

end A138666

/-! ## A138666.P10716034515729452771

`∩[A104275(n+1), A173905(n+1)]`
-/

namespace A138666.P10716034515729452771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104275 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173905 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138666.P10716034515729452771

namespace A138666

/-- `∩[A104275(n+1), A173905(n+1)]` -/
def P10716034515729452771.Spec : Prop :=
  ∀ n, (P10716034515729452771.a n : ℤ) = A138666 (n + 1)

end A138666

/-! ## A138666.P14978166367428349510

`eq[char[A056592(2*n+1)], A056563(n)]`
-/

namespace A138666.P14978166367428349510
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056592 (2 * n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056563 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A138666.P14978166367428349510

namespace A138666

/-- `eq[char[A056592(2*n+1)], A056563(n)]` -/
def P14978166367428349510.Spec : Prop :=
  ∀ n, (P14978166367428349510.a n : ℤ) = A138666 (n + 1)

end A138666

/-! ## A138666.P16999139509226984000

`∩[A018252(n+1), A047845(n+1)+1]`
-/

namespace A138666.P16999139509226984000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047845 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138666.P16999139509226984000

namespace A138666

/-- `∩[A018252(n+1), A047845(n+1)+1]` -/
def P16999139509226984000.Spec : Prop :=
  ∀ n, (P16999139509226984000.a n : ℤ) = A138666 (n + 1)

end A138666

/-!
# A138670: Indices of 0's in Stewart's choral sequence.

The programs for A138670, the canonical program `A138670.P6235823398242760626` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138670 has offset 0).

The definition of A138670 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138670.P6235823398242760626

`eq[1, C(a(floor(n/3)), n%3)]` with `a(0)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A138670

/-- `eq[1, C(a(floor(n/3)), n%3)]` -/
def P6235823398242760626.Spec : Prop :=
  ∀ n, (P6235823398242760626.a n : ℤ) = A138670 n

theorem P6235823398242760626.correct : P6235823398242760626.Spec := by
  intro n
  simp only [A138670]

end A138670

/-! ## A138670.P5394010023097279590

`record[(n-lcm(2, n)/2)/((n+1)/3^val(n+1, 3))%3]`
-/

namespace A138670.P5394010023097279590
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) - (Nat.lcm 2 n : ℚ) / 2) / (Int.tmod (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (3 ^ SequenceMachineLib.valuation (n + 1) 3 : ℚ))) 3 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138670.P5394010023097279590

namespace A138670

/-- `record[(n-lcm(2, n)/2)/((n+1)/3^val(n+1, 3))%3]` -/
def P5394010023097279590.Spec : Prop :=
  ∀ n, P5394010023097279590.a n = (A138670 n : ℚ)

end A138670

/-! ## A138670.P1980631874238412748

`comp[A138671(n)]`
-/

namespace A138670.P1980631874238412748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138671 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A138670.P1980631874238412748

namespace A138670

/-- `comp[A138671(n)]` -/
def P1980631874238412748.Spec : Prop :=
  ∀ n, (P1980631874238412748.a n : ℤ) = A138670 n

end A138670

/-! ## A138670.P2596056460520170754

`A189636(n+1)-1`
-/

namespace A138670.P2596056460520170754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189636 (n + 1) - 1

end

end A138670.P2596056460520170754

namespace A138670

/-- `A189636(n+1)-1` -/
def P2596056460520170754.Spec : Prop :=
  ∀ n, P2596056460520170754.a n = A138670 n

/-- Found by the tactic `unfold_references`. -/
theorem P2596056460520170754.correct : P2596056460520170754.Spec := by
  intro n
  simp only [A138670, Nat.add_sub_cancel, A138670.P2596056460520170754.a, A138670.P6235823398242760626.f1, A138670.P6235823398242760626.f2, A138670.P6235823398242760626.a, A189636, A189636.P992378438989201092.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A138670

/-! ## A138670.P4219638615656571642

`comp[A189637(n+1)-1]`
-/

namespace A138670.P4219638615656571642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189637 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A138670.P4219638615656571642

namespace A138670

/-- `comp[A189637(n+1)-1]` -/
def P4219638615656571642.Spec : Prop :=
  ∀ n, (P4219638615656571642.a n : ℤ) = A138670 n

end A138670

/-! ## A138670.P9312349029774552592

`∑[A106036(n)]-A106036(n)`
-/

namespace A138670.P9312349029774552592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106036 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A106036 n

end

end A138670.P9312349029774552592

namespace A138670

/-- `∑[A106036(n)]-A106036(n)` -/
def P9312349029774552592.Spec : Prop :=
  ∀ n, P9312349029774552592.a n = A138670 n

end A138670

/-! ## A138670.P13940974435917684964

`lt[n, A004488(A004488(n)+1)]`
-/

namespace A138670.P13940974435917684964
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004488 (A004488 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A138670.P13940974435917684964

namespace A138670

/-- `lt[n, A004488(A004488(n)+1)]` -/
def P13940974435917684964.Spec : Prop :=
  ∀ n, (P13940974435917684964.a n : ℤ) = A138670 n

end A138670

/-! ## A138670.P4638471268295634760

`lt[A005812(n), A005812(n+1)]`
-/

namespace A138670.P4638471268295634760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005812 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005812 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A138670.P4638471268295634760

namespace A138670

/-- `lt[A005812(n), A005812(n+1)]` -/
def P4638471268295634760.Spec : Prop :=
  ∀ n, (P4638471268295634760.a n : ℤ) = A138670 n

end A138670

/-! ## A138670.P5884476098122915316

`eq[0, A116178(n)]`
-/

namespace A138670.P5884476098122915316
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116178 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138670.P5884476098122915316

namespace A138670

/-- `eq[0, A116178(n)]` -/
def P5884476098122915316.Spec : Prop :=
  ∀ n, (P5884476098122915316.a n : ℤ) = A138670 n

end A138670

/-! ## A138670.P879548928602305847

`lt[A308364(n), A308364(n+1)]`
-/

namespace A138670.P879548928602305847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308364 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308364 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A138670.P879548928602305847

namespace A138670

/-- `lt[A308364(n), A308364(n+1)]` -/
def P879548928602305847.Spec : Prop :=
  ∀ n, (P879548928602305847.a n : ℤ) = A138670 n

end A138670

/-! ## A138670.P16172308717798481796

`record[A026202(n+1)-1]`
-/

namespace A138670.P16172308717798481796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026202 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138670.P16172308717798481796

namespace A138670

/-- `record[A026202(n+1)-1]` -/
def P16172308717798481796.Spec : Prop :=
  ∀ n, P16172308717798481796.a n = A138670 n

end A138670

/-! ## A138670.P6831332400418897954

`eq[1, A136442(n)]`
-/

namespace A138670.P6831332400418897954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136442 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138670.P6831332400418897954

namespace A138670

/-- `eq[1, A136442(n)]` -/
def P6831332400418897954.Spec : Prop :=
  ∀ n, (P6831332400418897954.a n : ℤ) = A138670 n

end A138670

/-! ## A138670.P2534082977593324038

`eq[1, Δ[A061295(n)]]`
-/

namespace A138670.P2534082977593324038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061295 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138670.P2534082977593324038

namespace A138670

/-- `eq[1, Δ[A061295(n)]]` -/
def P2534082977593324038.Spec : Prop :=
  ∀ n, (P2534082977593324038.a n : ℤ) = A138670 n

end A138670

/-! ## A138670.P16485293706308523399

`eq[1, A305490(n+1)]`
-/

namespace A138670.P16485293706308523399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305490 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138670.P16485293706308523399

namespace A138670

/-- `eq[1, A305490(n+1)]` -/
def P16485293706308523399.Spec : Prop :=
  ∀ n, (P16485293706308523399.a n : ℤ) = A138670 n

end A138670

/-! ## A138670.P8736222597836585165

`eq[1, gcd(2, A253887(n+1))]`
-/

namespace A138670.P8736222597836585165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A253887 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A138670.P8736222597836585165

namespace A138670

/-- `eq[1, gcd(2, A253887(n+1))]` -/
def P8736222597836585165.Spec : Prop :=
  ∀ n, (P8736222597836585165.a n : ℤ) = A138670 n

end A138670

/-! ## A138670.P11049152978964488033

`lt[A026203(n+1), n+2]`
-/

namespace A138670.P11049152978964488033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026203 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A138670.P11049152978964488033

namespace A138670

/-- `lt[A026203(n+1), n+2]` -/
def P11049152978964488033.Spec : Prop :=
  ∀ n, (P11049152978964488033.a n : ℤ) = A138670 n

end A138670

/-! ## A138670.P13249024571064347036

`A004483(A189636(n+1))`
-/

namespace A138670.P13249024571064347036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004483 (A189636 (n + 1)).toNat

end

end A138670.P13249024571064347036

namespace A138670

/-- `A004483(A189636(n+1))` -/
def P13249024571064347036.Spec : Prop :=
  ∀ n, P13249024571064347036.a n = A138670 n

end A138670

/-! ## A138670.P13847271515725361327

`filter[A032766(n), A136442(#)]`
-/

namespace A138670.P13847271515725361327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136442 (f1 j).toNat = 1) n)

end

end A138670.P13847271515725361327

namespace A138670

/-- `filter[A032766(n), A136442(#)]` -/
def P13847271515725361327.Spec : Prop :=
  ∀ n, P13847271515725361327.a n = A138670 n

end A138670

/-! ## A138670.P13455405940296270227

`filter[A064429(n), A136442(#)]`
-/

namespace A138670.P13455405940296270227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136442 (f1 j).toNat = 1) n)

end

end A138670.P13455405940296270227

namespace A138670

/-- `filter[A064429(n), A136442(#)]` -/
def P13455405940296270227.Spec : Prop :=
  ∀ n, P13455405940296270227.a n = A138670 n

end A138670

/-!
# A138671: Indices of 1's in Stewart's choral sequence.

The programs for A138671, the canonical program `A138671.P3491732659812855299` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138671 has offset 0).

The definition of A138671 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138671.P3491732659812855299

`eq[0, C(a(floor(n/3)), n%3)]` with `a(0)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A138671

/-- `eq[0, C(a(floor(n/3)), n%3)]` -/
def P3491732659812855299.Spec : Prop :=
  ∀ n, (P3491732659812855299.a n : ℤ) = A138671 n

theorem P3491732659812855299.correct : P3491732659812855299.Spec := by
  intro n
  simp only [A138671]

end A138671

/-! ## A138671.P8133579482140067994

`comp[C(n*(1+(-1)^n)/4, ((n+1)/3^val(n+1, 3))%3)]`
-/

namespace A138671.P8133579482140067994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway (((n : ℤ) * (1 + (-1) ^ n) : ℚ) / 4)).toNat (Int.tmod (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (3 ^ SequenceMachineLib.valuation (n + 1) 3 : ℚ))) 3).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A138671.P8133579482140067994

namespace A138671

/-- `comp[C(n*(1+(-1)^n)/4, ((n+1)/3^val(n+1, 3))%3)]` -/
def P8133579482140067994.Spec : Prop :=
  ∀ n, (P8133579482140067994.a n : ℤ) = A138671 n

end A138671

/-! ## A138671.P10935785744298998002

`A189637(1+n)-1`
-/

namespace A138671.P10935785744298998002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189637 (1 + n) - 1

end

end A138671.P10935785744298998002

namespace A138671

/-- `A189637(1+n)-1` -/
def P10935785744298998002.Spec : Prop :=
  ∀ n, P10935785744298998002.a n = A138671 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10935785744298998002.correct : P10935785744298998002.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138671] [A138671.P10935785744298998002.a, A138671.P3491732659812855299.f1, A138671.P3491732659812855299.f2, A138671.P3491732659812855299.a] [A189637, A189637.P3446270201682603484.a]

end A138671

/-! ## A138671.P8566537083131759871

`A066182(A189637(n+1))`
-/

namespace A138671.P8566537083131759871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066182 (A189637 (n + 1)).toNat

end

end A138671.P8566537083131759871

namespace A138671

/-- `A066182(A189637(n+1))` -/
def P8566537083131759871.Spec : Prop :=
  ∀ n, P8566537083131759871.a n = A138671 n

end A138671

/-! ## A138671.P13428703573691662602

`lt[A005812(n+1), A005812(n)]`
-/

namespace A138671.P13428703573691662602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005812 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005812 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A138671.P13428703573691662602

namespace A138671

/-- `lt[A005812(n+1), A005812(n)]` -/
def P13428703573691662602.Spec : Prop :=
  ∀ n, (P13428703573691662602.a n : ℤ) = A138671 n

end A138671

/-! ## A138671.P1121277065075332004

`comp[A138670(n)]`
-/

namespace A138671.P1121277065075332004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138670 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A138671.P1121277065075332004

namespace A138671

/-- `comp[A138670(n)]` -/
def P1121277065075332004.Spec : Prop :=
  ∀ n, (P1121277065075332004.a n : ℤ) = A138671 n

end A138671

/-! ## A138671.P12376543020245519554

`lt[0, A116178(n)]`
-/

namespace A138671.P12376543020245519554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116178 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A138671.P12376543020245519554

namespace A138671

/-- `lt[0, A116178(n)]` -/
def P12376543020245519554.Spec : Prop :=
  ∀ n, (P12376543020245519554.a n : ℤ) = A138671 n

end A138671

/-! ## A138671.P2058965788294141246

`eq[A010125(n), A116178(n)]`
-/

namespace A138671.P2058965788294141246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010125 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116178 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A138671.P2058965788294141246

namespace A138671

/-- `eq[A010125(n), A116178(n)]` -/
def P2058965788294141246.Spec : Prop :=
  ∀ n, (P2058965788294141246.a n : ℤ) = A138671 n

end A138671

/-! ## A138671.P5784688388143156732

`eq[A010142(n), A116178(n)]`
-/

namespace A138671.P5784688388143156732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010142 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116178 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A138671.P5784688388143156732

namespace A138671

/-- `eq[A010142(n), A116178(n)]` -/
def P5784688388143156732.Spec : Prop :=
  ∀ n, (P5784688388143156732.a n : ℤ) = A138671 n

end A138671

/-! ## A138671.P5371927489024697804

`filter[A375242(n+1), A116178(#)]`
-/

namespace A138671.P5371927489024697804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375242 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A116178 (f1 j).toNat = 1) n)

end

end A138671.P5371927489024697804

namespace A138671

/-- `filter[A375242(n+1), A116178(#)]` -/
def P5371927489024697804.Spec : Prop :=
  ∀ n, P5371927489024697804.a n = A138671 n

end A138671

/-! ## A138671.P5592138802532893989

`filter[A074232(n+2), A116178(#)]`
-/

namespace A138671.P5592138802532893989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074232 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A116178 (f1 j).toNat = 1) n)

end

end A138671.P5592138802532893989

namespace A138671

/-- `filter[A074232(n+2), A116178(#)]` -/
def P5592138802532893989.Spec : Prop :=
  ∀ n, P5592138802532893989.a n = A138671 n

end A138671

/-! ## A138671.P4455840833798059705

`filter[A001651(n+1), A116178(#)]`
-/

namespace A138671.P4455840833798059705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A116178 (f1 j).toNat = 1) n)

end

end A138671.P4455840833798059705

namespace A138671

/-- `filter[A001651(n+1), A116178(#)]` -/
def P4455840833798059705.Spec : Prop :=
  ∀ n, P4455840833798059705.a n = A138671 n

end A138671

/-! ## A138671.P395795691142290258

`filter[A007417(n+1), A116178(#)]`
-/

namespace A138671.P395795691142290258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007417 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A116178 (f1 j).toNat = 1) n)

end

end A138671.P395795691142290258

namespace A138671

/-- `filter[A007417(n+1), A116178(#)]` -/
def P395795691142290258.Spec : Prop :=
  ∀ n, P395795691142290258.a n = A138671 n

end A138671

/-! ## A138671.P5567923958431346664

`filter[A047253(n+1), A116178(#)]`
-/

namespace A138671.P5567923958431346664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047253 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A116178 (f1 j).toNat = 1) n)

end

end A138671.P5567923958431346664

namespace A138671

/-- `filter[A047253(n+1), A116178(#)]` -/
def P5567923958431346664.Spec : Prop :=
  ∀ n, P5567923958431346664.a n = A138671 n

end A138671

/-! ## A138671.P16763154862365678334

`filter[A047263(n+1), A116178(#)]`
-/

namespace A138671.P16763154862365678334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047263 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A116178 (f1 j).toNat = 1) n)

end

end A138671.P16763154862365678334

namespace A138671

/-- `filter[A047263(n+1), A116178(#)]` -/
def P16763154862365678334.Spec : Prop :=
  ∀ n, P16763154862365678334.a n = A138671 n

end A138671

/-! ## A138671.P4163413466458182057

`filter[A101545(n+1), A116178(#)]`
-/

namespace A138671.P4163413466458182057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101545 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A116178 (f1 j).toNat = 1) n)

end

end A138671.P4163413466458182057

namespace A138671

/-- `filter[A101545(n+1), A116178(#)]` -/
def P4163413466458182057.Spec : Prop :=
  ∀ n, P4163413466458182057.a n = A138671 n

end A138671

/-! ## A138671.P10276366780422093491

`filter[A168183(n+1), A116178(#)]`
-/

namespace A138671.P10276366780422093491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168183 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A116178 (f1 j).toNat = 1) n)

end

end A138671.P10276366780422093491

namespace A138671

/-- `filter[A168183(n+1), A116178(#)]` -/
def P10276366780422093491.Spec : Prop :=
  ∀ n, P10276366780422093491.a n = A138671 n

end A138671

/-! ## A138671.P9622272758194080378

`filter[A168186(n+1), A116178(#)]`
-/

namespace A138671.P9622272758194080378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168186 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A116178 (f1 j).toNat = 1) n)

end

end A138671.P9622272758194080378

namespace A138671

/-- `filter[A168186(n+1), A116178(#)]` -/
def P9622272758194080378.Spec : Prop :=
  ∀ n, P9622272758194080378.a n = A138671 n

end A138671

/-! ## A138671.P11464618338292246726

`filter[A074940(n+1), A116178(#)]`
-/

namespace A138671.P11464618338292246726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074940 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A116178 (f1 j).toNat = 1) n)

end

end A138671.P11464618338292246726

namespace A138671

/-- `filter[A074940(n+1), A116178(#)]` -/
def P11464618338292246726.Spec : Prop :=
  ∀ n, P11464618338292246726.a n = A138671 n

end A138671

/-!
# A138672: a(n) = prime(n)^3 mod prime(n-1).

The programs for A138672, the canonical program `A138672.P6119629117922174605` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138672 has offset 2).

The definition of A138672 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A000040(n+2)^3)%A000040(n+1)` (program `A138672.P6119629117922174605`, by `A138672.P6119629117922174605.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138672.P6119629117922174605

`(A000040(n+2)^3)%A000040(n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138672

/-- `(A000040(n+2)^3)%A000040(n+1)` -/
def P6119629117922174605.Spec : Prop :=
  ∀ n, P6119629117922174605.a n = A138672 (n + 2)

theorem P6119629117922174605.correct : P6119629117922174605.Spec := by
  intro n
  simp only [A138672, Nat.add_sub_cancel]

end A138672

/-! ## A138672.P4233276240118877796

`A129701(n+1)%Δ[A007504(n)]`
-/

namespace A138672.P4233276240118877796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A129701 (n + 1)) (f1 (n + 1) - f1 n)

end

end A138672.P4233276240118877796

namespace A138672

/-- `A129701(n+1)%Δ[A007504(n)]` -/
def P4233276240118877796.Spec : Prop :=
  ∀ n, P4233276240118877796.a n = A138672 (n + 2)

end A138672

/-! ## A138672.P14891680327568438631

`A133534(n+1)%Δ[A007504(n)]`
-/

namespace A138672.P14891680327568438631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133534 (n + 1)) (f1 (n + 1) - f1 n)

end

end A138672.P14891680327568438631

namespace A138672

/-- `A133534(n+1)%Δ[A007504(n)]` -/
def P14891680327568438631.Spec : Prop :=
  ∀ n, P14891680327568438631.a n = A138672 (n + 2)

end A138672

/-! ## A138672.P13987848960859341322

`A129701(1+n)%A000040(n+1)`
-/

namespace A138672.P13987848960859341322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A129701 (1 + n)) (A000040 (n + 1))

end

end A138672.P13987848960859341322

namespace A138672

/-- `A129701(1+n)%A000040(n+1)` -/
def P13987848960859341322.Spec : Prop :=
  ∀ n, P13987848960859341322.a n = A138672 (n + 2)

end A138672

/-! ## A138672.P13477343915451598192

`A000578(A001223(n+1))%A000040(n+1)`
-/

namespace A138672.P13477343915451598192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000578 (A001223 (n + 1)).toNat) (A000040 (n + 1))

end

end A138672.P13477343915451598192

namespace A138672

/-- `A000578(A001223(n+1))%A000040(n+1)` -/
def P13477343915451598192.Spec : Prop :=
  ∀ n, P13477343915451598192.a n = A138672 (n + 2)

end A138672

/-! ## A138672.P8297462516242914173

`A030078(n+2)%Δ[A007504(n)]`
-/

namespace A138672.P8297462516242914173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030078 (n + 2)) (f1 (n + 1) - f1 n)

end

end A138672.P8297462516242914173

namespace A138672

/-- `A030078(n+2)%Δ[A007504(n)]` -/
def P8297462516242914173.Spec : Prop :=
  ∀ n, P8297462516242914173.a n = A138672 (n + 2)

end A138672

/-! ## A138672.P421937127402854186

`Δ[A030078(n+1)]%A000040(n+1)`
-/

namespace A138672.P421937127402854186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030078 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A000040 (n + 1))

end

end A138672.P421937127402854186

namespace A138672

/-- `Δ[A030078(n+1)]%A000040(n+1)` -/
def P421937127402854186.Spec : Prop :=
  ∀ n, P421937127402854186.a n = A138672 (n + 2)

end A138672

/-! ## A138672.P4936868965754573470

`Δ[∑[A054541(n+1)]^3]%(A040976(n+1)+2)`
-/

namespace A138672.P4936868965754573470
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A040976 (n + 1) + 2)

end

end A138672.P4936868965754573470

namespace A138672

/-- `Δ[∑[A054541(n+1)]^3]%(A040976(n+1)+2)` -/
def P4936868965754573470.Spec : Prop :=
  ∀ n, P4936868965754573470.a n = A138672 (n + 2)

end A138672

/-! ## A138672.P6105956964229503171

`(A000040(n+2)*A001248(n+2))%A000040(n+1)`
-/

namespace A138672.P6105956964229503171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 2) * A001248 (n + 2)) (A000040 (n + 1))

end

end A138672.P6105956964229503171

namespace A138672

/-- `(A000040(n+2)*A001248(n+2))%A000040(n+1)` -/
def P6105956964229503171.Spec : Prop :=
  ∀ n, P6105956964229503171.a n = A138672 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P6105956964229503171.correct : P6105956964229503171.Spec := by
  intro n
  simp only [A138672, Nat.add_sub_cancel, A138672.P6105956964229503171.a, A138672.P6119629117922174605.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138672

/-! ## A138672.P6264232711601137741

`(p?[2*n+1]^3)%record[A014963(n+2)]`
-/

namespace A138672.P6264232711601137741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 3 : ℤ) (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

end

end A138672.P6264232711601137741

namespace A138672

/-- `(p?[2*n+1]^3)%record[A014963(n+2)]` -/
def P6264232711601137741.Spec : Prop :=
  ∀ n, P6264232711601137741.a n = A138672 (n + 2)

end A138672

/-! ## A138672.P15202446918240441574

`Δ[record[A051664(n+1)^3]]%(A040976(n+1)+2)`
-/

namespace A138672.P15202446918240441574
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051664 (n + 1) ^ 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A040976 (n + 1) + 2)

end

end A138672.P15202446918240441574

namespace A138672

/-- `Δ[record[A051664(n+1)^3]]%(A040976(n+1)+2)` -/
def P15202446918240441574.Spec : Prop :=
  ∀ n, P15202446918240441574.a n = A138672 (n + 2)

end A138672

/-!
# A138673: a(n) = prime(n)^4 mod prime(n-1).

The programs for A138673, the canonical program `A138673.P5699319710420117278` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138673 has offset 2).

The definition of A138673 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A000040(n+2)^4)%A000040(n+1)` (program `A138673.P5699319710420117278`, by `A138673.P5699319710420117278.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138673.P5699319710420117278

`(A000040(n+2)^4)%A000040(n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138673

/-- `(A000040(n+2)^4)%A000040(n+1)` -/
def P5699319710420117278.Spec : Prop :=
  ∀ n, P5699319710420117278.a n = A138673 (n + 2)

theorem P5699319710420117278.correct : P5699319710420117278.Spec := by
  intro n
  simp only [A138673, Nat.add_sub_cancel]

end A138673

/-! ## A138673.P6898570018437135121

`A133535(1+n)%Δ[A007504(n)]`
-/

namespace A138673.P6898570018437135121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133535 (1 + n)) (f1 (n + 1) - f1 n)

end

end A138673.P6898570018437135121

namespace A138673

/-- `A133535(1+n)%Δ[A007504(n)]` -/
def P6898570018437135121.Spec : Prop :=
  ∀ n, P6898570018437135121.a n = A138673 (n + 2)

end A138673

/-! ## A138673.P13662131802977014439

`A133535(n+1)%A000040(n+1)`
-/

namespace A138673.P13662131802977014439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133535 (n + 1)) (A000040 (n + 1))

end

end A138673.P13662131802977014439

namespace A138673

/-- `A133535(n+1)%A000040(n+1)` -/
def P13662131802977014439.Spec : Prop :=
  ∀ n, P13662131802977014439.a n = A138673 (n + 2)

end A138673

/-! ## A138673.P2255708523950528433

`A276963(n+1)%A000040(n+1)`
-/

namespace A138673.P2255708523950528433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A276963 (n + 1)) (A000040 (n + 1))

end

end A138673.P2255708523950528433

namespace A138673

/-- `A276963(n+1)%A000040(n+1)` -/
def P2255708523950528433.Spec : Prop :=
  ∀ n, P2255708523950528433.a n = A138673 (n + 2)

end A138673

/-! ## A138673.P16413262765276627016

`Δ[A048852(n)]²%A000040(n+1)`
-/

namespace A138673.P16413262765276627016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048852 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f1 (n + 1) - f1 n) ^ 2) (A000040 (n + 1))

end

end A138673.P16413262765276627016

namespace A138673

/-- `Δ[A048852(n)]²%A000040(n+1)` -/
def P16413262765276627016.Spec : Prop :=
  ∀ n, P16413262765276627016.a n = A138673 (n + 2)

end A138673

/-! ## A138673.P14297568687890746067

`A056221(n+1)²%A000040(n+1)`
-/

namespace A138673.P14297568687890746067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056221 (n + 1) ^ 2) (A000040 (n + 1))

end

end A138673.P14297568687890746067

namespace A138673

/-- `A056221(n+1)²%A000040(n+1)` -/
def P14297568687890746067.Spec : Prop :=
  ∀ n, P14297568687890746067.a n = A138673 (n + 2)

end A138673

/-! ## A138673.P12502783750825764701

`A069482(n+1)²%A000040(n+1)`
-/

namespace A138673.P12502783750825764701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069482 (n + 1) ^ 2) (A000040 (n + 1))

end

end A138673.P12502783750825764701

namespace A138673

/-- `A069482(n+1)²%A000040(n+1)` -/
def P12502783750825764701.Spec : Prop :=
  ∀ n, P12502783750825764701.a n = A138673 (n + 2)

end A138673

/-! ## A138673.P7254233163276942076

`A038702(n+2)²%A000040(n+1)`
-/

namespace A138673.P7254233163276942076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038702 (n + 2) ^ 2) (A000040 (n + 1))

end

end A138673.P7254233163276942076

namespace A138673

/-- `A038702(n+2)²%A000040(n+1)` -/
def P7254233163276942076.Spec : Prop :=
  ∀ n, P7254233163276942076.a n = A138673 (n + 2)

end A138673

/-! ## A138673.P11052583043379498160

`A000583(A001223(n+1))%A000040(n+1)`
-/

namespace A138673.P11052583043379498160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000583 (A001223 (n + 1)).toNat) (A000040 (n + 1))

end

end A138673.P11052583043379498160

namespace A138673

/-- `A000583(A001223(n+1))%A000040(n+1)` -/
def P11052583043379498160.Spec : Prop :=
  ∀ n, P11052583043379498160.a n = A138673 (n + 2)

end A138673

/-! ## A138673.P15463849899551848470

`A000583(A065091(n+1)%A000040(n+1))%A000040(n+1)`
-/

namespace A138673.P15463849899551848470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000583 (Int.tmod (A065091 (n + 1)) (A000040 (n + 1))).toNat) (A000040 (n + 1))

end

end A138673.P15463849899551848470

namespace A138673

/-- `A000583(A065091(n+1)%A000040(n+1))%A000040(n+1)` -/
def P15463849899551848470.Spec : Prop :=
  ∀ n, P15463849899551848470.a n = A138673 (n + 2)

end A138673

/-! ## A138673.P8467753390602417883

`A030514(n+2)%A000040(n+1)`
-/

namespace A138673.P8467753390602417883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030514 (n + 2)) (A000040 (n + 1))

end

end A138673.P8467753390602417883

namespace A138673

/-- `A030514(n+2)%A000040(n+1)` -/
def P8467753390602417883.Spec : Prop :=
  ∀ n, P8467753390602417883.a n = A138673 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8467753390602417883.correct : P8467753390602417883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138673] [A138673.P8467753390602417883.a, A138673.P5699319710420117278.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030514, A030514.P11974636125371552077.a]

end A138673

/-! ## A138673.P7135870423723075981

`A001248(n+2)²%A008578(n+2)`
-/

namespace A138673.P7135870423723075981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001248 (n + 2) ^ 2) (A008578 (n + 2))

end

end A138673.P7135870423723075981

namespace A138673

/-- `A001248(n+2)²%A008578(n+2)` -/
def P7135870423723075981.Spec : Prop :=
  ∀ n, P7135870423723075981.a n = A138673 (n + 2)

end A138673

/-! ## A138673.P17932759893413441662

`Δ[A000040(n+1)]²²%record[A006530(n+2)]`
-/

namespace A138673.P17932759893413441662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (((f1 (n + 1) - f1 n) ^ 2) ^ 2) (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

end

end A138673.P17932759893413441662

namespace A138673

/-- `Δ[A000040(n+1)]²²%record[A006530(n+2)]` -/
def P17932759893413441662.Spec : Prop :=
  ∀ n, P17932759893413441662.a n = A138673 (n + 2)

end A138673

/-! ## A138673.P12041883709613736504

`record[A020639(n+3)^4]%record[A006530(n+2)]`
-/

namespace A138673.P12041883709613736504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 3) ^ 4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

end

end A138673.P12041883709613736504

namespace A138673

/-- `record[A020639(n+3)^4]%record[A006530(n+2)]` -/
def P12041883709613736504.Spec : Prop :=
  ∀ n, P12041883709613736504.a n = A138673 (n + 2)

end A138673

/-! ## A138673.P9904703337615269816

`Δ[record[A000010(n+1)]]²²%A000040(n+1)`
-/

namespace A138673.P9904703337615269816
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (((f1 (n + 1) - f1 n) ^ 2) ^ 2) (A000040 (n + 1))

end

end A138673.P9904703337615269816

namespace A138673

/-- `Δ[record[A000010(n+1)]]²²%A000040(n+1)` -/
def P9904703337615269816.Spec : Prop :=
  ∀ n, P9904703337615269816.a n = A138673 (n + 2)

end A138673

/-! ## A138673.P2354781966246831611

`A000040(n+2)²²%record[A014963(n+2)]`
-/

namespace A138673.P2354781966246831611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((A000040 (n + 2) ^ 2) ^ 2) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A138673.P2354781966246831611

namespace A138673

/-- `A000040(n+2)²²%record[A014963(n+2)]` -/
def P2354781966246831611.Spec : Prop :=
  ∀ n, P2354781966246831611.a n = A138673 (n + 2)

end A138673

/-! ## A138673.P5875987118270574343

`Δ[A000040(n+1)²²]%record[A051664(n+1)]`
-/

namespace A138673.P5875987118270574343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) ^ 2) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051664 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

end

end A138673.P5875987118270574343

namespace A138673

/-- `Δ[A000040(n+1)²²]%record[A051664(n+1)]` -/
def P5875987118270574343.Spec : Prop :=
  ∀ n, P5875987118270574343.a n = A138673 (n + 2)

end A138673

/-!
# A138674: a(n) = prime(n)^5 mod prime(n-1).

The programs for A138674, the canonical program `A138674.P4443392738146023738` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138674 has offset 2).

The definition of A138674 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A000040(n+2)^5)%A000040(n+1)` (program `A138674.P4443392738146023738`, by `A138674.P4443392738146023738.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138674.P4443392738146023738

`(A000040(n+2)^5)%A000040(n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138674

/-- `(A000040(n+2)^5)%A000040(n+1)` -/
def P4443392738146023738.Spec : Prop :=
  ∀ n, P4443392738146023738.a n = A138674 (n + 2)

theorem P4443392738146023738.correct : P4443392738146023738.Spec := by
  intro n
  simp only [A138674, Nat.add_sub_cancel]

end A138674

/-! ## A138674.P18389301819403337778

`A133536(n+1)%A000040(n+1)`
-/

namespace A138674.P18389301819403337778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133536 (n + 1)) (A000040 (n + 1))

end

end A138674.P18389301819403337778

namespace A138674

/-- `A133536(n+1)%A000040(n+1)` -/
def P18389301819403337778.Spec : Prop :=
  ∀ n, P18389301819403337778.a n = A138674 (n + 2)

end A138674

/-! ## A138674.P14366934395460575612

`(A001223(n+1)^5)%A000040(n+1)`
-/

namespace A138674.P14366934395460575612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001223 (n + 1) ^ 5) (A000040 (n + 1))

end

end A138674.P14366934395460575612

namespace A138674

/-- `(A001223(n+1)^5)%A000040(n+1)` -/
def P14366934395460575612.Spec : Prop :=
  ∀ n, P14366934395460575612.a n = A138674 (n + 2)

end A138674

/-! ## A138674.P612821932756930026

`A000584(A001223(n+1))%A000040(n+1)`
-/

namespace A138674.P612821932756930026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000584 (A001223 (n + 1)).toNat) (A000040 (n + 1))

end

end A138674.P612821932756930026

namespace A138674

/-- `A000584(A001223(n+1))%A000040(n+1)` -/
def P612821932756930026.Spec : Prop :=
  ∀ n, P612821932756930026.a n = A138674 (n + 2)

end A138674

/-! ## A138674.P14632976252491433425

`A050997(n+2)%A000040(n+1)`
-/

namespace A138674.P14632976252491433425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A050997 (n + 2)) (A000040 (n + 1))

end

end A138674.P14632976252491433425

namespace A138674

/-- `A050997(n+2)%A000040(n+1)` -/
def P14632976252491433425.Spec : Prop :=
  ∀ n, P14632976252491433425.a n = A138674 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14632976252491433425.correct : P14632976252491433425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138674] [A138674.P14632976252491433425.a, A138674.P4443392738146023738.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A050997, A050997.P5231147570234137425.a]

end A138674

/-! ## A138674.P4015246289893012657

`record[A006530(n+3)^5]%record[A020639(n+2)]`
-/

namespace A138674.P4015246289893012657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 3) ^ 5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

end

end A138674.P4015246289893012657

namespace A138674

/-- `record[A006530(n+3)^5]%record[A020639(n+2)]` -/
def P4015246289893012657.Spec : Prop :=
  ∀ n, P4015246289893012657.a n = A138674 (n + 2)

end A138674

/-! ## A138674.P241375036903767068

`Δ[record[A351193(n+2)]]%A000040(n+1)`
-/

namespace A138674.P241375036903767068
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351193 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A000040 (n + 1))

end

end A138674.P241375036903767068

namespace A138674

/-- `Δ[record[A351193(n+2)]]%A000040(n+1)` -/
def P241375036903767068.Spec : Prop :=
  ∀ n, P241375036903767068.a n = A138674 (n + 2)

end A138674

/-! ## A138674.P4844575317557086686

`A000584(A000040(n+2))%p?[A001057(n)]`
-/

namespace A138674.P4844575317557086686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000584 (A000040 (n + 2)).toNat) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A138674.P4844575317557086686

namespace A138674

/-- `A000584(A000040(n+2))%p?[A001057(n)]` -/
def P4844575317557086686.Spec : Prop :=
  ∀ n, P4844575317557086686.a n = A138674 (n + 2)

end A138674

/-!
# A138675: a(n) = prime(n)^6 mod prime(n-1).

The programs for A138675, the canonical program `A138675.P14217216066684947862` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138675 has offset 2).

The definition of A138675 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A000040(n+2)^6)%A000040(n+1)` (program `A138675.P14217216066684947862`, by `A138675.P14217216066684947862.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138675.P14217216066684947862

`(A000040(n+2)^6)%A000040(n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138675

/-- `(A000040(n+2)^6)%A000040(n+1)` -/
def P14217216066684947862.Spec : Prop :=
  ∀ n, P14217216066684947862.a n = A138675 (n + 2)

theorem P14217216066684947862.correct : P14217216066684947862.Spec := by
  intro n
  simp only [A138675, Nat.add_sub_cancel]

end A138675

/-! ## A138675.P18377254725840946739

`A133537(n+1)%A000040(n+1)`
-/

namespace A138675.P18377254725840946739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133537 (n + 1)) (A000040 (n + 1))

end

end A138675.P18377254725840946739

namespace A138675

/-- `A133537(n+1)%A000040(n+1)` -/
def P18377254725840946739.Spec : Prop :=
  ∀ n, P18377254725840946739.a n = A138675 (n + 2)

end A138675

/-! ## A138675.P5529647432753676996

`A001014(A001223(n+1))%A000040(n+1)`
-/

namespace A138675.P5529647432753676996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001014 (A001223 (n + 1)).toNat) (A000040 (n + 1))

end

end A138675.P5529647432753676996

namespace A138675

/-- `A001014(A001223(n+1))%A000040(n+1)` -/
def P5529647432753676996.Spec : Prop :=
  ∀ n, P5529647432753676996.a n = A138675 (n + 2)

end A138675

/-! ## A138675.P15231003595682070973

`A030516(n+2)%A000040(n+1)`
-/

namespace A138675.P15231003595682070973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030516 (n + 2)) (A000040 (n + 1))

end

end A138675.P15231003595682070973

namespace A138675

/-- `A030516(n+2)%A000040(n+1)` -/
def P15231003595682070973.Spec : Prop :=
  ∀ n, P15231003595682070973.a n = A138675 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15231003595682070973.correct : P15231003595682070973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138675] [A138675.P15231003595682070973.a, A138675.P14217216066684947862.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030516, A030516.P1711246340231228216.a]

end A138675

/-! ## A138675.P6789289417557741420

`A030078(n+2)²%A000040(n+1)`
-/

namespace A138675.P6789289417557741420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030078 (n + 2) ^ 2) (A000040 (n + 1))

end

end A138675.P6789289417557741420

namespace A138675

/-- `A030078(n+2)²%A000040(n+1)` -/
def P6789289417557741420.Spec : Prop :=
  ∀ n, P6789289417557741420.a n = A138675 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P6789289417557741420.correct : P6789289417557741420.Spec := by
  intro n
  simp only [A138675, Nat.add_sub_cancel, A138675.P6789289417557741420.a, A138675.P14217216066684947862.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030078, A030078.P13819432151207990454.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138675

/-! ## A138675.P17934159058837765995

`(p?[2*n+1]^6)%record[A014963(n+2)]`
-/

namespace A138675.P17934159058837765995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 6 : ℤ) (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

end

end A138675.P17934159058837765995

namespace A138675

/-- `(p?[2*n+1]^6)%record[A014963(n+2)]` -/
def P17934159058837765995.Spec : Prop :=
  ∀ n, P17934159058837765995.a n = A138675 (n + 2)

end A138675

/-! ## A138675.P5712730847490363731

`A001014(A000040(n+2))%A000040(n+1)`
-/

namespace A138675.P5712730847490363731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001014 (A000040 (n + 2)).toNat) (A000040 (n + 1))

end

end A138675.P5712730847490363731

namespace A138675

/-- `A001014(A000040(n+2))%A000040(n+1)` -/
def P5712730847490363731.Spec : Prop :=
  ∀ n, P5712730847490363731.a n = A138675 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5712730847490363731.correct : P5712730847490363731.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138675] [A138675.P5712730847490363731.a, A138675.P14217216066684947862.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001014, A001014.P10270364271630987481.a]

end A138675

/-!
# A138676: a(n) = prime(n)^7 mod prime(n-1).

The programs for A138676, the canonical program `A138676.P12308253876879137011` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138676 has offset 2).

The definition of A138676 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A000040(n+2)^7)%A000040(n+1)` (program `A138676.P12308253876879137011`, by `A138676.P12308253876879137011.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138676.P12308253876879137011

`(A000040(n+2)^7)%A000040(n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138676

/-- `(A000040(n+2)^7)%A000040(n+1)` -/
def P12308253876879137011.Spec : Prop :=
  ∀ n, P12308253876879137011.a n = A138676 (n + 2)

theorem P12308253876879137011.correct : P12308253876879137011.Spec := by
  intro n
  simp only [A138676, Nat.add_sub_cancel]

end A138676

/-! ## A138676.P15800436432943780900

`A086874(n+1)%A000040(n+1)`
-/

namespace A138676.P15800436432943780900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A086874 (n + 1)) (A000040 (n + 1))

end

end A138676.P15800436432943780900

namespace A138676

/-- `A086874(n+1)%A000040(n+1)` -/
def P15800436432943780900.Spec : Prop :=
  ∀ n, P15800436432943780900.a n = A138676 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15800436432943780900.correct : P15800436432943780900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138676] [A138676.P15800436432943780900.a, A138676.P12308253876879137011.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A086874, A086874.P14194867719360246777.a]

end A138676

/-! ## A138676.P12239620153227988365

`A133538(n+1)%A000040(n+1)`
-/

namespace A138676.P12239620153227988365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133538 (n + 1)) (A000040 (n + 1))

end

end A138676.P12239620153227988365

namespace A138676

/-- `A133538(n+1)%A000040(n+1)` -/
def P12239620153227988365.Spec : Prop :=
  ∀ n, P12239620153227988365.a n = A138676 (n + 2)

end A138676

/-! ## A138676.P10532196423872202998

`(A001223(n+1)^7)%A000040(n+1)`
-/

namespace A138676.P10532196423872202998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001223 (n + 1) ^ 7) (A000040 (n + 1))

end

end A138676.P10532196423872202998

namespace A138676

/-- `(A001223(n+1)^7)%A000040(n+1)` -/
def P10532196423872202998.Spec : Prop :=
  ∀ n, P10532196423872202998.a n = A138676 (n + 2)

end A138676

/-! ## A138676.P4385612133184803319

`A001015(A001223(n+1))%Δ[A007504(n)]`
-/

namespace A138676.P4385612133184803319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001015 (A001223 (n + 1)).toNat) (f1 (n + 1) - f1 n)

end

end A138676.P4385612133184803319

namespace A138676

/-- `A001015(A001223(n+1))%Δ[A007504(n)]` -/
def P4385612133184803319.Spec : Prop :=
  ∀ n, P4385612133184803319.a n = A138676 (n + 2)

end A138676

/-! ## A138676.P558407495407051129

`A001015(Δ[A000040(n+1)])%A000040(n+1)`
-/

namespace A138676.P558407495407051129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001015 (f1 (n + 1) - f1 n).toNat) (A000040 (n + 1))

end

end A138676.P558407495407051129

namespace A138676

/-- `A001015(Δ[A000040(n+1)])%A000040(n+1)` -/
def P558407495407051129.Spec : Prop :=
  ∀ n, P558407495407051129.a n = A138676 (n + 2)

end A138676

/-! ## A138676.P18344842826002168001

`(A000040(n+2)*A030516(n+2))%A000040(n+1)`
-/

namespace A138676.P18344842826002168001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 2) * A030516 (n + 2)) (A000040 (n + 1))

end

end A138676.P18344842826002168001

namespace A138676

/-- `(A000040(n+2)*A030516(n+2))%A000040(n+1)` -/
def P18344842826002168001.Spec : Prop :=
  ∀ n, P18344842826002168001.a n = A138676 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P18344842826002168001.correct : P18344842826002168001.Spec := by
  intro n
  simp only [A138676, Nat.add_sub_cancel, A138676.P18344842826002168001.a, A138676.P12308253876879137011.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030516, A030516.P1711246340231228216.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138676

/-! ## A138676.P17685450099871328248

`(Δ[A008578(n+2)]^7)%A008578(n+2)`
-/

namespace A138676.P17685450099871328248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f1 (n + 1) - f1 n) ^ 7) (A008578 (n + 2))

end

end A138676.P17685450099871328248

namespace A138676

/-- `(Δ[A008578(n+2)]^7)%A008578(n+2)` -/
def P17685450099871328248.Spec : Prop :=
  ∀ n, P17685450099871328248.a n = A138676 (n + 2)

end A138676

/-! ## A138676.P8125941442393442789

`A001015(A000040(n+2))%A000040(n+1)`
-/

namespace A138676.P8125941442393442789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001015 (A000040 (n + 2)).toNat) (A000040 (n + 1))

end

end A138676.P8125941442393442789

namespace A138676

/-- `A001015(A000040(n+2))%A000040(n+1)` -/
def P8125941442393442789.Spec : Prop :=
  ∀ n, P8125941442393442789.a n = A138676 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8125941442393442789.correct : P8125941442393442789.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138676] [A138676.P8125941442393442789.a, A138676.P12308253876879137011.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001015, A001015.P16876498052081657174.a]

end A138676

/-!
# A138677: Prime(n)^8 mod prime(n-1).

The programs for A138677, the canonical program `A138677.P15823071736785430701` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138677 has offset 2).

The definition of A138677 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A000040(n+2)^8)%A000040(n+1)` (program `A138677.P15823071736785430701`, by `A138677.P15823071736785430701.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138677.P15823071736785430701

`(A000040(n+2)^8)%A000040(n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138677

/-- `(A000040(n+2)^8)%A000040(n+1)` -/
def P15823071736785430701.Spec : Prop :=
  ∀ n, P15823071736785430701.a n = A138677 (n + 2)

theorem P15823071736785430701.correct : P15823071736785430701.Spec := by
  intro n
  simp only [A138677, Nat.add_sub_cancel]

end A138677

/-! ## A138677.P16036706344873517059

`A138673(n+2)²%A000040(n+1)`
-/

namespace A138677.P16036706344873517059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A138673 (n + 2) ^ 2) (A000040 (n + 1))

end

end A138677.P16036706344873517059

namespace A138677

/-- `A138673(n+2)²%A000040(n+1)` -/
def P16036706344873517059.Spec : Prop :=
  ∀ n, P16036706344873517059.a n = A138677 (n + 2)

end A138677

/-! ## A138677.P10696851949680845554

`(A001223(n+1)^8)%A000040(n+1)`
-/

namespace A138677.P10696851949680845554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001223 (n + 1) ^ 8) (A000040 (n + 1))

end

end A138677.P10696851949680845554

namespace A138677

/-- `(A001223(n+1)^8)%A000040(n+1)` -/
def P10696851949680845554.Spec : Prop :=
  ∀ n, P10696851949680845554.a n = A138677 (n + 2)

end A138677

/-! ## A138677.P14282766057730873660

`A069482(n+1)²²%A000040(n+1)`
-/

namespace A138677.P14282766057730873660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((A069482 (n + 1) ^ 2) ^ 2) (A000040 (n + 1))

end

end A138677.P14282766057730873660

namespace A138677

/-- `A069482(n+1)²²%A000040(n+1)` -/
def P14282766057730873660.Spec : Prop :=
  ∀ n, P14282766057730873660.a n = A138677 (n + 2)

end A138677

/-! ## A138677.P2223975058122029083

`A038702(n+2)²²%A000040(n+1)`
-/

namespace A138677.P2223975058122029083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((A038702 (n + 2) ^ 2) ^ 2) (A000040 (n + 1))

end

end A138677.P2223975058122029083

namespace A138677

/-- `A038702(n+2)²²%A000040(n+1)` -/
def P2223975058122029083.Spec : Prop :=
  ∀ n, P2223975058122029083.a n = A138677 (n + 2)

end A138677

/-! ## A138677.P6647256625073919047

`A000583(A076821(n+1))%Δ[A007504(n)]`
-/

namespace A138677.P6647256625073919047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000583 (A076821 (n + 1)).toNat) (f1 (n + 1) - f1 n)

end

end A138677.P6647256625073919047

namespace A138677

/-- `A000583(A076821(n+1))%Δ[A007504(n)]` -/
def P6647256625073919047.Spec : Prop :=
  ∀ n, P6647256625073919047.a n = A138677 (n + 2)

end A138677

/-! ## A138677.P17594670621490382425

`A001016(A001223(n+1))%A000040(n+1)`
-/

namespace A138677.P17594670621490382425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001016 (A001223 (n + 1)).toNat) (A000040 (n + 1))

end

end A138677.P17594670621490382425

namespace A138677

/-- `A001016(A001223(n+1))%A000040(n+1)` -/
def P17594670621490382425.Spec : Prop :=
  ∀ n, P17594670621490382425.a n = A138677 (n + 2)

end A138677

/-! ## A138677.P16000587032590968290

`A030514(n+2)²%A008578(n+2)`
-/

namespace A138677.P16000587032590968290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030514 (n + 2) ^ 2) (A008578 (n + 2))

end

end A138677.P16000587032590968290

namespace A138677

/-- `A030514(n+2)²%A008578(n+2)` -/
def P16000587032590968290.Spec : Prop :=
  ∀ n, P16000587032590968290.a n = A138677 (n + 2)

end A138677

/-! ## A138677.P9894852533511361116

`Δ[A001248(n+1)]²²%A000040(n+1)`
-/

namespace A138677.P9894852533511361116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (((f1 (n + 1) - f1 n) ^ 2) ^ 2) (A000040 (n + 1))

end

end A138677.P9894852533511361116

namespace A138677

/-- `Δ[A001248(n+1)]²²%A000040(n+1)` -/
def P9894852533511361116.Spec : Prop :=
  ∀ n, P9894852533511361116.a n = A138677 (n + 2)

end A138677

/-! ## A138677.P619005037230650245

`A001016(Δ[A000040(n+1)])%A000040(n+1)`
-/

namespace A138677.P619005037230650245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001016 (f1 (n + 1) - f1 n).toNat) (A000040 (n + 1))

end

end A138677.P619005037230650245

namespace A138677

/-- `A001016(Δ[A000040(n+1)])%A000040(n+1)` -/
def P619005037230650245.Spec : Prop :=
  ∀ n, P619005037230650245.a n = A138677 (n + 2)

end A138677

/-! ## A138677.P4376979045696650595

`A001016(A001223(n+1))%p?[A001057(n)]`
-/

namespace A138677.P4376979045696650595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001016 (A001223 (n + 1)).toNat) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A138677.P4376979045696650595

namespace A138677

/-- `A001016(A001223(n+1))%p?[A001057(n)]` -/
def P4376979045696650595.Spec : Prop :=
  ∀ n, P4376979045696650595.a n = A138677 (n + 2)

end A138677

/-! ## A138677.P2493339308345784269

`A000583(A038702(n+2))%p?[A001057(n)]`
-/

namespace A138677.P2493339308345784269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000583 (A038702 (n + 2)).toNat) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A138677.P2493339308345784269

namespace A138677

/-- `A000583(A038702(n+2))%p?[A001057(n)]` -/
def P2493339308345784269.Spec : Prop :=
  ∀ n, P2493339308345784269.a n = A138677 (n + 2)

end A138677

/-!
# A138678: Prime(n)^9 mod prime(n-1).

The programs for A138678, the canonical program `A138678.P8007773015076282732` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138678 has offset 2).

The definition of A138678 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A000040(n+2)^9)%A000040(n+1)` (program `A138678.P8007773015076282732`, by `A138678.P8007773015076282732.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A138678.P8007773015076282732

`(A000040(n+2)^9)%A000040(n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A138678

/-- `(A000040(n+2)^9)%A000040(n+1)` -/
def P8007773015076282732.Spec : Prop :=
  ∀ n, P8007773015076282732.a n = A138678 (n + 2)

theorem P8007773015076282732.correct : P8007773015076282732.Spec := by
  intro n
  simp only [A138678, Nat.add_sub_cancel]

end A138678

/-! ## A138678.P11413703463730454950

`A001017(A001223(n+1))%Δ[A007504(n)]`
-/

namespace A138678.P11413703463730454950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001017 (A001223 (n + 1)).toNat) (f1 (n + 1) - f1 n)

end

end A138678.P11413703463730454950

namespace A138678

/-- `A001017(A001223(n+1))%Δ[A007504(n)]` -/
def P11413703463730454950.Spec : Prop :=
  ∀ n, P11413703463730454950.a n = A138678 (n + 2)

end A138678

/-! ## A138678.P13571776916045374750

`(A038702(n+2)*A138676(n+2))%A000040(n+1)`
-/

namespace A138678.P13571776916045374750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038702 (n + 2) * A138676 (n + 2)) (A000040 (n + 1))

end

end A138678.P13571776916045374750

namespace A138678

/-- `(A038702(n+2)*A138676(n+2))%A000040(n+1)` -/
def P13571776916045374750.Spec : Prop :=
  ∀ n, P13571776916045374750.a n = A138678 (n + 2)

end A138678

/-! ## A138678.P8787194318226758624

`A001017(Δ[A000040(n+1)])%A000040(n+1)`
-/

namespace A138678.P8787194318226758624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001017 (f1 (n + 1) - f1 n).toNat) (A000040 (n + 1))

end

end A138678.P8787194318226758624

namespace A138678

/-- `A001017(Δ[A000040(n+1)])%A000040(n+1)` -/
def P8787194318226758624.Spec : Prop :=
  ∀ n, P8787194318226758624.a n = A138678 (n + 2)

end A138678

/-! ## A138678.P13024752011133389853

`A000578(A138672(n+2))%A000040(n+1)`
-/

namespace A138678.P13024752011133389853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000578 (A138672 (n + 2)).toNat) (A000040 (n + 1))

end

end A138678.P13024752011133389853

namespace A138678

/-- `A000578(A138672(n+2))%A000040(n+1)` -/
def P13024752011133389853.Spec : Prop :=
  ∀ n, P13024752011133389853.a n = A138678 (n + 2)

end A138678

/-! ## A138678.P3007890511017575205

`A001017(A065091(n+1))%A273960(n+1)`
-/

namespace A138678.P3007890511017575205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001017 (A065091 (n + 1)).toNat) (A273960 (n + 1))

end

end A138678.P3007890511017575205

namespace A138678

/-- `A001017(A065091(n+1))%A273960(n+1)` -/
def P3007890511017575205.Spec : Prop :=
  ∀ n, P3007890511017575205.a n = A138678 (n + 2)

end A138678

/-!
# A138679: Prime(n)^10 mod prime(n-1).

The programs for A138679, the canonical program `A138679.P7692524166590692008` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138679 has offset 2).

The definition of A138679 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138679.P7692524166590692008

`A138674(2+n)²%A000040(n+1)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A138679

/-- `A138674(2+n)²%A000040(n+1)` -/
def P7692524166590692008.Spec : Prop :=
  ∀ n, P7692524166590692008.a n = A138679 (n + 2)

theorem P7692524166590692008.correct : P7692524166590692008.Spec := by
  intro n
  simp only [A138679, Nat.add_sub_cancel]

end A138679

/-! ## A138679.P1013697105204562685

`(A001223(n+1)^10)%A000040(n+1)`
-/

namespace A138679.P1013697105204562685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001223 (n + 1) ^ 10) (A000040 (n + 1))

end

end A138679.P1013697105204562685

namespace A138679

/-- `(A001223(n+1)^10)%A000040(n+1)` -/
def P1013697105204562685.Spec : Prop :=
  ∀ n, P1013697105204562685.a n = A138679 (n + 2)

end A138679

/-! ## A138679.P661758818640687760

`A008454(A001223(1+n))%A000040(n+1)`
-/

namespace A138679.P661758818640687760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008454 (A001223 (1 + n)).toNat) (A000040 (n + 1))

end

end A138679.P661758818640687760

namespace A138679

/-- `A008454(A001223(1+n))%A000040(n+1)` -/
def P661758818640687760.Spec : Prop :=
  ∀ n, P661758818640687760.a n = A138679 (n + 2)

end A138679

/-! ## A138679.P11965886678357338834

`A000584(A038702(n+2))%A000040(n+1)`
-/

namespace A138679.P11965886678357338834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000584 (A038702 (n + 2)).toNat) (A000040 (n + 1))

end

end A138679.P11965886678357338834

namespace A138679

/-- `A000584(A038702(n+2))%A000040(n+1)` -/
def P11965886678357338834.Spec : Prop :=
  ∀ n, P11965886678357338834.a n = A138679 (n + 2)

end A138679

/-! ## A138679.P9575642889515772929

`A000584(A001223(n+1)²)%A000040(n+1)`
-/

namespace A138679.P9575642889515772929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000584 (A001223 (n + 1) ^ 2).toNat) (A000040 (n + 1))

end

end A138679.P9575642889515772929

namespace A138679

/-- `A000584(A001223(n+1)²)%A000040(n+1)` -/
def P9575642889515772929.Spec : Prop :=
  ∀ n, P9575642889515772929.a n = A138679 (n + 2)

end A138679

/-! ## A138679.P14574354422726211855

`(A001223(n+1)*A138678(n+2))%A000040(n+1)`
-/

namespace A138679.P14574354422726211855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001223 (n + 1) * A138678 (n + 2)) (A000040 (n + 1))

end

end A138679.P14574354422726211855

namespace A138679

/-- `(A001223(n+1)*A138678(n+2))%A000040(n+1)` -/
def P14574354422726211855.Spec : Prop :=
  ∀ n, P14574354422726211855.a n = A138679 (n + 2)

end A138679

/-! ## A138679.P1411733939199865965

`(A038702(n+2)*A138677(n+2))%A000040(n+1)`
-/

namespace A138679.P1411733939199865965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038702 (n + 2) * A138677 (n + 2)) (A000040 (n + 1))

end

end A138679.P1411733939199865965

namespace A138679

/-- `(A038702(n+2)*A138677(n+2))%A000040(n+1)` -/
def P1411733939199865965.Spec : Prop :=
  ∀ n, P1411733939199865965.a n = A138679 (n + 2)

end A138679

/-! ## A138679.P4066935393155560690

`(A000040(n+2)^10)%A000040(n+1)`
-/

namespace A138679.P4066935393155560690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 2) ^ 10) (A000040 (n + 1))

end

end A138679.P4066935393155560690

namespace A138679

/-- `(A000040(n+2)^10)%A000040(n+1)` -/
def P4066935393155560690.Spec : Prop :=
  ∀ n, P4066935393155560690.a n = A138679 (n + 2)

end A138679

/-! ## A138679.P8299144488255667996

`A008454(Δ[A000040(n+1)])%A000040(n+1)`
-/

namespace A138679.P8299144488255667996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008454 (f1 (n + 1) - f1 n).toNat) (A000040 (n + 1))

end

end A138679.P8299144488255667996

namespace A138679

/-- `A008454(Δ[A000040(n+1)])%A000040(n+1)` -/
def P8299144488255667996.Spec : Prop :=
  ∀ n, P8299144488255667996.a n = A138679 (n + 2)

end A138679

/-! ## A138679.P3226317966245171935

`A138674(n+2)²%record[A162753(n)]`
-/

namespace A138679.P3226317966245171935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162753 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A138674 (n + 2) ^ 2) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A138679.P3226317966245171935

namespace A138679

/-- `A138674(n+2)²%record[A162753(n)]` -/
def P3226317966245171935.Spec : Prop :=
  ∀ n, P3226317966245171935.a n = A138679 (n + 2)

end A138679

/-!
# A138680: Prime(n)^11 mod prime(n-1).

The programs for A138680, the canonical program `A138680.P17821806884942595706` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138680 has offset 2).

The definition of A138680 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138680.P2831527664996834185

`A008455(A001223(n+1))%A000040(n+1)`
-/

namespace A138680.P2831527664996834185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008455 (A001223 (n + 1)).toNat) (A000040 (n + 1))

end

end A138680.P2831527664996834185

namespace A138680

/-- `A008455(A001223(n+1))%A000040(n+1)` -/
def P2831527664996834185.Spec : Prop :=
  ∀ n, P2831527664996834185.a n = A138680 (n + 2)

end A138680

/-! ## A138680.P968206601093689077

`(A001223(n+1)*A138679(n+2))%A000040(n+1)`
-/

namespace A138680.P968206601093689077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001223 (n + 1) * A138679 (n + 2)) (A000040 (n + 1))

end

end A138680.P968206601093689077

namespace A138680

/-- `(A001223(n+1)*A138679(n+2))%A000040(n+1)` -/
def P968206601093689077.Spec : Prop :=
  ∀ n, P968206601093689077.a n = A138680 (n + 2)

end A138680

/-! ## A138680.P17821806884942595706

`(A038702(n+2)*A138678(n+2))%A000040(n+1)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A138680

/-- `(A038702(n+2)*A138678(n+2))%A000040(n+1)` -/
def P17821806884942595706.Spec : Prop :=
  ∀ n, P17821806884942595706.a n = A138680 (n + 2)

theorem P17821806884942595706.correct : P17821806884942595706.Spec := by
  intro n
  simp only [A138680, Nat.add_sub_cancel]

end A138680

/-! ## A138680.P4745276288011162887

`A008455(Δ[A000040(n+1)])%A000040(n+1)`
-/

namespace A138680.P4745276288011162887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008455 (f1 (n + 1) - f1 n).toNat) (A000040 (n + 1))

end

end A138680.P4745276288011162887

namespace A138680

/-- `A008455(Δ[A000040(n+1)])%A000040(n+1)` -/
def P4745276288011162887.Spec : Prop :=
  ∀ n, P4745276288011162887.a n = A138680 (n + 2)

end A138680

/-!
# A138681: Prime(n)^12 mod prime(n-1).

The programs for A138681, the canonical program `A138681.P10355278238073095109` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138681 has offset 2).

The definition of A138681 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138681.P10355278238073095109

`A138675(n+2)²%A000040(n+1)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A138681

/-- `A138675(n+2)²%A000040(n+1)` -/
def P10355278238073095109.Spec : Prop :=
  ∀ n, P10355278238073095109.a n = A138681 (n + 2)

theorem P10355278238073095109.correct : P10355278238073095109.Spec := by
  intro n
  simp only [A138681, Nat.add_sub_cancel]

end A138681

/-! ## A138681.P1222881224740551821

`A008456(A001223(n+1))%A000040(n+1)`
-/

namespace A138681.P1222881224740551821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008456 (A001223 (n + 1)).toNat) (A000040 (n + 1))

end

end A138681.P1222881224740551821

namespace A138681

/-- `A008456(A001223(n+1))%A000040(n+1)` -/
def P1222881224740551821.Spec : Prop :=
  ∀ n, P1222881224740551821.a n = A138681 (n + 2)

end A138681

/-! ## A138681.P7127946769206269541

`A000583(A138672(n+2))%A000040(n+1)`
-/

namespace A138681.P7127946769206269541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000583 (A138672 (n + 2)).toNat) (A000040 (n + 1))

end

end A138681.P7127946769206269541

namespace A138681

/-- `A000583(A138672(n+2))%A000040(n+1)` -/
def P7127946769206269541.Spec : Prop :=
  ∀ n, P7127946769206269541.a n = A138681 (n + 2)

end A138681

/-! ## A138681.P10195337914218425659

`A138675(n+2)²%p?[A004442(n)]`
-/

namespace A138681.P10195337914218425659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A138675 (n + 2) ^ 2) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A138681.P10195337914218425659

namespace A138681

/-- `A138675(n+2)²%p?[A004442(n)]` -/
def P10195337914218425659.Spec : Prop :=
  ∀ n, P10195337914218425659.a n = A138681 (n + 2)

end A138681

/-!
# A138683: a(1)=1 and, for n>1, a(n) is the smallest integer greater than a(n-1) such that a(n) and a(k) do not sum to a term of A001333 (Numerators of continued fraction convergents to sqrt(2)).

The programs for A138683, there is no canonical definition to state claims against.
-/

/-! ## A138683.P5527965676883581267

`A138684(n)+a(n-1)` with `a(0)=2`
-/

namespace A138683.P5527965676883581267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A138684 n + a (n - 1)

end

end A138683.P5527965676883581267

/-! ## A138683.P14327051853243929424

`∑[A138684(abs(1-n)+1)]-1`
-/

namespace A138683.P14327051853243929424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138684 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A138683.P14327051853243929424

/-! ## A138683.P10540900344018904331

`∑[A138684(n^(a(n-1)%2))]` with `a(0)=2`
-/

namespace A138683.P10540900344018904331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  A138684 (SequenceMachineLib.roundAway ((n : ℚ) ^ (Int.tmod (f1 (n - 1)) 2 : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A138683.P10540900344018904331

/-! ## A138683.P9220010744995475719

`1+∑[A138684(A028310(n))]`
-/

namespace A138683.P9220010744995475719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138684 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A138683.P9220010744995475719

/-! ## A138683.P1871210991449768016

`A233583(∑[A138684(abs(1-n)+1)])`
-/

namespace A138683.P1871210991449768016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138684 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A138683.P1871210991449768016

/-! ## A138683.P6291246996904281317

`∑[A054977(n)*A138684(A028310(n))]`
-/

namespace A138683.P6291246996904281317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n * A138684 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A138683.P6291246996904281317

/-!
# A138684: First differences of A138683.

The programs for A138684, there is no canonical definition to state claims against.
-/

/-! ## A138684.P6185866730810387910

`Δ[A138683(1+n)]`
-/

namespace A138684.P6185866730810387910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138683 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A138684.P6185866730810387910

/-! ## A138684.P3364249537907790010

`Δ[record[A138683(A020986(n))]]`
-/

namespace A138684.P3364249537907790010
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138683 (A020986 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A138684.P3364249537907790010

/-! ## A138684.P10353532938635583444

`Δ[record[A138683(A065648(n))]]`
-/

namespace A138684.P10353532938635583444
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138683 (A065648 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A138684.P10353532938635583444

/-! ## A138684.P4112501397565953934

`Δ[record[A138683(A134478(n))]]`
-/

namespace A138684.P4112501397565953934
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138683 (A134478 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A138684.P4112501397565953934

/-! ## A138684.P18057426988195188947

`Δ[record[A138683(A141256(n))]]`
-/

namespace A138684.P18057426988195188947
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138683 (A141256 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A138684.P18057426988195188947

/-! ## A138684.P18337826076903364572

`Δ[record[A138683(A242112(n))]]`
-/

namespace A138684.P18337826076903364572
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138683 (A242112 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A138684.P18337826076903364572

/-! ## A138684.P12933960848926748355

`A138683(n+2)-A138683(n+1)`
-/

namespace A138684.P12933960848926748355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138683 (n + 2) - A138683 (n + 1)

end

end A138684.P12933960848926748355

/-!
# A138685: Numbers k such that there is no prime of the form 2k + p^2 for any prime p.

The programs for A138685, the canonical program `A138685.P12092823936587386167` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138685 has offset 1).

The definition of A138685 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138685.P12092823936587386167

`3*A059324(1+n)-2`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A138685

/-- `3*A059324(1+n)-2` -/
def P12092823936587386167.Spec : Prop :=
  ∀ n, P12092823936587386167.a n = A138685 (n + 1)

theorem P12092823936587386167.correct : P12092823936587386167.Spec := by
  intro n
  simp only [A138685, Nat.add_sub_cancel]

end A138685

/-! ## A138685.P18398520331941946954

`3*A046953(1+n)-5`
-/

namespace A138685.P18398520331941946954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A046953 (1 + n) - 5

end

end A138685.P18398520331941946954

namespace A138685

/-- `3*A046953(1+n)-5` -/
def P18398520331941946954.Spec : Prop :=
  ∀ n, P18398520331941946954.a n = A138685 (n + 1)

end A138685

/-! ## A138685.P4209675634144002680

`(A092256(1+n)-9)/2`
-/

namespace A138685.P4209675634144002680
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092256 (1 + n) - 9 : ℚ) / 2

end

end A138685.P4209675634144002680

namespace A138685

/-- `(A092256(1+n)-9)/2` -/
def P4209675634144002680.Spec : Prop :=
  ∀ n, P4209675634144002680.a n = (A138685 (n + 1) : ℚ)

end A138685

/-! ## A138685.P11997706580535401224

`3*comp[A059325(n+1)]-2`
-/

namespace A138685.P11997706580535401224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059325 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - 2

end

end A138685.P11997706580535401224

namespace A138685

/-- `3*comp[A059325(n+1)]-2` -/
def P11997706580535401224.Spec : Prop :=
  ∀ n, P11997706580535401224.a n = A138685 (n + 1)

end A138685

/-! ## A138685.P15115790109923083148

`3*lt[2, A000005(6*n+5)]-2`
-/

namespace A138685.P15115790109923083148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (6 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 2

end

end A138685.P15115790109923083148

namespace A138685

/-- `3*lt[2, A000005(6*n+5)]-2` -/
def P15115790109923083148.Spec : Prop :=
  ∀ n, P15115790109923083148.a n = A138685 (n + 1)

end A138685

/-! ## A138685.P8210808090178016383

`A064634(n+1)-3+n`
-/

namespace A138685.P8210808090178016383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064634 (n + 1) - 3 + (n : ℤ)

end

end A138685.P8210808090178016383

namespace A138685

/-- `A064634(n+1)-3+n` -/
def P8210808090178016383.Spec : Prop :=
  ∀ n, P8210808090178016383.a n = A138685 (n + 1)

end A138685

/-! ## A138685.P10318484346303037150

`A016789(A059324(n+1)-1)-1`
-/

namespace A138685.P10318484346303037150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 (A059324 (n + 1) - 1).toNat - 1

end

end A138685.P10318484346303037150

namespace A138685

/-- `A016789(A059324(n+1)-1)-1` -/
def P10318484346303037150.Spec : Prop :=
  ∀ n, P10318484346303037150.a n = A138685 (n + 1)

end A138685

/-! ## A138685.P3896365995676173985

`A016933(A046953(n+1)-2)/2`
-/

namespace A138685.P3896365995676173985
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016933 (A046953 (n + 1) - 2).toNat : ℚ) / 2

end

end A138685.P3896365995676173985

namespace A138685

/-- `A016933(A046953(n+1)-2)/2` -/
def P3896365995676173985.Spec : Prop :=
  ∀ n, P3896365995676173985.a n = (A138685 (n + 1) : ℚ)

end A138685

/-! ## A138685.P5453376372991856764

`A059324(n+1)+A005843(A059324(n+1)-1)`
-/

namespace A138685.P5453376372991856764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059324 (n + 1) + A005843 (A059324 (n + 1) - 1).toNat

end

end A138685.P5453376372991856764

namespace A138685

/-- `A059324(n+1)+A005843(A059324(n+1)-1)` -/
def P5453376372991856764.Spec : Prop :=
  ∀ n, P5453376372991856764.a n = A138685 (n + 1)

end A138685

/-! ## A138685.P18376603333022441638

`A046953(n+1)+A004273(A046953(n+1)-2)`
-/

namespace A138685.P18376603333022441638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046953 (n + 1) + A004273 (A046953 (n + 1) - 2).toNat

end

end A138685.P18376603333022441638

namespace A138685

/-- `A046953(n+1)+A004273(A046953(n+1)-2)` -/
def P18376603333022441638.Spec : Prop :=
  ∀ n, P18376603333022441638.a n = A138685 (n + 1)

end A138685

/-! ## A138685.P3468708566070667050

`A234429(A059324(n+1))`
-/

namespace A138685.P3468708566070667050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234429 (A059324 (n + 1)).toNat

end

end A138685.P3468708566070667050

namespace A138685

/-- `A234429(A059324(n+1))` -/
def P3468708566070667050.Spec : Prop :=
  ∀ n, P3468708566070667050.a n = A138685 (n + 1)

end A138685

/-! ## A138685.P17060726573442410333

`A033627(A046953(n+1))`
-/

namespace A138685.P17060726573442410333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033627 (A046953 (n + 1)).toNat

end

end A138685.P17060726573442410333

namespace A138685

/-- `A033627(A046953(n+1))` -/
def P17060726573442410333.Spec : Prop :=
  ∀ n, P17060726573442410333.a n = A138685 (n + 1)

end A138685

/-! ## A138685.P6523451331104699013

`∩[A155723(n+1), A016777(n)]`
-/

namespace A138685.P6523451331104699013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138685.P6523451331104699013

namespace A138685

/-- `∩[A155723(n+1), A016777(n)]` -/
def P6523451331104699013.Spec : Prop :=
  ∀ n, (P6523451331104699013.a n : ℤ) = A138685 (n + 1)

end A138685

/-! ## A138685.P8226733202064144892

`∩[A155723(n+1), A112414(n)]`
-/

namespace A138685.P8226733202064144892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112414 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138685.P8226733202064144892

namespace A138685

/-- `∩[A155723(n+1), A112414(n)]` -/
def P8226733202064144892.Spec : Prop :=
  ∀ n, (P8226733202064144892.a n : ℤ) = A138685 (n + 1)

end A138685

/-! ## A138685.P17134765703216423120

`∩[A033627(n+1), A155723(n+1)]`
-/

namespace A138685.P17134765703216423120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033627 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155723 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138685.P17134765703216423120

namespace A138685

/-- `∩[A033627(n+1), A155723(n+1)]` -/
def P17134765703216423120.Spec : Prop :=
  ∀ n, (P17134765703216423120.a n : ℤ) = A138685 (n + 1)

end A138685

/-! ## A138685.P17368074558337744546

`lt[A138479(n+1), 1]+1`
-/

namespace A138685.P17368074558337744546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138479 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A138685.P17368074558337744546

namespace A138685

/-- `lt[A138479(n+1), 1]+1` -/
def P17368074558337744546.Spec : Prop :=
  ∀ n, (P17368074558337744546.a n : ℤ) = A138685 (n + 1)

end A138685

/-! ## A138685.P16645301884023040742

`A016777(eq[0, A138479(3*n+1)])`
-/

namespace A138685.P16645301884023040742
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138479 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A138685.P16645301884023040742

namespace A138685

/-- `A016777(eq[0, A138479(3*n+1)])` -/
def P16645301884023040742.Spec : Prop :=
  ∀ n, P16645301884023040742.a n = A138685 (n + 1)

end A138685

/-! ## A138685.P3386382478489560460

`eq[A073423(n), A138479(n+2)]+2`
-/

namespace A138685.P3386382478489560460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073423 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138479 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A138685.P3386382478489560460

namespace A138685

/-- `eq[A073423(n), A138479(n+2)]+2` -/
def P3386382478489560460.Spec : Prop :=
  ∀ n, (P3386382478489560460.a n : ℤ) = A138685 (n + 1)

end A138685

/-! ## A138685.P11345902660069393806

`eq[A010051(n+1), A138479(n+2)]+2`
-/

namespace A138685.P11345902660069393806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138479 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A138685.P11345902660069393806

namespace A138685

/-- `eq[A010051(n+1), A138479(n+2)]+2` -/
def P11345902660069393806.Spec : Prop :=
  ∀ n, (P11345902660069393806.a n : ℤ) = A138685 (n + 1)

end A138685

/-! ## A138685.P170360647796024778

`eq[A088422(n+1), A102283(n)]`
-/

namespace A138685.P170360647796024778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088422 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102283 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A138685.P170360647796024778

namespace A138685

/-- `eq[A088422(n+1), A102283(n)]` -/
def P170360647796024778.Spec : Prop :=
  ∀ n, (P170360647796024778.a n : ℤ) = A138685 (n + 1)

end A138685

/-!
# A138686: Primes in A138685.

The programs for A138686, the canonical program `A138686.P6359265090745063621` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138686 has offset 1).

The definition of A138686 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1626 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138686.P6359265090745063621

`p?[A138685(n+1)]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A138686

/-- `p?[A138685(n+1)]` -/
def P6359265090745063621.Spec : Prop :=
  ∀ n, P6359265090745063621.a n = A138686 (n + 1)

theorem P6359265090745063621.correct : P6359265090745063621.Spec := by
  intro n
  simp only [A138686, Nat.add_sub_cancel]

end A138686

/-! ## A138686.P2321718610568599709

`p?[3*A059324(n+1)-2]`
-/

namespace A138686.P2321718610568599709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A059324 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138686.P2321718610568599709

namespace A138686

/-- `p?[3*A059324(n+1)-2]` -/
def P2321718610568599709.Spec : Prop :=
  ∀ n, P2321718610568599709.a n = A138686 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2321718610568599709.correct : P2321718610568599709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138686] [A138686.P2321718610568599709.f1, A138686.P2321718610568599709.a, A138686.P6359265090745063621.f1, A138686.P6359265090745063621.a] [A059324, A059324.P9355351555036225255.f1, A059324.P9355351555036225255.f2, A059324.P9355351555036225255.a, A138685, A138685.P12092823936587386167.a, A075743, A075743.P8124416718606607743.a, A007310, A007310.P9946423629536973135.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A138686

/-! ## A138686.P2196993256531691644

`p?[3*A046953(n+1)-5]`
-/

namespace A138686.P2196993256531691644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A046953 (n + 1) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A138686.P2196993256531691644

namespace A138686

/-- `p?[3*A046953(n+1)-5]` -/
def P2196993256531691644.Spec : Prop :=
  ∀ n, P2196993256531691644.a n = A138686 (n + 1)

end A138686

/-! ## A138686.P1651273240861621031

`filter[A138685(n+1), A010051(#)]`
-/

namespace A138686.P1651273240861621031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A138686.P1651273240861621031

namespace A138686

/-- `filter[A138685(n+1), A010051(#)]` -/
def P1651273240861621031.Spec : Prop :=
  ∀ n, P1651273240861621031.a n = A138686 (n + 1)

end A138686

/-! ## A138686.P15087291215309372554

`filter[A138685(n+1), A304793(#)]`
-/

namespace A138686.P15087291215309372554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A304793 (f1 j).toNat = 1) n)

end

end A138686.P15087291215309372554

namespace A138686

/-- `filter[A138685(n+1), A304793(#)]` -/
def P15087291215309372554.Spec : Prop :=
  ∀ n, P15087291215309372554.a n = A138686 (n + 1)

end A138686

/-! ## A138686.P8397065314872433490

`filter[A138685(n+1), A380467(#)]`
-/

namespace A138686.P8397065314872433490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A138686.P8397065314872433490

namespace A138686

/-- `filter[A138685(n+1), A380467(#)]` -/
def P8397065314872433490.Spec : Prop :=
  ∀ n, P8397065314872433490.a n = A138686 (n + 1)

end A138686

/-! ## A138686.P6621497303910575049

`∩[A000040(n+1), A138685(n+1)]`
-/

namespace A138686.P6621497303910575049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138686.P6621497303910575049

namespace A138686

/-- `∩[A000040(n+1), A138685(n+1)]` -/
def P6621497303910575049.Spec : Prop :=
  ∀ n, (P6621497303910575049.a n : ℤ) = A138686 (n + 1)

end A138686

/-! ## A138686.P17404760592645680982

`∩[A002476(n+1), A138685(n+1)]`
-/

namespace A138686.P17404760592645680982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002476 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138686.P17404760592645680982

namespace A138686

/-- `∩[A002476(n+1), A138685(n+1)]` -/
def P17404760592645680982.Spec : Prop :=
  ∀ n, (P17404760592645680982.a n : ℤ) = A138686 (n + 1)

end A138686

/-! ## A138686.P245980008650657239

`∩[A004139(n+1), A138685(n+1)]`
-/

namespace A138686.P245980008650657239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138686.P245980008650657239

namespace A138686

/-- `∩[A004139(n+1), A138685(n+1)]` -/
def P245980008650657239.Spec : Prop :=
  ∀ n, (P245980008650657239.a n : ℤ) = A138686 (n + 1)

end A138686

/-! ## A138686.P230223875629915025

`∩[A006005(n+1), A138685(n+1)]`
-/

namespace A138686.P230223875629915025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138686.P230223875629915025

namespace A138686

/-- `∩[A006005(n+1), A138685(n+1)]` -/
def P230223875629915025.Spec : Prop :=
  ∀ n, (P230223875629915025.a n : ℤ) = A138686 (n + 1)

end A138686

/-! ## A138686.P13418576054080960652

`∩[A007645(n+1), A138685(n+1)]`
-/

namespace A138686.P13418576054080960652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007645 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138686.P13418576054080960652

namespace A138686

/-- `∩[A007645(n+1), A138685(n+1)]` -/
def P13418576054080960652.Spec : Prop :=
  ∀ n, (P13418576054080960652.a n : ℤ) = A138686 (n + 1)

end A138686

/-! ## A138686.P10695748301208728244

`∩[A008578(n+1), A138685(n+1)]`
-/

namespace A138686.P10695748301208728244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138686.P10695748301208728244

namespace A138686

/-- `∩[A008578(n+1), A138685(n+1)]` -/
def P10695748301208728244.Spec : Prop :=
  ∀ n, (P10695748301208728244.a n : ℤ) = A138686 (n + 1)

end A138686

/-! ## A138686.P14685532191182892118

`∩[A033946(n+1), A138685(n+1)]`
-/

namespace A138686.P14685532191182892118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138686.P14685532191182892118

namespace A138686

/-- `∩[A033946(n+1), A138685(n+1)]` -/
def P14685532191182892118.Spec : Prop :=
  ∀ n, (P14685532191182892118.a n : ℤ) = A138686 (n + 1)

end A138686

/-! ## A138686.P16379493724342094698

`∩[A040116(n+1), A138685(n+1)]`
-/

namespace A138686.P16379493724342094698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138686.P16379493724342094698

namespace A138686

/-- `∩[A040116(n+1), A138685(n+1)]` -/
def P16379493724342094698.Spec : Prop :=
  ∀ n, (P16379493724342094698.a n : ℤ) = A138686 (n + 1)

end A138686

/-! ## A138686.P4688355875249083820

`∩[A045319(n+1), A138685(n+1)]`
-/

namespace A138686.P4688355875249083820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138686.P4688355875249083820

namespace A138686

/-- `∩[A045319(n+1), A138685(n+1)]` -/
def P4688355875249083820.Spec : Prop :=
  ∀ n, (P4688355875249083820.a n : ℤ) = A138686 (n + 1)

end A138686

/-! ## A138686.P15244662352299859010

`∩[A045331(n+1), A138685(n+1)]`
-/

namespace A138686.P15244662352299859010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045331 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138686.P15244662352299859010

namespace A138686

/-- `∩[A045331(n+1), A138685(n+1)]` -/
def P15244662352299859010.Spec : Prop :=
  ∀ n, (P15244662352299859010.a n : ℤ) = A138686 (n + 1)

end A138686

/-! ## A138686.P283377172648262778

`∩[A045344(n+1), A138685(n+1)]`
-/

namespace A138686.P283377172648262778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138686.P283377172648262778

namespace A138686

/-- `∩[A045344(n+1), A138685(n+1)]` -/
def P283377172648262778.Spec : Prop :=
  ∀ n, (P283377172648262778.a n : ℤ) = A138686 (n + 1)

end A138686

/-! ## A138686.P14413362990557630198

`∩[A045375(n+1), A138685(n+1)]`
-/

namespace A138686.P14413362990557630198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138686.P14413362990557630198

namespace A138686

/-- `∩[A045375(n+1), A138685(n+1)]` -/
def P14413362990557630198.Spec : Prop :=
  ∀ n, (P14413362990557630198.a n : ℤ) = A138686 (n + 1)

end A138686

/-! ## A138686.P5267607435928558926

`∩[A046022(n+1), A138685(n+1)]`
-/

namespace A138686.P5267607435928558926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138686.P5267607435928558926

namespace A138686

/-- `∩[A046022(n+1), A138685(n+1)]` -/
def P5267607435928558926.Spec : Prop :=
  ∀ n, (P5267607435928558926.a n : ℤ) = A138686 (n + 1)

end A138686

/-! ## A138686.P14239912777056536024

`∩[A049591(n+1), A138685(n+1)]`
-/

namespace A138686.P14239912777056536024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138686.P14239912777056536024

namespace A138686

/-- `∩[A049591(n+1), A138685(n+1)]` -/
def P14239912777056536024.Spec : Prop :=
  ∀ n, (P14239912777056536024.a n : ℤ) = A138686 (n + 1)

end A138686

/-!
# A138687: Composite n with no prime of the form 2n + p^2 for any prime p.

The programs for A138687, there is no canonical definition to state claims against.
-/

/-! ## A138687.P5246789623708071562

`filter[A138685(1+n), A005171(#)]`
-/

namespace A138687.P5246789623708071562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A138687.P5246789623708071562

/-! ## A138687.P16868125852262535682

`filter[A138685(n+1), A066247(#)]`
-/

namespace A138687.P16868125852262535682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A138687.P16868125852262535682

/-! ## A138687.P7570250330708415844

`filter[A138685(1+n), A202238(#)]`
-/

namespace A138687.P7570250330708415844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A138687.P7570250330708415844

/-! ## A138687.P5532631724757747094

`filter[A138685(n+1), A292438(#)]`
-/

namespace A138687.P5532631724757747094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A138687.P5532631724757747094

/-! ## A138687.P18347284626268620775

`filter[A138685(n+1), A323162(#)]`
-/

namespace A138687.P18347284626268620775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A138687.P18347284626268620775

/-! ## A138687.P18332491369373227319

`filter[A138685(n+1), A373977(#)]`
-/

namespace A138687.P18332491369373227319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373977 (f1 j).toNat = 1) n)

end

end A138687.P18332491369373227319

/-! ## A138687.P15220740155047442308

`filter[A155723(n+2), A373977(#)]`
-/

namespace A138687.P15220740155047442308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155723 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373977 (f1 j).toNat = 1) n)

end

end A138687.P15220740155047442308

/-! ## A138687.P2433271021283087631

`∩[A002808(n+1), A138685(n+1)]`
-/

namespace A138687.P2433271021283087631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138687.P2433271021283087631

/-! ## A138687.P6997624500578972607

`∩[A005381(n+1), A138685(n+1)]`
-/

namespace A138687.P6997624500578972607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005381 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138687.P6997624500578972607

/-! ## A138687.P1156965935016128203

`∩[A018252(n+1), A138685(n+1)]`
-/

namespace A138687.P1156965935016128203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138687.P1156965935016128203

/-!
# A138689: Numbers of the form 26+p^2 (where p is a prime).

The programs for A138689, there is no canonical definition to state claims against.
-/

/-! ## A138689.P5535154012969433180

`p?[xor(1, n)+1]²+26`
-/

namespace A138689.P5535154012969433180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 2 + 26

end

end A138689.P5535154012969433180

/-! ## A138689.P17956603144183260071

`p?[n%3+n]²+26`
-/

namespace A138689.P17956603144183260071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 3 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 2 + 26

end

end A138689.P17956603144183260071

/-! ## A138689.P4845540690889462525

`p?[ceil(2/acot(n))]²+26`
-/

namespace A138689.P4845540690889462525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 + 26

end

end A138689.P4845540690889462525

/-! ## A138689.P14661710592447976754

`p?[round(8*n/7)]²+26`
-/

namespace A138689.P14661710592447976754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 + 26

end

end A138689.P14661710592447976754

/-! ## A138689.P12773267245030995727

`Δ[A024525(n)]+26`
-/

namespace A138689.P12773267245030995727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024525 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 26

end

end A138689.P12773267245030995727

/-!
# A138690: Numbers of the form 56+p^2 (where p is a prime).

The programs for A138690, there is no canonical definition to state claims against.
-/

/-! ## A138690.P13737092195263731856

`p?[ceil(2/acot(n))]²+56`
-/

namespace A138690.P13737092195263731856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 + 56

end

end A138690.P13737092195263731856

/-! ## A138690.P16545527042148204625

`p?[round(8*n/7)]²+56`
-/

namespace A138690.P16545527042148204625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 + 56

end

end A138690.P16545527042148204625

/-! ## A138690.P18404468792828706231

`Δ[A024525(n)]+56`
-/

namespace A138690.P18404468792828706231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024525 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 56

end

end A138690.P18404468792828706231

/-! ## A138690.P2614298560182474385

`A138691(n+1)-12`
-/

namespace A138690.P2614298560182474385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138691 (n + 1) - 12

end

end A138690.P2614298560182474385

/-! ## A138690.P10370499628159573981

`A138692(n+1)-30`
-/

namespace A138690.P10370499628159573981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138692 (n + 1) - 30

end

end A138690.P10370499628159573981

/-!
# A138691: Numbers of the form 68+p^2 (where p is a prime).

The programs for A138691, the canonical program `A138691.P4883245784858706281` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138691 has offset 1).

The definition of A138691 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138691.P4883245784858706281

`A001248(1+n)+68`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A138691

/-- `A001248(1+n)+68` -/
def P4883245784858706281.Spec : Prop :=
  ∀ n, P4883245784858706281.a n = A138691 (n + 1)

theorem P4883245784858706281.correct : P4883245784858706281.Spec := by
  intro n
  simp only [A138691, Nat.add_sub_cancel]

end A138691

/-! ## A138691.P9871158860403280932

`A084920(1+n)+69`
-/

namespace A138691.P9871158860403280932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084920 (1 + n) + 69

end

end A138691.P9871158860403280932

namespace A138691

/-- `A084920(1+n)+69` -/
def P9871158860403280932.Spec : Prop :=
  ∀ n, P9871158860403280932.a n = A138691 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9871158860403280932.correct : P9871158860403280932.Spec := by
  intro n
  simp only [A138691, Nat.add_sub_cancel, A138691.P9871158860403280932.a, A138691.P4883245784858706281.a, A001248, A001248.P16278241061688229202.a, A084920, A084920.P13392903182497119137.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138691

/-! ## A138691.P9235048684881927436

`Δ[A022837(n)]²+68`
-/

namespace A138691.P9235048684881927436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022837 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 + 68

end

end A138691.P9235048684881927436

namespace A138691

/-- `Δ[A022837(n)]²+68` -/
def P9235048684881927436.Spec : Prop :=
  ∀ n, P9235048684881927436.a n = A138691 (n + 1)

end A138691

/-! ## A138691.P14376382564467183690

`A000040(n+1)²+68`
-/

namespace A138691.P14376382564467183690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) ^ 2 + 68

end

end A138691.P14376382564467183690

namespace A138691

/-- `A000040(n+1)²+68` -/
def P14376382564467183690.Spec : Prop :=
  ∀ n, P14376382564467183690.a n = A138691 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14376382564467183690.correct : P14376382564467183690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138691] [A138691.P14376382564467183690.a, A138691.P4883245784858706281.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a]

end A138691

/-! ## A138691.P4795251457335206951

`record[A063718(n+2)+68]`
-/

namespace A138691.P4795251457335206951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063718 (n + 2) + 68

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138691.P4795251457335206951

namespace A138691

/-- `record[A063718(n+2)+68]` -/
def P4795251457335206951.Spec : Prop :=
  ∀ n, P4795251457335206951.a n = A138691 (n + 1)

end A138691

/-! ## A138691.P11888959308119389168

`A069482(n)+a(n-1)` with `a(0)=72`
-/

namespace A138691.P11888959308119389168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [72] fun n a =>
  A069482 n + a (n - 1)

end

end A138691.P11888959308119389168

namespace A138691

/-- `A069482(n)+a(n-1)` -/
def P11888959308119389168.Spec : Prop :=
  ∀ n, P11888959308119389168.a n = A138691 (n + 1)

end A138691

/-! ## A138691.P3305228223426424372

`record[(A000010(n+1)+1)²+68]`
-/

namespace A138691.P3305228223426424372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) + 1) ^ 2 + 68

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A138691.P3305228223426424372

namespace A138691

/-- `record[(A000010(n+1)+1)²+68]` -/
def P3305228223426424372.Spec : Prop :=
  ∀ n, P3305228223426424372.a n = A138691 (n + 1)

end A138691

/-!
# A138692: Numbers of the form 86+p^2 (where p is a prime).

The programs for A138692, there is no canonical definition to state claims against.
-/

/-! ## A138692.P5913361580471230295

`p?[ceil(2/acot(n))]²+86`
-/

namespace A138692.P5913361580471230295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 + 86

end

end A138692.P5913361580471230295

/-! ## A138692.P13044039735566750175

`or(2, p?[round(8*n/7)]²+86)`
-/

namespace A138692.P13044039735566750175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 + 86)

end

end A138692.P13044039735566750175

/-! ## A138692.P3686393667780830606

`Δ[A024525(n)]+86`
-/

namespace A138692.P3686393667780830606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024525 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 86

end

end A138692.P3686393667780830606

/-! ## A138692.P811641718911830351

`A138691(n+1)+18`
-/

namespace A138692.P811641718911830351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138691 (n + 1) + 18

end

end A138692.P811641718911830351

/-! ## A138692.P16710471107297812213

`A138693(n+1)-24`
-/

namespace A138692.P16710471107297812213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138693 (n + 1) - 24

end

end A138692.P16710471107297812213

/-!
# A138693: Numbers of the form 110 + p^2. (where p is a prime).

The programs for A138693, the canonical program `A138693.P2674779579294356525` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138693 has offset 1).

The definition of A138693 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A138693.P2674779579294356525

`110+A001248(n+1)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A138693

/-- `110+A001248(n+1)` -/
def P2674779579294356525.Spec : Prop :=
  ∀ n, P2674779579294356525.a n = A138693 (n + 1)

theorem P2674779579294356525.correct : P2674779579294356525.Spec := by
  intro n
  simp only [A138693, Nat.add_sub_cancel]

end A138693

/-! ## A138693.P10031933841906409930

`110+A000040(n+1)²`
-/

namespace A138693.P10031933841906409930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  110 + A000040 (n + 1) ^ 2

end

end A138693.P10031933841906409930

namespace A138693

/-- `110+A000040(n+1)²` -/
def P10031933841906409930.Spec : Prop :=
  ∀ n, P10031933841906409930.a n = A138693 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10031933841906409930.correct : P10031933841906409930.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138693] [A138693.P10031933841906409930.a, A138693.P2674779579294356525.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a]

end A138693

/-! ## A138693.P2000217106567927144

`110+Δ[A022837(n)]²`
-/

namespace A138693.P2000217106567927144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022837 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  110 + (f1 (n + 1) - f1 n) ^ 2

end

end A138693.P2000217106567927144

namespace A138693

/-- `110+Δ[A022837(n)]²` -/
def P2000217106567927144.Spec : Prop :=
  ∀ n, P2000217106567927144.a n = A138693 (n + 1)

end A138693

/-! ## A138693.P16158173779654912188

`110+A079705(n+1)/3`
-/

namespace A138693.P16158173779654912188
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  110 + (A079705 (n + 1) : ℚ) / 3

end

end A138693.P16158173779654912188

namespace A138693

/-- `110+A079705(n+1)/3` -/
def P16158173779654912188.Spec : Prop :=
  ∀ n, P16158173779654912188.a n = (A138693 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16158173779654912188.correct : P16158173779654912188.Spec := by
  intro n
  simp only [A138693, Nat.add_sub_cancel, A138693.P16158173779654912188.a, A138693.P2674779579294356525.a, A001248, A001248.P16278241061688229202.a, A079705, A079705.P5346247359754052354.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138693

/-! ## A138693.P7894718698306816716

`110+(A001748(n+1)/3)²`
-/

namespace A138693.P7894718698306816716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  110 + ((A001748 (n + 1) : ℚ) / 3) ^ 2

end

end A138693.P7894718698306816716

namespace A138693

/-- `110+(A001748(n+1)/3)²` -/
def P7894718698306816716.Spec : Prop :=
  ∀ n, P7894718698306816716.a n = (A138693 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7894718698306816716.correct : P7894718698306816716.Spec := by
  intro n
  simp only [A138693, Nat.add_sub_cancel, A138693.P7894718698306816716.a, A138693.P2674779579294356525.a, A001248, A001248.P16278241061688229202.a, A001748, A001748.P16019639290970068825.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138693

/-! ## A138693.P585491387869508094

`A008578(n+2)²+110`
-/

namespace A138693.P585491387869508094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2) ^ 2 + 110

end

end A138693.P585491387869508094

namespace A138693

/-- `A008578(n+2)²+110` -/
def P585491387869508094.Spec : Prop :=
  ∀ n, P585491387869508094.a n = A138693 (n + 1)

end A138693

/-! ## A138693.P348579138808565263

`record[A014963(n+2)²+86]+24`
-/

namespace A138693.P348579138808565263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2) ^ 2 + 86

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 24

end

end A138693.P348579138808565263

namespace A138693

/-- `record[A014963(n+2)²+86]+24` -/
def P348579138808565263.Spec : Prop :=
  ∀ n, P348579138808565263.a n = A138693 (n + 1)

end A138693

/-! ## A138693.P14130017611149400671

`A138691(n+1)+42`
-/

namespace A138693.P14130017611149400671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138691 (n + 1) + 42

end

end A138693.P14130017611149400671

namespace A138693

/-- `A138691(n+1)+42` -/
def P14130017611149400671.Spec : Prop :=
  ∀ n, P14130017611149400671.a n = A138693 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14130017611149400671.correct : P14130017611149400671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138693] [A138693.P14130017611149400671.a, A138693.P2674779579294356525.a] [A001248, A001248.P16278241061688229202.a, A138691, A138691.P4883245784858706281.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A138693

/-!
# A138694: Numbers n such that the set {2*n+p^2, p any prime} contains exactly one prime.

The programs for A138694, the canonical program `A138694.P473450987914299284` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A138694 has offset 1).

The definition of A138694 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A138694.P16624382055200162327

`A173178(2+n)-3`
-/

namespace A138694.P16624382055200162327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173178 (2 + n) - 3

end

end A138694.P16624382055200162327

namespace A138694

/-- `A173178(2+n)-3` -/
def P16624382055200162327.Spec : Prop :=
  ∀ n, P16624382055200162327.a n = A138694 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16624382055200162327.correct : P16624382055200162327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138694] [A138694.P16624382055200162327.a, A138694.P473450987914299284.a] [A059325, A059325.P13883216233904633735.a, A173178, A173178.P13841244607503590073.a, A024898, A024898.P2838277204682131429.a, A007528, A007528.P3292322913023880558.f1, A007528.P3292322913023880558.a]

end A138694

/-! ## A138694.P473450987914299284

`3*A059325(n+2)-2`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A138694

/-- `3*A059325(n+2)-2` -/
def P473450987914299284.Spec : Prop :=
  ∀ n, P473450987914299284.a n = A138694 (n + 1)

theorem P473450987914299284.correct : P473450987914299284.Spec := by
  intro n
  simp only [A138694, Nat.add_sub_cancel]

end A138694

/-! ## A138694.P16989031990615302036

`(A007528(n+2)-9)/2`
-/

namespace A138694.P16989031990615302036
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007528 (n + 2) - 9 : ℚ) / 2

end

end A138694.P16989031990615302036

namespace A138694

/-- `(A007528(n+2)-9)/2` -/
def P16989031990615302036.Spec : Prop :=
  ∀ n, P16989031990615302036.a n = (A138694 (n + 1) : ℚ)

end A138694

/-! ## A138694.P1386072194822901828

`eq[n%3, A053193(n+4)]`
-/

namespace A138694.P1386072194822901828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053193 (n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A138694.P1386072194822901828

namespace A138694

/-- `eq[n%3, A053193(n+4)]` -/
def P1386072194822901828.Spec : Prop :=
  ∀ n, (P1386072194822901828.a n : ℤ) = A138694 (n + 1)

end A138694

/-! ## A138694.P14351651884964569962

`floor(A045410(n+3)/2)-4`
-/

namespace A138694.P14351651884964569962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A045410 (n + 3) : ℚ) / 2⌋ - 4

end

end A138694.P14351651884964569962

namespace A138694

/-- `floor(A045410(n+3)/2)-4` -/
def P14351651884964569962.Spec : Prop :=
  ∀ n, P14351651884964569962.a n = A138694 (n + 1)

end A138694

/-! ## A138694.P11215913024324460907

`1-3*(2-A024898(n+2))`
-/

namespace A138694.P11215913024324460907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - 3 * (2 - A024898 (n + 2))

end

end A138694.P11215913024324460907

namespace A138694

/-- `1-3*(2-A024898(n+2))` -/
def P11215913024324460907.Spec : Prop :=
  ∀ n, P11215913024324460907.a n = A138694 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11215913024324460907.correct : P11215913024324460907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A138694] [A138694.P11215913024324460907.a, A138694.P473450987914299284.a] [A024898, A024898.P2838277204682131429.a, A059325, A059325.P13883216233904633735.a, A007528, A007528.P3292322913023880558.f1, A007528.P3292322913023880558.a]

end A138694

/-! ## A138694.P17108595479062334910

`3*(A153134(n+2)-2)-2`
-/

namespace A138694.P17108595479062334910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A153134 (n + 2) - 2) - 2

end

end A138694.P17108595479062334910

namespace A138694

/-- `3*(A153134(n+2)-2)-2` -/
def P17108595479062334910.Spec : Prop :=
  ∀ n, P17108595479062334910.a n = A138694 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17108595479062334910.correct : P17108595479062334910.Spec := by
  intro n
  simp only [A138694, Nat.add_sub_cancel, A138694.P17108595479062334910.a, A138694.P473450987914299284.a, A059325, A059325.P13883216233904633735.a, A153134, A153134.P16427233179817197674.a, A024898, A024898.P2838277204682131429.a, A007528, A007528.P3292322913023880558.f1, A007528.P3292322913023880558.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A138694

/-! ## A138694.P7879653210476831314

`A023445(A173178(n+2))`
-/

namespace A138694.P7879653210476831314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (A173178 (n + 2)).toNat

end

end A138694.P7879653210476831314

namespace A138694

/-- `A023445(A173178(n+2))` -/
def P7879653210476831314.Spec : Prop :=
  ∀ n, P7879653210476831314.a n = A138694 (n + 1)

end A138694

/-! ## A138694.P14877796058696828308

`A187334(A059325(n+2))`
-/

namespace A138694.P14877796058696828308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187334 (A059325 (n + 2)).toNat

end

end A138694.P14877796058696828308

namespace A138694

/-- `A187334(A059325(n+2))` -/
def P14877796058696828308.Spec : Prop :=
  ∀ n, P14877796058696828308.a n = A138694 (n + 1)

end A138694

/-! ## A138694.P5523405057843540129

`A016777(A059325(n+2)-1)`
-/

namespace A138694.P5523405057843540129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A059325 (n + 2) - 1).toNat

end

end A138694.P5523405057843540129

namespace A138694

/-- `A016777(A059325(n+2)-1)` -/
def P5523405057843540129.Spec : Prop :=
  ∀ n, P5523405057843540129.a n = A138694 (n + 1)

end A138694

/-! ## A138694.P338586049978537880

`filter[A155722(n+1), A137893(#)]`
-/

namespace A138694.P338586049978537880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155722 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A137893 (f1 j).toNat = 1) n)

end

end A138694.P338586049978537880

namespace A138694

/-- `filter[A155722(n+1), A137893(#)]` -/
def P338586049978537880.Spec : Prop :=
  ∀ n, P338586049978537880.a n = A138694 (n + 1)

end A138694

/-! ## A138694.P886542604150838924

`filter[A155722(n+1), A141212(#)]`
-/

namespace A138694.P886542604150838924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155722 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A141212 (f1 j).toNat = 1) n)

end

end A138694.P886542604150838924

namespace A138694

/-- `filter[A155722(n+1), A141212(#)]` -/
def P886542604150838924.Spec : Prop :=
  ∀ n, P886542604150838924.a n = A138694 (n + 1)

end A138694

/-! ## A138694.P2781451860333856151

`∑[A004525(Δ[A056955(n+2)])]`
-/

namespace A138694.P2781451860333856151
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056955 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A138694.P2781451860333856151

namespace A138694

/-- `∑[A004525(Δ[A056955(n+2)])]` -/
def P2781451860333856151.Spec : Prop :=
  ∀ n, P2781451860333856151.a n = A138694 (n + 1)

end A138694

/-! ## A138694.P13078563844079567780

`∩[A155722(n+1), A016777(n)]`
-/

namespace A138694.P13078563844079567780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155722 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138694.P13078563844079567780

namespace A138694

/-- `∩[A155722(n+1), A016777(n)]` -/
def P13078563844079567780.Spec : Prop :=
  ∀ n, (P13078563844079567780.a n : ℤ) = A138694 (n + 1)

end A138694

/-! ## A138694.P12030933168294617927

`∩[A155722(n+1), A032766(n)]`
-/

namespace A138694.P12030933168294617927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155722 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138694.P12030933168294617927

namespace A138694

/-- `∩[A155722(n+1), A032766(n)]` -/
def P12030933168294617927.Spec : Prop :=
  ∀ n, (P12030933168294617927.a n : ℤ) = A138694 (n + 1)

end A138694

/-! ## A138694.P116305155826838834

`∩[A155722(n+1), A187334(n)]`
-/

namespace A138694.P116305155826838834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155722 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187334 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138694.P116305155826838834

namespace A138694

/-- `∩[A155722(n+1), A187334(n)]` -/
def P116305155826838834.Spec : Prop :=
  ∀ n, (P116305155826838834.a n : ℤ) = A138694 (n + 1)

end A138694

/-! ## A138694.P3634050964955895716

`eq[A059853(n+2), A088422(n+1)]`
-/

namespace A138694.P3634050964955895716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059853 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088422 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A138694.P3634050964955895716

namespace A138694

/-- `eq[A059853(n+2), A088422(n+1)]` -/
def P3634050964955895716.Spec : Prop :=
  ∀ n, (P3634050964955895716.a n : ℤ) = A138694 (n + 1)

end A138694

/-! ## A138694.P11284172900986455907

`∩[A026140(n+1), A155722(n+1)]`
-/

namespace A138694.P11284172900986455907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026140 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155722 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138694.P11284172900986455907

namespace A138694

/-- `∩[A026140(n+1), A155722(n+1)]` -/
def P11284172900986455907.Spec : Prop :=
  ∀ n, (P11284172900986455907.a n : ℤ) = A138694 (n + 1)

end A138694

/-! ## A138694.P15127382526448162050

`∩[A026225(n+1), A155722(n+1)]`
-/

namespace A138694.P15127382526448162050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026225 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155722 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138694.P15127382526448162050

namespace A138694

/-- `∩[A026225(n+1), A155722(n+1)]` -/
def P15127382526448162050.Spec : Prop :=
  ∀ n, (P15127382526448162050.a n : ℤ) = A138694 (n + 1)

end A138694

/-! ## A138694.P12334152081234804836

`∩[A029739(n+1), A155722(n+1)]`
-/

namespace A138694.P12334152081234804836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029739 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155722 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138694.P12334152081234804836

namespace A138694

/-- `∩[A029739(n+1), A155722(n+1)]` -/
def P12334152081234804836.Spec : Prop :=
  ∀ n, (P12334152081234804836.a n : ℤ) = A138694 (n + 1)

end A138694

/-!
# A138695: Primes p such that 24*p-1, 24*p+1 and 30*p-1, 30*p+1 are twin primes.

The programs for A138695, there is no canonical definition to state claims against.
-/

/-! ## A138695.P6585369245367317780

`∩[A138249(n+1), A138250(n+1)]`
-/

namespace A138695.P6585369245367317780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138249 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138250 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138695.P6585369245367317780

/-!
# A138696: Primes p such that 30*p-1, 30*p+1 and 36*p-1, 36*p+1 are twin primes.

The programs for A138696, there is no canonical definition to state claims against.
-/

/-! ## A138696.P13920218716447132902

`∩[A138250(n+1), A138655(n+1)]`
-/

namespace A138696.P13920218716447132902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138250 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138696.P13920218716447132902

/-!
# A138697: Primes p such that 42*p-1, 42*p+1 and 48*p-1, 48*p+1 are twin primes.

The programs for A138697, there is no canonical definition to state claims against.
-/

/-! ## A138697.P12652564229922211457

`∩[A138656(n+1), A138657(n+1)]`
-/

namespace A138697.P12652564229922211457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138656 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138657 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138697.P12652564229922211457

/-!
# A138698: Primes p such that 54*p-1, 54*p+1 and 60*p-1, 60*p+1 are twin primes.

The programs for A138698, there is no canonical definition to state claims against.
-/

/-! ## A138698.P6412233152768988508

`∩[A138658(n+1), A138659(n+1)]`
-/

namespace A138698.P6412233152768988508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138658 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138659 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A138698.P6412233152768988508

/-!
# A138699: Numbers k such that 4^k - 3^k - 2^k is prime.

The programs for A138699, there is no canonical definition to state claims against.
-/

/-! ## A138699.P476503333648568180

`A192013(A195008(2*(n+1)))+A191998(n+1)`
-/

namespace A138699.P476503333648568180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192013 (A195008 (2 * (n + 1))).toNat + A191998 (n + 1)

end

end A138699.P476503333648568180

