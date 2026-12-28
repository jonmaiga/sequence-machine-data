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
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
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
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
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
import Seq.B007.C000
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
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.window7_closers_references
import Tactics.generating_function
import Tactics.recursion_induction
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A176404: Semiprimes == -+1 (mod 8).

The programs for A176404, the canonical program `A176404.P3232961877870128627` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176404 has offset 1).

The definition of A176404 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7795 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A176404.P3232961877870128627

`A001358(eq[1, and(9, A001358(n+1)²)]+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A176404

/-- `A001358(eq[1, and(9, A001358(n+1)²)]+1)` -/
def P3232961877870128627.Spec : Prop :=
  ∀ n, P3232961877870128627.a n = A176404 (n + 1)

theorem P3232961877870128627.correct : P3232961877870128627.Spec := by
  intro n
  simp only [A176404, Nat.add_sub_cancel]

end A176404

/-! ## A176404.P14095752794145378805

`∩[8*n-a(n-1), A046315(n+1)]` with `a(0)=1`
-/

namespace A176404.P14095752794145378805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (8 * n : ℤ) - f1 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A176404.P14095752794145378805

namespace A176404

/-- `∩[8*n-a(n-1), A046315(n+1)]` -/
def P14095752794145378805.Spec : Prop :=
  ∀ n, (P14095752794145378805.a n : ℤ) = A176404 (n + 1)

end A176404

/-! ## A176404.P1941940072716390770

`filter[A199398(2*n+1), A064911(#)]`
-/

namespace A176404.P1941940072716390770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199398 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A176404.P1941940072716390770

namespace A176404

/-- `filter[A199398(2*n+1), A064911(#)]` -/
def P1941940072716390770.Spec : Prop :=
  ∀ n, P1941940072716390770.a n = A176404 (n + 1)

end A176404

/-! ## A176404.P55553029312670801

`filter[A199398(2*n+1), A353480(#)]`
-/

namespace A176404.P55553029312670801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199398 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353480 (f1 j).toNat = 1) n)

end

end A176404.P55553029312670801

namespace A176404

/-- `filter[A199398(2*n+1), A353480(#)]` -/
def P55553029312670801.Spec : Prop :=
  ∀ n, P55553029312670801.a n = A176404 (n + 1)

end A176404

/-! ## A176404.P14841532742471538181

`filter[A047522(n+1), A064911(#)]`
-/

namespace A176404.P14841532742471538181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047522 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A176404.P14841532742471538181

namespace A176404

/-- `filter[A047522(n+1), A064911(#)]` -/
def P14841532742471538181.Spec : Prop :=
  ∀ n, P14841532742471538181.a n = A176404 (n + 1)

end A176404

/-! ## A176404.P11220034872470123731

`filter[A047522(n+1), A353480(#)]`
-/

namespace A176404.P11220034872470123731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047522 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353480 (f1 j).toNat = 1) n)

end

end A176404.P11220034872470123731

namespace A176404

/-- `filter[A047522(n+1), A353480(#)]` -/
def P11220034872470123731.Spec : Prop :=
  ∀ n, P11220034872470123731.a n = A176404 (n + 1)

end A176404

/-! ## A176404.P14141870157403077619

`filter[A047522(n+2), A359828(#)]`
-/

namespace A176404.P14141870157403077619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047522 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359828 (f1 j).toNat = 1) n)

end

end A176404.P14141870157403077619

namespace A176404

/-- `filter[A047522(n+2), A359828(#)]` -/
def P14141870157403077619.Spec : Prop :=
  ∀ n, P14141870157403077619.a n = A176404 (n + 1)

end A176404

/-! ## A176404.P135636311560640887

`∩[A001358(n+1), A047522(n+1)]`
-/

namespace A176404.P135636311560640887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047522 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A176404.P135636311560640887

namespace A176404

/-- `∩[A001358(n+1), A047522(n+1)]` -/
def P135636311560640887.Spec : Prop :=
  ∀ n, (P135636311560640887.a n : ℤ) = A176404 (n + 1)

end A176404

/-! ## A176404.P3109182606089908406

`∩[A046315(n+1), A047522(n+1)]`
-/

namespace A176404.P3109182606089908406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046315 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047522 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A176404.P3109182606089908406

namespace A176404

/-- `∩[A046315(n+1), A047522(n+1)]` -/
def P3109182606089908406.Spec : Prop :=
  ∀ n, (P3109182606089908406.a n : ℤ) = A176404 (n + 1)

end A176404

/-! ## A176404.P1111043924123730688

`∩[A047522(n+1), A077135(n+1)]`
-/

namespace A176404.P1111043924123730688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047522 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077135 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A176404.P1111043924123730688

namespace A176404

/-- `∩[A047522(n+1), A077135(n+1)]` -/
def P1111043924123730688.Spec : Prop :=
  ∀ n, (P1111043924123730688.a n : ℤ) = A176404 (n + 1)

end A176404

/-! ## A176404.P16810099064609336219

`∩[A047522(n+1), A077136(n+1)]`
-/

namespace A176404.P16810099064609336219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047522 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077136 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A176404.P16810099064609336219

namespace A176404

/-- `∩[A047522(n+1), A077136(n+1)]` -/
def P16810099064609336219.Spec : Prop :=
  ∀ n, (P16810099064609336219.a n : ℤ) = A176404 (n + 1)

end A176404

/-! ## A176404.P18322905875372544132

`∩[A001358(n+1), A047467(n+1)-1]`
-/

namespace A176404.P18322905875372544132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047467 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A176404.P18322905875372544132

namespace A176404

/-- `∩[A001358(n+1), A047467(n+1)-1]` -/
def P18322905875372544132.Spec : Prop :=
  ∀ n, (P18322905875372544132.a n : ℤ) = A176404 (n + 1)

end A176404

/-! ## A176404.P9328772849199939863

`filter[A047526(n+1), A353480(#)]`
-/

namespace A176404.P9328772849199939863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047526 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353480 (f1 j).toNat = 1) n)

end

end A176404.P9328772849199939863

namespace A176404

/-- `filter[A047526(n+1), A353480(#)]` -/
def P9328772849199939863.Spec : Prop :=
  ∀ n, P9328772849199939863.a n = A176404 (n + 1)

end A176404

/-! ## A176404.P6733256591738521023

`filter[A047537(n+1), A353480(#)]`
-/

namespace A176404.P6733256591738521023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047537 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353480 (f1 j).toNat = 1) n)

end

end A176404.P6733256591738521023

namespace A176404

/-- `filter[A047537(n+1), A353480(#)]` -/
def P6733256591738521023.Spec : Prop :=
  ∀ n, P6733256591738521023.a n = A176404 (n + 1)

end A176404

/-! ## A176404.P17731955305824953874

`filter[A047591(n+1), A353480(#)]`
-/

namespace A176404.P17731955305824953874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047591 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353480 (f1 j).toNat = 1) n)

end

end A176404.P17731955305824953874

namespace A176404

/-- `filter[A047591(n+1), A353480(#)]` -/
def P17731955305824953874.Spec : Prop :=
  ∀ n, P17731955305824953874.a n = A176404 (n + 1)

end A176404

/-! ## A176404.P7880387732589413375

`filter[A047526(n+2), A359828(#)]`
-/

namespace A176404.P7880387732589413375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047526 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359828 (f1 j).toNat = 1) n)

end

end A176404.P7880387732589413375

namespace A176404

/-- `filter[A047526(n+2), A359828(#)]` -/
def P7880387732589413375.Spec : Prop :=
  ∀ n, P7880387732589413375.a n = A176404 (n + 1)

end A176404

/-! ## A176404.P17183405706812643235

`filter[A047591(n+2), A359828(#)]`
-/

namespace A176404.P17183405706812643235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047591 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359828 (f1 j).toNat = 1) n)

end

end A176404.P17183405706812643235

namespace A176404

/-- `filter[A047591(n+2), A359828(#)]` -/
def P17183405706812643235.Spec : Prop :=
  ∀ n, P17183405706812643235.a n = A176404 (n + 1)

end A176404

/-! ## A176404.P2082695233886056166

`filter[A047537(n+3), A064911(#)]`
-/

namespace A176404.P2082695233886056166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047537 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A176404.P2082695233886056166

namespace A176404

/-- `filter[A047537(n+3), A064911(#)]` -/
def P2082695233886056166.Spec : Prop :=
  ∀ n, P2082695233886056166.a n = A176404 (n + 1)

end A176404

/-! ## A176404.P2285185829420426635

`∩[A046315(n+1), A047526(n+1)]`
-/

namespace A176404.P2285185829420426635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046315 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047526 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A176404.P2285185829420426635

namespace A176404

/-- `∩[A046315(n+1), A047526(n+1)]` -/
def P2285185829420426635.Spec : Prop :=
  ∀ n, (P2285185829420426635.a n : ℤ) = A176404 (n + 1)

end A176404

/-! ## A176404.P18434588289312341806

`∩[A046315(n+1), A047537(n+1)]`
-/

namespace A176404.P18434588289312341806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046315 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A176404.P18434588289312341806

namespace A176404

/-- `∩[A046315(n+1), A047537(n+1)]` -/
def P18434588289312341806.Spec : Prop :=
  ∀ n, (P18434588289312341806.a n : ℤ) = A176404 (n + 1)

end A176404

/-!
# A176405: Fixed point of morphism 0->0100110, 1->0110110.

The programs for A176405, the canonical program `A176405.P1327228630213017556` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176405 has offset 0).

The definition of A176405 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3335 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A176405.P1327228630213017556

`and(1, A010876(A242603(1+3*n)-1))`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A176405

/-- `and(1, A010876(A242603(1+3*n)-1))` -/
def P1327228630213017556.Spec : Prop :=
  ∀ n, P1327228630213017556.a n = A176405 n

theorem P1327228630213017556.correct : P1327228630213017556.Spec := by
  intro n
  simp only [A176405]

end A176405

/-! ## A176405.P12219440126332957629

`log2(gcd(2, A277545(3*n+1)))`
-/

namespace A176405.P12219440126332957629
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 (A277545 (3 * n + 1)) : ℝ)

end

end A176405.P12219440126332957629

namespace A176405

/-- `log2(gcd(2, A277545(3*n+1)))` -/
def P12219440126332957629.Spec : Prop :=
  ∀ n, P12219440126332957629.a n = (A176405 n : ℝ)

end A176405

/-! ## A176405.P9249412598358111130

`A004177(A307913(n+1))%2`
-/

namespace A176405.P9249412598358111130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004177 (A307913 (n + 1)).toNat) 2

end

end A176405.P9249412598358111130

namespace A176405

/-- `A004177(A307913(n+1))%2` -/
def P9249412598358111130.Spec : Prop :=
  ∀ n, P9249412598358111130.a n = A176405 n

end A176405

/-! ## A176405.P6794838418905009523

`A156595(4*A037475(n))`
-/

namespace A176405.P6794838418905009523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156595 (4 * A037475 n).toNat

end

end A176405.P6794838418905009523

namespace A176405

/-- `A156595(4*A037475(n))` -/
def P6794838418905009523.Spec : Prop :=
  ∀ n, P6794838418905009523.a n = A176405 n

end A176405

/-! ## A176405.P6947742769760117914

`A159684(lcm(63, A016777(n)))`
-/

namespace A176405.P6947742769760117914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159684 (Int.lcm 63 (A016777 n))

end

end A176405.P6947742769760117914

namespace A176405

/-- `A159684(lcm(63, A016777(n)))` -/
def P6947742769760117914.Spec : Prop :=
  ∀ n, P6947742769760117914.a n = A176405 n

end A176405

/-!
# A176406: Odd semiprimes minus 2.

The programs for A176406, the canonical program `A176406.P4368198873740272747` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176406 has offset 1).

The definition of A176406 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A046315, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A176406.P4368198873740272747

`A046315(n+1)-2`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A176406

/-- `A046315(n+1)-2` -/
def P4368198873740272747.Spec : Prop :=
  ∀ n, P4368198873740272747.a n = A176406 (n + 1)

theorem P4368198873740272747.correct : P4368198873740272747.Spec := by
  intro n
  simp only [A176406, Nat.add_sub_cancel]

end A176406

/-! ## A176406.P9286249651313184158

`sqrt(A075730(n+1))-2`
-/

namespace A176406.P9286249651313184158
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A075730 (n + 1) : ℝ) - 2

end

end A176406.P9286249651313184158

namespace A176406

/-- `sqrt(A075730(n+1))-2` -/
def P9286249651313184158.Spec : Prop :=
  ∀ n, P9286249651313184158.a n = (A176406 (n + 1) : ℝ)

end A176406

/-! ## A176406.P15633008680199851571

`2*eq[2, A001222(2*n+1)]-1`
-/

namespace A176406.P15633008680199851571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A176406.P15633008680199851571

namespace A176406

/-- `2*eq[2, A001222(2*n+1)]-1` -/
def P15633008680199851571.Spec : Prop :=
  ∀ n, P15633008680199851571.a n = A176406 (n + 1)

end A176406

/-! ## A176406.P7072138014257642378

`2*eq[4, A322327(2*n+3)]+1`
-/

namespace A176406.P7072138014257642378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322327 (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A176406.P7072138014257642378

namespace A176406

/-- `2*eq[4, A322327(2*n+3)]+1` -/
def P7072138014257642378.Spec : Prop :=
  ∀ n, (P7072138014257642378.a n : ℤ) = A176406 (n + 1)

end A176406

/-! ## A176406.P5458391043096435923

`2*(eq[2, A001222(2*(n+2)+1)]+1)+1`
-/

namespace A176406.P5458391043096435923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (2 * (n + 2) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) + 1

end

end A176406.P5458391043096435923

namespace A176406

/-- `2*(eq[2, A001222(2*(n+2)+1)]+1)+1` -/
def P5458391043096435923.Spec : Prop :=
  ∀ n, (P5458391043096435923.a n : ℤ) = A176406 (n + 1)

end A176406

/-! ## A176406.P14516333361476022653

`A001358(A289182(n+1))-2`
-/

namespace A176406.P14516333361476022653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (A289182 (n + 1)).toNat - 2

end

end A176406.P14516333361476022653

namespace A176406

/-- `A001358(A289182(n+1))-2` -/
def P14516333361476022653.Spec : Prop :=
  ∀ n, P14516333361476022653.a n = A176406 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14516333361476022653.correct : P14516333361476022653.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A176406] [A176406.P14516333361476022653.a, A176406.P4368198873740272747.a] [A001358, A001358.P632087320844056370.a, A046315, A046315.P4459434404324554998.a, A289182, A289182.P3375707365268307220.f1, A289182.P3375707365268307220.f2, A289182.P3375707365268307220.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a, A072000, A072000.P3706059858088101648.a]

end A176406

/-! ## A176406.P12910892854088212535

`record[A000265(A001358(n+3))]-2`
-/

namespace A176406.P12910892854088212535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A001358 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 2

end

end A176406.P12910892854088212535

namespace A176406

/-- `record[A000265(A001358(n+3))]-2` -/
def P12910892854088212535.Spec : Prop :=
  ∀ n, P12910892854088212535.a n = A176406 (n + 1)

end A176406

/-! ## A176406.P12699260674974104910

`A037168(n+1)-A131634(n+1)`
-/

namespace A176406.P12699260674974104910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037168 (n + 1) - A131634 (n + 1)

end

end A176406.P12699260674974104910

namespace A176406

/-- `A037168(n+1)-A131634(n+1)` -/
def P12699260674974104910.Spec : Prop :=
  ∀ n, P12699260674974104910.a n = A176406 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12699260674974104910.correct : P12699260674974104910.Spec := by
  sequence_tactic Tactics.unfold_references [A176406] [A176406.P12699260674974104910.a, A176406.P4368198873740272747.a] [A037168, A037168.P225285487484933431.a, A046315, A046315.P4459434404324554998.a, A131634, A131634.P13301814298976685454.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001358, A001358.P632087320844056370.a, A100484, A100484.P9678625670825099636.a, A289182, A289182.P3375707365268307220.f1, A289182.P3375707365268307220.f2, A289182.P3375707365268307220.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a] {features := []}

end A176406

/-! ## A176406.P1456729835841167427

`A282844(n+1)-A089241(n+1)`
-/

namespace A176406.P1456729835841167427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282844 (n + 1) - A089241 (n + 1)

end

end A176406.P1456729835841167427

namespace A176406

/-- `A282844(n+1)-A089241(n+1)` -/
def P1456729835841167427.Spec : Prop :=
  ∀ n, P1456729835841167427.a n = A176406 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1456729835841167427.correct : P1456729835841167427.Spec := by
  sequence_tactic Tactics.unfold_references [A176406] [A176406.P1456729835841167427.a, A176406.P4368198873740272747.a] [A046315, A046315.P4459434404324554998.a, A089241, A089241.P14705987553220613803.a, A282844, A282844.P8395875720531729438.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001358, A001358.P632087320844056370.a, A100484, A100484.P9678625670825099636.a, A289182, A289182.P3375707365268307220.f1, A289182.P3375707365268307220.f2, A289182.P3375707365268307220.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a] {features := []}

end A176406

/-! ## A176406.P4226499131967346838

`lt[0, A353480(n+2)]`
-/

namespace A176406.P4226499131967346838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353480 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A176406.P4226499131967346838

namespace A176406

/-- `lt[0, A353480(n+2)]` -/
def P4226499131967346838.Spec : Prop :=
  ∀ n, (P4226499131967346838.a n : ℤ) = A176406 (n + 1)

end A176406

/-! ## A176406.P12686728443094427691

`eq[1, A353480(2+n)]`
-/

namespace A176406.P12686728443094427691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353480 (2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A176406.P12686728443094427691

namespace A176406

/-- `eq[1, A353480(2+n)]` -/
def P12686728443094427691.Spec : Prop :=
  ∀ n, (P12686728443094427691.a n : ℤ) = A176406 (n + 1)

end A176406

/-! ## A176406.P7941945633577654012

`eq[2, A317531(n+2)]`
-/

namespace A176406.P7941945633577654012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317531 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A176406.P7941945633577654012

namespace A176406

/-- `eq[2, A317531(n+2)]` -/
def P7941945633577654012.Spec : Prop :=
  ∀ n, (P7941945633577654012.a n : ℤ) = A176406 (n + 1)

end A176406

/-! ## A176406.P13161552697325989257

`eq[9, A079065(n+2)]`
-/

namespace A176406.P13161552697325989257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079065 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A176406.P13161552697325989257

namespace A176406

/-- `eq[9, A079065(n+2)]` -/
def P13161552697325989257.Spec : Prop :=
  ∀ n, (P13161552697325989257.a n : ℤ) = A176406 (n + 1)

end A176406

/-! ## A176406.P2309945477140525821

`eq[gcd(2, n), A001222(n+3)]+1`
-/

namespace A176406.P2309945477140525821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A176406.P2309945477140525821

namespace A176406

/-- `eq[gcd(2, n), A001222(n+3)]+1` -/
def P2309945477140525821.Spec : Prop :=
  ∀ n, (P2309945477140525821.a n : ℤ) = A176406 (n + 1)

end A176406

/-! ## A176406.P9587769482921905504

`eq[2, n%2*A001222(n+2)]`
-/

namespace A176406.P9587769482921905504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 : ℕ) : ℤ) * A001222 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A176406.P9587769482921905504

namespace A176406

/-- `eq[2, n%2*A001222(n+2)]` -/
def P9587769482921905504.Spec : Prop :=
  ∀ n, (P9587769482921905504.a n : ℤ) = A176406 (n + 1)

end A176406

/-! ## A176406.P3268790721932102187

`eq[2, A001222(lcm(2, n)-(n-2))]`
-/

namespace A176406.P3268790721932102187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ((Nat.lcm 2 n : ℤ) - ((n : ℤ) - 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A176406.P3268790721932102187

namespace A176406

/-- `eq[2, A001222(lcm(2, n)-(n-2))]` -/
def P3268790721932102187.Spec : Prop :=
  ∀ n, (P3268790721932102187.a n : ℤ) = A176406 (n + 1)

end A176406

/-! ## A176406.P11230795369655422125

`eq[2, A001222(n*and(1, n)+2)]`
-/

namespace A176406.P11230795369655422125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n * Nat.land 1 n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A176406.P11230795369655422125

namespace A176406

/-- `eq[2, A001222(n*and(1, n)+2)]` -/
def P11230795369655422125.Spec : Prop :=
  ∀ n, (P11230795369655422125.a n : ℤ) = A176406 (n + 1)

end A176406

/-! ## A176406.P8363708145815753087

`eq[2, A001222((n+2)^and(1, n))]`
-/

namespace A176406.P8363708145815753087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ((n + 2) ^ Nat.land 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A176406.P8363708145815753087

namespace A176406

/-- `eq[2, A001222((n+2)^and(1, n))]` -/
def P8363708145815753087.Spec : Prop :=
  ∀ n, (P8363708145815753087.a n : ℤ) = A176406 (n + 1)

end A176406

/-! ## A176406.P7745678333515631756

`eq[2, A001222(C(n+2, and(1, n)))]`
-/

namespace A176406.P7745678333515631756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Nat.choose (n + 2) (Nat.land 1 n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A176406.P7745678333515631756

namespace A176406

/-- `eq[2, A001222(C(n+2, and(1, n)))]` -/
def P7745678333515631756.Spec : Prop :=
  ∀ n, (P7745678333515631756.a n : ℤ) = A176406 (n + 1)

end A176406

/-! ## A176406.P11312608269255586203

`eq[1-a(n-1), A001222(n+1)]-1` with `a(0)=2`
-/

namespace A176406.P11312608269255586203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  1 - f1 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ) - 1

end

end A176406.P11312608269255586203

namespace A176406

/-- `eq[1-a(n-1), A001222(n+1)]-1` -/
def P11312608269255586203.Spec : Prop :=
  ∀ n, P11312608269255586203.a n = A176406 (n + 1)

end A176406

/-! ## A176406.P11421260331954406283

`eq[4, ∑{e}[4*(n+2), #!]]`
-/

namespace A176406.P11421260331954406283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorial (Nat.factorization (f3 n) p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A176406.P11421260331954406283

namespace A176406

/-- `eq[4, ∑{e}[4*(n+2), #!]]` -/
def P11421260331954406283.Spec : Prop :=
  ∀ n, (P11421260331954406283.a n : ℤ) = A176406 (n + 1)

end A176406

/-!
# A176407: Omit all 1's and 2's from n.

The programs for A176407, there is no canonical definition to state claims against.
-/

/-! ## A176407.P772825826388874906

`A004177(A004176(n))`
-/

namespace A176407.P772825826388874906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004177 (A004176 n).toNat

end

end A176407.P772825826388874906

/-! ## A176407.P11907629047139189586

`A047813(n)%A265000(A214950(n))`
-/

namespace A176407.P11907629047139189586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A047813 n) (A265000 (A214950 n).toNat)

end

end A176407.P11907629047139189586

/-! ## A176407.P6928423113867697866

`A274206(n+10)%A273957(A274206(n+1))`
-/

namespace A176407.P6928423113867697866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A274206 (n + 10)) (A273957 (A274206 (n + 1)).toNat)

end

end A176407.P6928423113867697866

/-! ## A176407.P11608509519480509458

`A047813(n)%A000088(A175421(n))`
-/

namespace A176407.P11608509519480509458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A047813 n) (A000088 (A175421 n).toNat)

end

end A176407.P11608509519480509458

/-!
# A176408: a(n) = (n+1)*(a(n-1) +a(n-2)) n>1, a(0)=1,a(1)=0.

The programs for A176408, the canonical program `A176408.P16716352155014917243` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176408 has offset 0).

The definition of A176408 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*(a(n-1)+a(n-2))` (program `A176408.P16716352155014917243`, by `A176408.P16716352155014917243.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A176408.P16716352155014917243

`(n+1)*(a(n-1)+a(n-2))` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A176408

/-- `(n+1)*(a(n-1)+a(n-2))` -/
def P16716352155014917243.Spec : Prop :=
  ∀ n, (P16716352155014917243.a n : ℤ) = A176408 n

theorem P16716352155014917243.correct : P16716352155014917243.Spec := by
  intro n
  simp only [A176408]

end A176408

/-! ## A176408.P578061317217372073

`3*floor(((n+2)!+1)/e)-(n+2)!`
-/

namespace A176408.P578061317217372073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ⌊(Nat.factorial (n + 2) + 1 : ℝ) / Real.exp 1⌋ - (Nat.factorial (n + 2) : ℤ)

end

end A176408.P578061317217372073

namespace A176408

/-- `3*floor(((n+2)!+1)/e)-(n+2)!` -/
def P578061317217372073.Spec : Prop :=
  ∀ n, P578061317217372073.a n = A176408 n

end A176408

/-! ## A176408.P5987130602554932630

`(a(n-1)+a(n-2))/(n+1)^(-1)` with `a(0)=1, a(1)=0`
-/

namespace A176408.P5987130602554932630
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 0] fun n a =>
  (a (n - 1) + a (n - 2)) / (n + 1 : ℚ) ^ (-1 : ℤ)

end

end A176408.P5987130602554932630

namespace A176408

/-- `(a(n-1)+a(n-2))/(n+1)^(-1)` -/
def P5987130602554932630.Spec : Prop :=
  ∀ n, P5987130602554932630.a n = (A176408 n : ℚ)

end A176408

/-! ## A176408.P2698434489083808184

`(n+1)*(3*round((n+2)*n!/e)-(n+2)*n!)`
-/

namespace A176408.P2698434489083808184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (3 * SequenceMachineLib.roundAway (((n + 2) * Nat.factorial n : ℝ) / Real.exp 1) - ((n + 2) * Nat.factorial n : ℤ))

end

end A176408.P2698434489083808184

namespace A176408

/-- `(n+1)*(3*round((n+2)*n!/e)-(n+2)*n!)` -/
def P2698434489083808184.Spec : Prop :=
  ∀ n, P2698434489083808184.a n = A176408 n

end A176408

/-! ## A176408.P2634677331188800432

`xor(1, A161130(n+1))`
-/

namespace A176408.P2634677331188800432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161130 (n + 1))

end

end A176408.P2634677331188800432

namespace A176408

/-- `xor(1, A161130(n+1))` -/
def P2634677331188800432.Spec : Prop :=
  ∀ n, P2634677331188800432.a n = A176408 n

end A176408

/-! ## A176408.P17341686044420227334

`(1+n)*A316666(n)`
-/

namespace A176408.P17341686044420227334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A316666 n

end

end A176408.P17341686044420227334

namespace A176408

/-- `(1+n)*A316666(n)` -/
def P17341686044420227334.Spec : Prop :=
  ∀ n, P17341686044420227334.a n = A176408 n

end A176408

/-! ## A176408.P17426560882489812262

`A316666(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A176408.P17426560882489812262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A316666 (n + 1) - a (n - 1)

end

end A176408.P17426560882489812262

namespace A176408

/-- `A316666(n+1)-a(n-1)` -/
def P17426560882489812262.Spec : Prop :=
  ∀ n, P17426560882489812262.a n = A176408 n

end A176408

/-! ## A176408.P1981512864319224296

`(a(n-1)-ceil(-a(n-2)))*A131732(2*n)` with `a(0)=1, a(1)=0`

`ceil` is left out, it is the identity on integers.
-/

namespace A176408.P1981512864319224296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  (a (n - 1) - (-a (n - 2))) * A131732 (2 * n)

end

end A176408.P1981512864319224296

namespace A176408

/-- `(a(n-1)-ceil(-a(n-2)))*A131732(2*n)` -/
def P1981512864319224296.Spec : Prop :=
  ∀ n, P1981512864319224296.a n = A176408 n

end A176408

/-! ## A176408.P2702000765682266566

`A000166(n+2)-A055596(n+2)`
-/

namespace A176408.P2702000765682266566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000166 (n + 2) - A055596 (n + 2)

end

end A176408.P2702000765682266566

namespace A176408

/-- `A000166(n+2)-A055596(n+2)` -/
def P2702000765682266566.Spec : Prop :=
  ∀ n, P2702000765682266566.a n = A176408 n

end A176408

/-! ## A176408.P14659756177500070827

`A000240(n+1)+A161130(n+1)-A000166(n+1)`
-/

namespace A176408.P14659756177500070827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000240 (n + 1) + (A161130 (n + 1) - A000166 (n + 1))

end

end A176408.P14659756177500070827

namespace A176408

/-- `A000240(n+1)+A161130(n+1)-A000166(n+1)` -/
def P14659756177500070827.Spec : Prop :=
  ∀ n, P14659756177500070827.a n = A176408 n

end A176408

/-!
# A176409: Multiples of 3 or 7.

The programs for A176409, the canonical program `A176409.P11255286247257360719` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176409 has offset 1).

The definition of A176409 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A176409.P16141352673598992910

`ogf((3x+3x^2+x^3+2x^4+3x^5+2x^6+x^7+3x^8+3x^9)/(1-x-x^9+x^10))`
-/

namespace A176409.P16141352673598992910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 3, 1, 2, 3, 2, 1, 3, 3] [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] n

end

end A176409.P16141352673598992910

namespace A176409

/-- `ogf((3x+3x^2+x^3+2x^4+3x^5+2x^6+x^7+3x^8+3x^9)/(1-x-x^9+x^10))` -/
def P16141352673598992910.Spec : Prop :=
  ∀ n, P16141352673598992910.a n = A176409 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16141352673598992910.correct : P16141352673598992910.Spec := by
  sequence_tactic Tactics.generating_function [A176409] [A176409.P16141352673598992910.a, A176409.P11255286247257360719.a] [] {numerator := [0, 3, 3, 1, 2, 3, 2, 1, 3, 3], denominator := [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1], expansion := "program", seeds := 10, shifts := [1, 9, 10], features := []}

end A176409

/-! ## A176409.P11255286247257360719

`a(n-1)+a(n-9)-a(n-10)` with `a(0)=0, a(1)=3, a(2)=6, a(3)=7, a(4)=9, a(5)=12, a(6)=14, a(7)=15, a(8)=18, a(9)=21`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A176409

/-- `a(n-1)+a(n-9)-a(n-10)` -/
def P11255286247257360719.Spec : Prop :=
  ∀ n, P11255286247257360719.a n = A176409 (n + 1)

theorem P11255286247257360719.correct : P11255286247257360719.Spec := by
  intro n
  simp only [A176409, Nat.add_sub_cancel]

end A176409

/-! ## A176409.P869351889932351814

`∪[3*n, 7*n]`
-/

namespace A176409.P869351889932351814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = x) n

end

end A176409.P869351889932351814

namespace A176409

/-- `∪[3*n, 7*n]` -/
def P869351889932351814.Spec : Prop :=
  ∀ n, (P869351889932351814.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P13327667535135756136

`lt[lcm(21, n), 7*(n+1)]`
-/

namespace A176409.P13327667535135756136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 21 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A176409.P13327667535135756136

namespace A176409

/-- `lt[lcm(21, n), 7*(n+1)]` -/
def P13327667535135756136.Spec : Prop :=
  ∀ n, (P13327667535135756136.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P6605054157415716192

`record[(n+1)%(gcd(63, n+1)+n)]`
-/

namespace A176409.P6605054157415716192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % (Nat.gcd 63 (n + 1) + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A176409.P6605054157415716192

namespace A176409

/-- `record[(n+1)%(gcd(63, n+1)+n)]` -/
def P6605054157415716192.Spec : Prop :=
  ∀ n, (P6605054157415716192.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P11117766508995329945

`comp[A160545(n+1)]`
-/

namespace A176409.P11117766508995329945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160545 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A176409.P11117766508995329945

namespace A176409

/-- `comp[A160545(n+1)]` -/
def P11117766508995329945.Spec : Prop :=
  ∀ n, (P11117766508995329945.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P8316999370807760955

`eq[0, n*A322829(n)]`
-/

namespace A176409.P8316999370807760955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A322829 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A176409.P8316999370807760955

namespace A176409

/-- `eq[0, n*A322829(n)]` -/
def P8316999370807760955.Spec : Prop :=
  ∀ n, (P8316999370807760955.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P3566727668065264436

`lt[A106608(n)+n%3, n+1]`
-/

namespace A176409.P3566727668065264436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106608 n + ((n % 3 : ℕ) : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A176409.P3566727668065264436

namespace A176409

/-- `lt[A106608(n)+n%3, n+1]` -/
def P3566727668065264436.Spec : Prop :=
  ∀ n, (P3566727668065264436.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P13788420349914686994

`eq[A132681(n), A322829(n)]`
-/

namespace A176409.P13788420349914686994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132681 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322829 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A176409.P13788420349914686994

namespace A176409

/-- `eq[A132681(n), A322829(n)]` -/
def P13788420349914686994.Spec : Prop :=
  ∀ n, (P13788420349914686994.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P861710886380861984

`eq[A132710(n), A322829(n)]`
-/

namespace A176409.P861710886380861984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132710 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322829 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A176409.P861710886380861984

namespace A176409

/-- `eq[A132710(n), A322829(n)]` -/
def P861710886380861984.Spec : Prop :=
  ∀ n, (P861710886380861984.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P13115395135415049353

`eq[A159075(n), A322829(n)]`
-/

namespace A176409.P13115395135415049353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159075 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322829 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A176409.P13115395135415049353

namespace A176409

/-- `eq[A159075(n), A322829(n)]` -/
def P13115395135415049353.Spec : Prop :=
  ∀ n, (P13115395135415049353.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P10325253664798947538

`eq[A185012(n), A322829(n)]`
-/

namespace A176409.P10325253664798947538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185012 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322829 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A176409.P10325253664798947538

namespace A176409

/-- `eq[A185012(n), A322829(n)]` -/
def P10325253664798947538.Spec : Prop :=
  ∀ n, (P10325253664798947538.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P17371523454021165645

`eq[A295819(n), A322829(n)]`
-/

namespace A176409.P17371523454021165645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295819 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322829 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A176409.P17371523454021165645

namespace A176409

/-- `eq[A295819(n), A322829(n)]` -/
def P17371523454021165645.Spec : Prop :=
  ∀ n, (P17371523454021165645.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P8330686700791424580

`eq[A181405(n+1), A322829(n)]`
-/

namespace A176409.P8330686700791424580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181405 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322829 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A176409.P8330686700791424580

namespace A176409

/-- `eq[A181405(n+1), A322829(n)]` -/
def P8330686700791424580.Spec : Prop :=
  ∀ n, (P8330686700791424580.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P3785470161186863872

`eq[A033580(n-A322829(n)), A033580(n)]`
-/

namespace A176409.P3785470161186863872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033580 ((n : ℤ) - A322829 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033580 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A176409.P3785470161186863872

namespace A176409

/-- `eq[A033580(n-A322829(n)), A033580(n)]` -/
def P3785470161186863872.Spec : Prop :=
  ∀ n, (P3785470161186863872.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P515299975280902263

`eq[A285982(n)-A322829(n), A285982(n)]`
-/

namespace A176409.P515299975280902263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285982 n - A322829 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285982 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A176409.P515299975280902263

namespace A176409

/-- `eq[A285982(n)-A322829(n), A285982(n)]` -/
def P515299975280902263.Spec : Prop :=
  ∀ n, (P515299975280902263.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P18329330948828400665

`lt[A020639(20*(n+1)+1), 9]`
-/

namespace A176409.P18329330948828400665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (20 * (n + 1) + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A176409.P18329330948828400665

namespace A176409

/-- `lt[A020639(20*(n+1)+1), 9]` -/
def P18329330948828400665.Spec : Prop :=
  ∀ n, (P18329330948828400665.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P17232084034159038169

`eq[A070532(2*n)*A239286(n+1), A070532(2*n)]`
-/

namespace A176409.P17232084034159038169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070532 (2 * n) * A239286 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070532 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A176409.P17232084034159038169

namespace A176409

/-- `eq[A070532(2*n)*A239286(n+1), A070532(2*n)]` -/
def P17232084034159038169.Spec : Prop :=
  ∀ n, (P17232084034159038169.a n : ℤ) = A176409 (n + 1)

end A176409

/-! ## A176409.P15649435527358008735

`lt[A087508(A109048(n)), n+1]`
-/

namespace A176409.P15649435527358008735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087508 (A109048 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A176409.P15649435527358008735

namespace A176409

/-- `lt[A087508(A109048(n)), n+1]` -/
def P15649435527358008735.Spec : Prop :=
  ∀ n, (P15649435527358008735.a n : ℤ) = A176409 (n + 1)

end A176409

/-!
# A176410: A symmetrical triangle of adjusted polynomial coefficients based on Hermite orthogonal polynomials.

The programs for A176410, there is no canonical definition to state claims against.
-/

/-! ## A176410.P10328173593106029044

`A008833(2*n+1)-A258069(A083961(n+1))`
-/

namespace A176410.P10328173593106029044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (2 * n + 1) - A258069 (A083961 (n + 1)).toNat

end

end A176410.P10328173593106029044

/-!
# A176411: A symmetrical triangle of leading ones adjusted polynomial coefficients based on Hermite orthogonal polynomials: t(n,m)=CoefficientList[HermiteH[n, x], x][[m + 1]] + Reverse[CoefficientList[ HermiteH[n, x], x]][[m + 1]] - (CoefficientList[HermiteH[n, x], x][[1]] + Reverse[CoefficientList[HermiteH[n, x], x]][[1]]) + 1.

The programs for A176411, there is no canonical definition to state claims against.
-/

/-! ## A176411.P4952449511513942434

`or(1, A176064(n)-1)`
-/

namespace A176411.P4952449511513942434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A176064 n - 1)

end

end A176411.P4952449511513942434

/-! ## A176411.P15564918150641350679

`-or(-A176064(n), A054977(n))`
-/

namespace A176411.P15564918150641350679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor (-A176064 n) (A054977 n)

end

end A176411.P15564918150641350679

/-! ## A176411.P9459183687427607253

`-or(-A176064(n), A057427(n))`
-/

namespace A176411.P9459183687427607253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor (-A176064 n) (A057427 n)

end

end A176411.P9459183687427607253

/-! ## A176411.P6334258174297398525

`-or(-A176064(n), A157928(n))`
-/

namespace A176411.P6334258174297398525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor (-A176064 n) (A157928 n)

end

end A176411.P6334258174297398525

/-! ## A176411.P17125297297169059113

`-or(-A176064(n), A176040(n+1))`
-/

namespace A176411.P17125297297169059113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor (-A176064 n) (A176040 (n + 1))

end

end A176411.P17125297297169059113

/-! ## A176411.P860084044039499925

`A176064(n)+A057428(A004197(n))`
-/

namespace A176411.P860084044039499925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176064 n + A057428 (A004197 n).toNat

end

end A176411.P860084044039499925

/-! ## A176411.P8693043471982997457

`A176064(n)-A001221(A103444(n))`
-/

namespace A176411.P8693043471982997457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176064 n - A001221 (A103444 n).toNat

end

end A176411.P8693043471982997457

/-! ## A176411.P11148657112182552016

`A176064(n)-A001221(A152714(n))`
-/

namespace A176411.P11148657112182552016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176064 n - A001221 (A152714 n).toNat

end

end A176411.P11148657112182552016

/-! ## A176411.P1852228977945313107

`A176064(n)-A157928(A007318(n))`
-/

namespace A176411.P1852228977945313107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176064 n - A157928 (A007318 n).toNat

end

end A176411.P1852228977945313107

/-!
# A176412: Concatenation of prime Lucas numbers written in base 2.

The programs for A176412, there is no canonical definition to state claims against.
-/

/-! ## A176412.P8702719820926964427

`A181183(A167335(n+1)+2*n)`
-/

namespace A176412.P8702719820926964427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181183 (A167335 (n + 1) + (2 * n : ℤ)).toNat

end

end A176412.P8702719820926964427

/-! ## A176412.P7635579879363116154

`A285274(lcm(A018252(2*(n+1)), A360913(n+2)))`
-/

namespace A176412.P7635579879363116154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285274 (Int.lcm (A018252 (2 * (n + 1))) (A360913 (n + 2)))

end

end A176412.P7635579879363116154

/-! ## A176412.P2524203765564450363

`A011655(or(A063643(n+1), A203564(n+1)))`
-/

namespace A176412.P2524203765564450363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 (Int.lor (A063643 (n + 1)) (A203564 (n + 1))).toNat

end

end A176412.P2524203765564450363

/-! ## A176412.P15709255901442114588

`A294934(A344607(n)+A208815(n+1))`
-/

namespace A176412.P15709255901442114588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294934 (A344607 n + A208815 (n + 1)).toNat

end

end A176412.P15709255901442114588

/-! ## A176412.P10353803962517014960

`A120530(A076671(n+1))`
-/

namespace A176412.P10353803962517014960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120530 (A076671 (n + 1)).toNat

end

end A176412.P10353803962517014960

/-!
# A176413: a(n) = 19*3^n.

The programs for A176413, the canonical program `A176413.P13743259955619831512` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176413 has offset 0).

The definition of A176413 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `19*3^n` (program `A176413.P13743259955619831512`, by `A176413.P13743259955619831512.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A176413.P13743259955619831512

`19*3^n`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A176413

/-- `19*3^n` -/
def P13743259955619831512.Spec : Prop :=
  ∀ n, (P13743259955619831512.a n : ℤ) = A176413 n

theorem P13743259955619831512.correct : P13743259955619831512.Spec := by
  intro n
  simp only [A176413]

end A176413

/-!
# A176414: Expansion of (7+8*x)/(1+2*x).

The programs for A176414, the canonical program `A176414.P14934985114699426891` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176414 has offset 0).

The definition of A176414 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((7+8x)/(1+2x))` (program `A176414.P14934985114699426891`, by `A176414.P14934985114699426891.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A176414.P14934985114699426891

`ogf((7+8x)/(1+2x))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A176414

/-- `ogf((7+8x)/(1+2x))` -/
def P14934985114699426891.Spec : Prop :=
  ∀ n, P14934985114699426891.a n = A176414 n

theorem P14934985114699426891.correct : P14934985114699426891.Spec := by
  intro n
  simp only [A176414]

end A176414

/-! ## A176414.P2503596544712150034

`4*a(n-2)` with `a(0)=7, a(1)=-6, a(2)=12`
-/

namespace A176414.P2503596544712150034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, -6, 12] fun n a =>
  4 * a (n - 2)

end

end A176414.P2503596544712150034

namespace A176414

/-- `4*a(n-2)` -/
def P2503596544712150034.Spec : Prop :=
  ∀ n, P2503596544712150034.a n = A176414 n

/-- Found by the tactic `generating_function`. -/
theorem P2503596544712150034.correct : P2503596544712150034.Spec := by
  sequence_tactic Tactics.generating_function [A176414] [A176414.P2503596544712150034.a, A176414.P14934985114699426891.a] [] {numerator := [7, 8], denominator := [1, 2], expansion := "canonical", seeds := 3, shifts := [2], features := []}

end A176414

/-! ## A176414.P14736246885047298624

`a(n-1)/(1/2-1)` with `a(0)=7, a(1)=-6`
-/

namespace A176414.P14736246885047298624
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [7, -6] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2 - 1)

end

end A176414.P14736246885047298624

namespace A176414

/-- `a(n-1)/(1/2-1)` -/
def P14736246885047298624.Spec : Prop :=
  ∀ n, P14736246885047298624.a n = (A176414 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14736246885047298624.correct : P14736246885047298624.Spec := by
  sequence_tactic Tactics.generating_function [A176414] [A176414.P14736246885047298624.a, A176414.P14934985114699426891.a] [] {numerator := [7, 8], denominator := [1, 2], expansion := "canonical", seeds := 2, shifts := [1], features := []}

end A176414

/-! ## A176414.P667478308500213307

`Δ[A157532(n+1)*A268741(n)]`
-/

namespace A176414.P667478308500213307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157532 (n + 1) * A268741 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A176414.P667478308500213307

namespace A176414

/-- `Δ[A157532(n+1)*A268741(n)]` -/
def P667478308500213307.Spec : Prop :=
  ∀ n, P667478308500213307.a n = A176414 n

end A176414

/-! ## A176414.P5899860957776130681

`A000203(A014973(3*(n+1))+1)*(-2)^n`
-/

namespace A176414.P5899860957776130681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A014973 (3 * (n + 1)) + 1).toNat * (-2) ^ n

end

end A176414.P5899860957776130681

namespace A176414

/-- `A000203(A014973(3*(n+1))+1)*(-2)^n` -/
def P5899860957776130681.Spec : Prop :=
  ∀ n, P5899860957776130681.a n = A176414 n

end A176414

/-! ## A176414.P4873305734299161236

`∑{#}[n, (-1)^(n-#)*C(n, #)*A176415(#)]`
-/

namespace A176414.P4873305734299161236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A176415 k : ℚ)

end

end A176414.P4873305734299161236

namespace A176414

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A176415(#)]` -/
def P4873305734299161236.Spec : Prop :=
  ∀ n, P4873305734299161236.a n = (A176414 n : ℚ)

end A176414

/-! ## A176414.P11141071873341380759

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A047521(#+1)]`
-/

namespace A176414.P11141071873341380759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 1) k : ℚ) * (A047521 (k + 1) : ℚ)

end

end A176414.P11141071873341380759

namespace A176414

/-- `∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A047521(#+1)]` -/
def P11141071873341380759.Spec : Prop :=
  ∀ n, P11141071873341380759.a n = (A176414 n : ℚ)

end A176414

/-!
# A176415: Periodic sequence: repeat (7,1).

The programs for A176415, the canonical program `A176415.P18143454064393950636` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176415 has offset 0).

The definition of A176415 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A176415.P18143454064393950636

`a(n-2)` with `a(0)=7, a(1)=1`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A176415

/-- `a(n-2)` -/
def P18143454064393950636.Spec : Prop :=
  ∀ n, (P18143454064393950636.a n : ℤ) = A176415 n

theorem P18143454064393950636.correct : P18143454064393950636.Spec := by
  intro n
  simp only [A176415]

end A176415

/-!
# A176416: Fixed point of morphism 0->0PPMM00, P->0PPMM0P, M=0PPMM0M (where P=+1, M=-1).

The programs for A176416, there is no canonical definition to state claims against.
-/

/-! ## A176416.P3829159786892804969

`A321764(A321742(n+1)+A165959(n+1))`
-/

namespace A176416.P3829159786892804969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321764 (A321742 (n + 1) + A165959 (n + 1)).toNat

end

end A176416.P3829159786892804969

/-!
# A176417: Triangle read by rows: T(n,k) = A022166(n,k)*n!/binomial(n,k) + 1 - n!.

The programs for A176417, the canonical program `A176417.P11430071820476956621` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176417 has offset 0).

The definition of A176417 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022166, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A176417.P11430071820476956621

`A022166(C(row(n)+1, 2)+col(n))*row(n)!/C(row(n), col(n))+1-row(n)!`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A176417

/-- `A022166(C(row(n)+1, 2)+col(n))*row(n)!/C(row(n), col(n))+1-row(n)!` -/
def P11430071820476956621.Spec : Prop :=
  ∀ n, P11430071820476956621.a n = (A176417 n : ℚ)

end A176417

/-! ## A176417.P10452754851796914852

`A004195(A176305(n))`
-/

namespace A176417.P10452754851796914852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004195 (A176305 n).toNat

end

end A176417.P10452754851796914852

namespace A176417

/-- `A004195(A176305(n))` -/
def P10452754851796914852.Spec : Prop :=
  ∀ n, P10452754851796914852.a n = A176417 n

end A176417

/-! ## A176417.P2783733939047257155

`A137451(A173887(n))`
-/

namespace A176417.P2783733939047257155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137451 (A173887 n).toNat

end

end A176417.P2783733939047257155

namespace A176417

/-- `A137451(A173887(n))` -/
def P2783733939047257155.Spec : Prop :=
  ∀ n, P2783733939047257155.a n = A176417 n

end A176417

/-! ## A176417.P8349477235931905837

`A187041(A129276(n))`
-/

namespace A176417.P8349477235931905837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187041 (A129276 n).toNat

end

end A176417.P8349477235931905837

namespace A176417

/-- `A187041(A129276(n))` -/
def P8349477235931905837.Spec : Prop :=
  ∀ n, P8349477235931905837.a n = A176417 n

end A176417

/-! ## A176417.P5172744808737988131

`A169730(A154334(n))`
-/

namespace A176417.P5172744808737988131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169730 (A154334 n).toNat

end

end A176417.P5172744808737988131

namespace A176417

/-- `A169730(A154334(n))` -/
def P5172744808737988131.Spec : Prop :=
  ∀ n, P5172744808737988131.a n = A176417 n

end A176417

/-!
# A176418: Triangle read by rows: T(n,k) = A022167(n,k)*n!/binomial(n,k) + 1 - n!.

The programs for A176418, the canonical program `A176418.P889500423786325029` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176418 has offset 0).

The definition of A176418 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022167, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A176418.P889500423786325029

`A022167(C(row(n)+1, 2)+col(n))*row(n)!/C(row(n), col(n))+1-row(n)!`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A176418

/-- `A022167(C(row(n)+1, 2)+col(n))*row(n)!/C(row(n), col(n))+1-row(n)!` -/
def P889500423786325029.Spec : Prop :=
  ∀ n, P889500423786325029.a n = (A176418 n : ℚ)

end A176418

/-! ## A176418.P17595714570787821576

`A018572(A126770(n))`
-/

namespace A176418.P17595714570787821576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018572 (A126770 n).toNat

end

end A176418.P17595714570787821576

namespace A176418

/-- `A018572(A126770(n))` -/
def P17595714570787821576.Spec : Prop :=
  ∀ n, P17595714570787821576.a n = A176418 n

end A176418

/-! ## A176418.P8875418570942697564

`A115649(A223256(n))`
-/

namespace A176418.P8875418570942697564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115649 (A223256 n).toNat

end

end A176418.P8875418570942697564

namespace A176418

/-- `A115649(A223256(n))` -/
def P8875418570942697564.Spec : Prop :=
  ∀ n, P8875418570942697564.a n = A176418 n

end A176418

/-! ## A176418.P13711102064204403992

`A260124(A176417(n))`
-/

namespace A176418.P13711102064204403992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260124 (A176417 n).toNat

end

end A176418.P13711102064204403992

namespace A176418

/-- `A260124(A176417(n))` -/
def P13711102064204403992.Spec : Prop :=
  ∀ n, P13711102064204403992.a n = A176418 n

end A176418

/-! ## A176418.P16477464906516552226

`A002637(A141690(n)²)`
-/

namespace A176418.P16477464906516552226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002637 (A141690 n ^ 2).toNat

end

end A176418.P16477464906516552226

namespace A176418

/-- `A002637(A141690(n)²)` -/
def P16477464906516552226.Spec : Prop :=
  ∀ n, P16477464906516552226.a n = A176418 n

end A176418

/-!
# A176419: Triangle read by rows: T(n,k) = A022168(n,k)*n!/binomial(n,k) + 1 - n!.

The programs for A176419, the canonical program `A176419.P3511921243866583683` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176419 has offset 0).

The definition of A176419 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022168, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A176419.P3511921243866583683

`A022168(C(row(n)+1, 2)+col(n))*row(n)!/C(row(n), col(n))+1-row(n)!`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A176419

/-- `A022168(C(row(n)+1, 2)+col(n))*row(n)!/C(row(n), col(n))+1-row(n)!` -/
def P3511921243866583683.Spec : Prop :=
  ∀ n, P3511921243866583683.a n = (A176419 n : ℚ)

end A176419

/-! ## A176419.P9769910549859555537

`A025789(2^A144463(n))`
-/

namespace A176419.P9769910549859555537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025789 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A144463 n : ℤ))).toNat

end

end A176419.P9769910549859555537

namespace A176419

/-- `A025789(2^A144463(n))` -/
def P9769910549859555537.Spec : Prop :=
  ∀ n, P9769910549859555537.a n = A176419 n

end A176419

/-! ## A176419.P11587363628623184910

`A110662(A346471(A000005(A239562(n+1))))`
-/

namespace A176419.P11587363628623184910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110662 (A346471 (A000005 (A239562 (n + 1)).toNat).toNat).toNat

end

end A176419.P11587363628623184910

namespace A176419

/-- `A110662(A346471(A000005(A239562(n+1))))` -/
def P11587363628623184910.Spec : Prop :=
  ∀ n, P11587363628623184910.a n = A176419 n

end A176419

/-! ## A176419.P10986013221616571933

`A001399(A008314(A001399(A286030(A000041(n)))))`
-/

namespace A176419.P10986013221616571933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 (A008314 (A001399 (A286030 (A000041 n).toNat).toNat).toNat).toNat

end

end A176419.P10986013221616571933

namespace A176419

/-- `A001399(A008314(A001399(A286030(A000041(n)))))` -/
def P10986013221616571933.Spec : Prop :=
  ∀ n, P10986013221616571933.a n = A176419 n

end A176419

/-!
# A176420: Triangle read by rows: T(n,k) = 1 + (q-binomial coefficient [n,k] for q=2) - binomial(n,k).

The programs for A176420, the canonical program `A176420.P62547217277426983` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176420 has offset 0).

The definition of A176420 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022166, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A176420.P62547217277426983

`A022166(C(row(n)+1, 2)+col(n))-A007318(C(row(n)+1, 2)+col(n))+1`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A176420

/-- `A022166(C(row(n)+1, 2)+col(n))-A007318(C(row(n)+1, 2)+col(n))+1` -/
def P62547217277426983.Spec : Prop :=
  ∀ n, P62547217277426983.a n = A176420 n

theorem P62547217277426983.correct : P62547217277426983.Spec := by
  intro n
  simp only [A176420]

end A176420

/-! ## A176420.P13136675460746207627

`A022166(n)-C(row(n), col(n))+1`
-/

namespace A176420.P13136675460746207627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n - (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) + 1

end

end A176420.P13136675460746207627

namespace A176420

/-- `A022166(n)-C(row(n), col(n))+1` -/
def P13136675460746207627.Spec : Prop :=
  ∀ n, P13136675460746207627.a n = A176420 n

end A176420

/-! ## A176420.P16704905755318038212

`A022166(n)-A014473(n)`
-/

namespace A176420.P16704905755318038212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n - A014473 n

end

end A176420.P16704905755318038212

namespace A176420

/-- `A022166(n)-A014473(n)` -/
def P16704905755318038212.Spec : Prop :=
  ∀ n, P16704905755318038212.a n = A176420 n

end A176420

/-! ## A176420.P12823779239827260497

`A022166(n)+1-A007318(n)`
-/

namespace A176420.P12823779239827260497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n + (1 - A007318 n)

end

end A176420.P12823779239827260497

namespace A176420

/-- `A022166(n)+1-A007318(n)` -/
def P12823779239827260497.Spec : Prop :=
  ∀ n, P12823779239827260497.a n = A176420 n

end A176420

/-! ## A176420.P16784899253979231287

`A022166(n)+1-abs(A117440(n))`
-/

namespace A176420.P16784899253979231287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n + (1 - |A117440 n|)

end

end A176420.P16784899253979231287

namespace A176420

/-- `A022166(n)+1-abs(A117440(n))` -/
def P16784899253979231287.Spec : Prop :=
  ∀ n, P16784899253979231287.a n = A176420 n

end A176420

/-! ## A176420.P4659247657440080569

`A022166(n)+1-abs(A130595(n))`
-/

namespace A176420.P4659247657440080569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n + (1 - |A130595 n|)

end

end A176420.P4659247657440080569

namespace A176420

/-- `A022166(n)+1-abs(A130595(n))` -/
def P4659247657440080569.Spec : Prop :=
  ∀ n, P4659247657440080569.a n = A176420 n

end A176420

/-! ## A176420.P7255450600884123403

`A022166(n)+1-sqrt(A008459(n))`
-/

namespace A176420.P7255450600884123403
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A022166 n : ℝ) + (1 - Real.sqrt (A008459 n : ℝ))

end

end A176420.P7255450600884123403

namespace A176420

/-- `A022166(n)+1-sqrt(A008459(n))` -/
def P7255450600884123403.Spec : Prop :=
  ∀ n, P7255450600884123403.a n = (A176420 n : ℝ)

end A176420

/-! ## A176420.P590590959142409931

`A022166(n)+1-Δ[A102363(n)]`
-/

namespace A176420.P590590959142409931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n + (1 - (f1 (n + 1) - f1 n))

end

end A176420.P590590959142409931

namespace A176420

/-- `A022166(n)+1-Δ[A102363(n)]` -/
def P590590959142409931.Spec : Prop :=
  ∀ n, P590590959142409931.a n = A176420 n

end A176420

/-! ## A176420.P4924314125772496888

`A022166(n)+1-A028326(n)/2`
-/

namespace A176420.P4924314125772496888
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022166 n : ℚ) + (1 - (A028326 n : ℚ) / 2)

end

end A176420.P4924314125772496888

namespace A176420

/-- `A022166(n)+1-A028326(n)/2` -/
def P4924314125772496888.Spec : Prop :=
  ∀ n, P4924314125772496888.a n = (A176420 n : ℚ)

end A176420

/-! ## A176420.P4787583262700349672

`a(A008683(n)²)-(A007318(n)-A022166(n))` with `a(0)=1, a(1)=1`
-/

namespace A176420.P4787583262700349672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (A008683 n ^ 2).toNat - (A007318 n - A022166 n)

end

end A176420.P4787583262700349672

namespace A176420

/-- `a(A008683(n)²)-(A007318(n)-A022166(n))` -/
def P4787583262700349672.Spec : Prop :=
  ∀ n, P4787583262700349672.a n = A176420 n

end A176420

/-! ## A176420.P11277098545873285194

`A157638(n)%(A022166(n)+1)`
-/

namespace A176420.P11277098545873285194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157638 n) (A022166 n + 1)

end

end A176420.P11277098545873285194

namespace A176420

/-- `A157638(n)%(A022166(n)+1)` -/
def P11277098545873285194.Spec : Prop :=
  ∀ n, P11277098545873285194.a n = A176420 n

end A176420

/-! ## A176420.P17568755572674292789

`ceil(sqrt(A174918(n)))`
-/

namespace A176420.P17568755572674292789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A174918 n : ℝ)⌉

end

end A176420.P17568755572674292789

namespace A176420

/-- `ceil(sqrt(A174918(n)))` -/
def P17568755572674292789.Spec : Prop :=
  ∀ n, P17568755572674292789.a n = A176420 n

end A176420

/-! ## A176420.P16203098701985703544

`A024000(A007318(n))+A022166(n)`
-/

namespace A176420.P16203098701985703544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (A007318 n).toNat + A022166 n

end

end A176420.P16203098701985703544

namespace A176420

/-- `A024000(A007318(n))+A022166(n)` -/
def P16203098701985703544.Spec : Prop :=
  ∀ n, P16203098701985703544.a n = A176420 n

end A176420

/-!
# A176421: Triangle read by rows: T(n,k) = 1 + (q-binomial coefficient [n,k] for q=3) - binomial(n,k).

The programs for A176421, the canonical program `A176421.P10851554818519245661` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176421 has offset 0).

The definition of A176421 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022167, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A176421.P10851554818519245661

`A022167(C(row(n)+1, 2)+col(n))-A007318(C(row(n)+1, 2)+col(n))+1`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A176421

/-- `A022167(C(row(n)+1, 2)+col(n))-A007318(C(row(n)+1, 2)+col(n))+1` -/
def P10851554818519245661.Spec : Prop :=
  ∀ n, P10851554818519245661.a n = A176421 n

theorem P10851554818519245661.correct : P10851554818519245661.Spec := by
  intro n
  simp only [A176421]

end A176421

/-! ## A176421.P8046051423872404824

`A022167(n)-C(row(n), col(n))+1`
-/

namespace A176421.P8046051423872404824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 n - (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) + 1

end

end A176421.P8046051423872404824

namespace A176421

/-- `A022167(n)-C(row(n), col(n))+1` -/
def P8046051423872404824.Spec : Prop :=
  ∀ n, P8046051423872404824.a n = A176421 n

end A176421

/-! ## A176421.P9590637264086255911

`A022167(n)-A014473(n)`
-/

namespace A176421.P9590637264086255911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 n - A014473 n

end

end A176421.P9590637264086255911

namespace A176421

/-- `A022167(n)-A014473(n)` -/
def P9590637264086255911.Spec : Prop :=
  ∀ n, P9590637264086255911.a n = A176421 n

end A176421

/-! ## A176421.P674609792452165265

`A022167(n)+1-A007318(n)`
-/

namespace A176421.P674609792452165265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 n + (1 - A007318 n)

end

end A176421.P674609792452165265

namespace A176421

/-- `A022167(n)+1-A007318(n)` -/
def P674609792452165265.Spec : Prop :=
  ∀ n, P674609792452165265.a n = A176421 n

end A176421

/-! ## A176421.P1604016715481178898

`A174527(n)+1-A022167(n)`
-/

namespace A176421.P1604016715481178898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174527 n + (1 - A022167 n)

end

end A176421.P1604016715481178898

namespace A176421

/-- `A174527(n)+1-A022167(n)` -/
def P1604016715481178898.Spec : Prop :=
  ∀ n, P1604016715481178898.a n = A176421 n

end A176421

/-! ## A176421.P8263047261406997531

`A022167(n)+1-abs(A130595(n))`
-/

namespace A176421.P8263047261406997531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 n + (1 - |A130595 n|)

end

end A176421.P8263047261406997531

namespace A176421

/-- `A022167(n)+1-abs(A130595(n))` -/
def P8263047261406997531.Spec : Prop :=
  ∀ n, P8263047261406997531.a n = A176421 n

end A176421

/-! ## A176421.P9181691093437181680

`A157640(n)%(A022167(n)+1)`
-/

namespace A176421.P9181691093437181680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157640 n) (A022167 n + 1)

end

end A176421.P9181691093437181680

namespace A176421

/-- `A157640(n)%(A022167(n)+1)` -/
def P9181691093437181680.Spec : Prop :=
  ∀ n, P9181691093437181680.a n = A176421 n

end A176421

/-!
# A176422: Triangle read by rows: T(n,k) = 1 + (q-binomial coefficient [n,k] for q=4) - binomial(n,k).

The programs for A176422, the canonical program `A176422.P18101721510104431979` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176422 has offset 0).

The definition of A176422 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022168, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A176422.P18101721510104431979

`A022168(C(row(n)+1, 2)+col(n))-A007318(C(row(n)+1, 2)+col(n))+1`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A176422

/-- `A022168(C(row(n)+1, 2)+col(n))-A007318(C(row(n)+1, 2)+col(n))+1` -/
def P18101721510104431979.Spec : Prop :=
  ∀ n, P18101721510104431979.a n = A176422 n

theorem P18101721510104431979.correct : P18101721510104431979.Spec := by
  intro n
  simp only [A176422]

end A176422

/-! ## A176422.P17223308907432871113

`A022168(n)+1-C(row(n), col(n))`
-/

namespace A176422.P17223308907432871113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022168 n + 1 - (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)

end

end A176422.P17223308907432871113

namespace A176422

/-- `A022168(n)+1-C(row(n), col(n))` -/
def P17223308907432871113.Spec : Prop :=
  ∀ n, P17223308907432871113.a n = A176422 n

end A176422

/-! ## A176422.P6929752692861848130

`A022168(n)-A014473(n)`
-/

namespace A176422.P6929752692861848130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022168 n - A014473 n

end

end A176422.P6929752692861848130

namespace A176422

/-- `A022168(n)-A014473(n)` -/
def P6929752692861848130.Spec : Prop :=
  ∀ n, P6929752692861848130.a n = A176422 n

end A176422

/-! ## A176422.P572104422289734579

`A022168(n)+1-A007318(n)`
-/

namespace A176422.P572104422289734579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022168 n + (1 - A007318 n)

end

end A176422.P572104422289734579

namespace A176422

/-- `A022168(n)+1-A007318(n)` -/
def P572104422289734579.Spec : Prop :=
  ∀ n, P572104422289734579.a n = A176422 n

end A176422

/-! ## A176422.P13589848726686782079

`A174528(n)+1-A022168(n)`
-/

namespace A176422.P13589848726686782079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174528 n + (1 - A022168 n)

end

end A176422.P13589848726686782079

namespace A176422

/-- `A174528(n)+1-A022168(n)` -/
def P13589848726686782079.Spec : Prop :=
  ∀ n, P13589848726686782079.a n = A176422 n

end A176422

/-! ## A176422.P8639941047078750099

`A022168(n)+1-abs(A108086(n))`
-/

namespace A176422.P8639941047078750099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022168 n + (1 - |A108086 n|)

end

end A176422.P8639941047078750099

namespace A176422

/-- `A022168(n)+1-abs(A108086(n))` -/
def P8639941047078750099.Spec : Prop :=
  ∀ n, P8639941047078750099.a n = A176422 n

end A176422

/-! ## A176422.P3998856062234867730

`A157641(n)%(A022168(n)+1)`
-/

namespace A176422.P3998856062234867730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157641 n) (A022168 n + 1)

end

end A176422.P3998856062234867730

namespace A176422

/-- `A157641(n)%(A022168(n)+1)` -/
def P3998856062234867730.Spec : Prop :=
  ∀ n, P3998856062234867730.a n = A176422 n

end A176422

/-! ## A176422.P6921280266028231797

`ceil(sqrt(A174921(n)))`
-/

namespace A176422.P6921280266028231797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A174921 n : ℝ)⌉

end

end A176422.P6921280266028231797

namespace A176422

/-- `ceil(sqrt(A174921(n)))` -/
def P6921280266028231797.Spec : Prop :=
  ∀ n, P6921280266028231797.a n = A176422 n

end A176422

/-!
# A176423: Numbers that are the sum of at least three distinct nonnegative integers in arithmetic progression.

The programs for A176423, the canonical program `A176423.P6772582188731160605` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176423 has offset 1).

The definition of A176423 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A176423.P4198291302280884869

`A175553(1+n)+2`
-/

namespace A176423.P4198291302280884869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175553 (1 + n) + 2

end

end A176423.P4198291302280884869

namespace A176423

/-- `A175553(1+n)+2` -/
def P4198291302280884869.Spec : Prop :=
  ∀ n, P4198291302280884869.a n = A176423 (n + 1)

end A176423

/-! ## A176423.P14764671803784194804

`∪[3*(n+1), A002808(n+4)]`
-/

namespace A176423.P14764671803784194804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 4)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A176423.P14764671803784194804

namespace A176423

/-- `∪[3*(n+1), A002808(n+4)]` -/
def P14764671803784194804.Spec : Prop :=
  ∀ n, (P14764671803784194804.a n : ℤ) = A176423 (n + 1)

end A176423

/-! ## A176423.P1937955738411694930

`∪[3*(1+n), A018252(n+5)]`
-/

namespace A176423.P1937955738411694930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 5)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A176423.P1937955738411694930

namespace A176423

/-- `∪[3*(1+n), A018252(n+5)]` -/
def P1937955738411694930.Spec : Prop :=
  ∀ n, (P1937955738411694930.a n : ℤ) = A176423 (n + 1)

end A176423

/-! ## A176423.P6772582188731160605

`A018252((n+3)%a(n-1))` with `a(0)=3, a(1)=6`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A176423

/-- `A018252((n+3)%a(n-1))` -/
def P6772582188731160605.Spec : Prop :=
  ∀ n, P6772582188731160605.a n = A176423 (n + 1)

theorem P6772582188731160605.correct : P6772582188731160605.Spec := by
  intro n
  simp only [A176423, Nat.add_sub_cancel]

end A176423

/-! ## A176423.P17166194839947207310

`A000720(a(n-1)+1)+3+n` with `a(0)=3`
-/

namespace A176423.P17166194839947207310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A000720 (a (n - 1) + 1).toNat + 3 + (n : ℤ)

end

end A176423.P17166194839947207310

namespace A176423

/-- `A000720(a(n-1)+1)+3+n` -/
def P17166194839947207310.Spec : Prop :=
  ∀ n, P17166194839947207310.a n = A176423 (n + 1)

end A176423

/-! ## A176423.P18134109180271094598

`A018252(n+3)-(n+1)*C(3, n+2)`
-/

namespace A176423.P18134109180271094598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 3) - ((n + 1) * Nat.choose 3 (n + 2) : ℤ)

end

end A176423.P18134109180271094598

namespace A176423

/-- `A018252(n+3)-(n+1)*C(3, n+2)` -/
def P18134109180271094598.Spec : Prop :=
  ∀ n, P18134109180271094598.a n = A176423 (n + 1)

end A176423

/-! ## A176423.P6562778166995366088

`∪[A387319(n+1), A168101(n)]`
-/

namespace A176423.P6562778166995366088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168101 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A176423.P6562778166995366088

namespace A176423

/-- `∪[A387319(n+1), A168101(n)]` -/
def P6562778166995366088.Spec : Prop :=
  ∀ n, (P6562778166995366088.a n : ℤ) = A176423 (n + 1)

end A176423

/-! ## A176423.P4047923065489952550

`A002808(n+2)+A151798(n)-4`
-/

namespace A176423.P4047923065489952550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 2) + (A151798 n - 4)

end

end A176423.P4047923065489952550

namespace A176423

/-- `A002808(n+2)+A151798(n)-4` -/
def P4047923065489952550.Spec : Prop :=
  ∀ n, P4047923065489952550.a n = A176423 (n + 1)

end A176423

/-! ## A176423.P6441330261363757923

`∪[A009188(n+1), A055632(n+1)]`
-/

namespace A176423.P6441330261363757923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009188 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055632 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A176423.P6441330261363757923

namespace A176423

/-- `∪[A009188(n+1), A055632(n+1)]` -/
def P6441330261363757923.Spec : Prop :=
  ∀ n, (P6441330261363757923.a n : ℤ) = A176423 (n + 1)

end A176423

/-! ## A176423.P3925268136555997196

`∪[A025004(n+1), A387319(n+1)]`
-/

namespace A176423.P3925268136555997196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A176423.P3925268136555997196

namespace A176423

/-- `∪[A025004(n+1), A387319(n+1)]` -/
def P3925268136555997196.Spec : Prop :=
  ∀ n, (P3925268136555997196.a n : ℤ) = A176423 (n + 1)

end A176423

/-! ## A176423.P8789143945030850583

`∪[A088005(n+1), A343311(n+1)]`
-/

namespace A176423.P8789143945030850583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A176423.P8789143945030850583

namespace A176423

/-- `∪[A088005(n+1), A343311(n+1)]` -/
def P8789143945030850583.Spec : Prop :=
  ∀ n, (P8789143945030850583.a n : ℤ) = A176423 (n + 1)

end A176423

/-! ## A176423.P3729643052420241143

`∪[A047667(n+1), A387319(n+1)]`
-/

namespace A176423.P3729643052420241143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047667 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A176423.P3729643052420241143

namespace A176423

/-- `∪[A047667(n+1), A387319(n+1)]` -/
def P3729643052420241143.Spec : Prop :=
  ∀ n, (P3729643052420241143.a n : ℤ) = A176423 (n + 1)

end A176423

/-! ## A176423.P9148159675830172013

`∪[A123581(n+1), A343311(n+1)]`
-/

namespace A176423.P9148159675830172013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123581 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A176423.P9148159675830172013

namespace A176423

/-- `∪[A123581(n+1), A343311(n+1)]` -/
def P9148159675830172013.Spec : Prop :=
  ∀ n, (P9148159675830172013.a n : ℤ) = A176423 (n + 1)

end A176423

/-! ## A176423.P13424752516969033908

`∪[A088005(n+1), A387319(n+1)]`
-/

namespace A176423.P13424752516969033908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A176423.P13424752516969033908

namespace A176423

/-- `∪[A088005(n+1), A387319(n+1)]` -/
def P13424752516969033908.Spec : Prop :=
  ∀ n, (P13424752516969033908.a n : ℤ) = A176423 (n + 1)

end A176423

/-! ## A176423.P15625856489498678857

`∪[A201533(n+1), A343311(n+1)]`
-/

namespace A176423.P15625856489498678857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A176423.P15625856489498678857

namespace A176423

/-- `∪[A201533(n+1), A343311(n+1)]` -/
def P15625856489498678857.Spec : Prop :=
  ∀ n, (P15625856489498678857.a n : ℤ) = A176423 (n + 1)

end A176423

/-! ## A176423.P11509221851708571400

`∪[A324584(n+1), A343311(n+1)]`
-/

namespace A176423.P11509221851708571400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324584 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A176423.P11509221851708571400

namespace A176423

/-- `∪[A324584(n+1), A343311(n+1)]` -/
def P11509221851708571400.Spec : Prop :=
  ∀ n, (P11509221851708571400.a n : ℤ) = A176423 (n + 1)

end A176423

/-! ## A176423.P671786998395046436

`A009056(A175553(n+1))`
-/

namespace A176423.P671786998395046436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (A175553 (n + 1)).toNat

end

end A176423.P671786998395046436

namespace A176423

/-- `A009056(A175553(n+1))` -/
def P671786998395046436.Spec : Prop :=
  ∀ n, P671786998395046436.a n = A176423 (n + 1)

end A176423

/-! ## A176423.P9216064759280006546

`A061008(a(n-1)+1)+n+1` with `a(0)=3`
-/

namespace A176423.P9216064759280006546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A061008 (a (n - 1) + 1).toNat + (n + 1 : ℤ)

end

end A176423.P9216064759280006546

namespace A176423

/-- `A061008(a(n-1)+1)+n+1` -/
def P9216064759280006546.Spec : Prop :=
  ∀ n, P9216064759280006546.a n = A176423 (n + 1)

end A176423

/-! ## A176423.P12220165201106526667

`∪[A108865(n+1), A343311(n+1)]`
-/

namespace A176423.P12220165201106526667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108865 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343311 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A176423.P12220165201106526667

namespace A176423

/-- `∪[A108865(n+1), A343311(n+1)]` -/
def P12220165201106526667.Spec : Prop :=
  ∀ n, (P12220165201106526667.a n : ℤ) = A176423 (n + 1)

end A176423

/-!
# A176425: Number of connected planar graphs with at most n edges.

The programs for A176425, there is no canonical definition to state claims against.
-/

/-! ## A176425.P16538296139820745291

`∑[A046091(n)]`
-/

namespace A176425.P16538296139820745291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046091 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176425.P16538296139820745291

/-! ## A176425.P11422625171539087228

`∑{#}[n, A046091(n-#)]`
-/

namespace A176425.P11422625171539087228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A046091 (n - k)

end

end A176425.P11422625171539087228

/-! ## A176425.P1501509804357614415

`A046091(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A176425.P1501509804357614415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A046091 n + a (A023443 n).toNat

end

end A176425.P1501509804357614415

/-! ## A176425.P15546294739229680269

`record[∑[A343873(n)]/A343863(n)]`
-/

namespace A176425.P15546294739229680269
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343873 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / (A343863 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A176425.P15546294739229680269

/-! ## A176425.P3127681028770191744

`a(n-1)+A046091(n)%A046090(n)` with `a(0)=1`
-/

namespace A176425.P3127681028770191744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.tmod (A046091 n) (A046090 n)

end

end A176425.P3127681028770191744

/-!
# A176427: A symmetrical triangle sequence:q=2;c(n,q)=Product[1 - q^i, {i, 1, n}];t(n,m,q)=-Eulerian[n + 1, m] + 2*c(n, q)/(c(m, q)*c(n - m, q)).

The programs for A176427, the canonical program `A176427.P137339694465555700` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176427 has offset 0).

The definition of A176427 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 718 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A176427.P137339694465555700

`2*A022166(n)-A008292(n+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A176427

/-- `2*A022166(n)-A008292(n+1)` -/
def P137339694465555700.Spec : Prop :=
  ∀ n, P137339694465555700.a n = A176427 n

theorem P137339694465555700.correct : P137339694465555700.Spec := by
  intro n
  simp only [A176427]

end A176427

/-! ## A176427.P13017600286026225059

`A022166(n)+A022166(n)-ceil(A176200(n)/2)`
-/

namespace A176427.P13017600286026225059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n + (A022166 n - ⌈(A176200 n : ℚ) / 2⌉)

end

end A176427.P13017600286026225059

namespace A176427

/-- `A022166(n)+A022166(n)-ceil(A176200(n)/2)` -/
def P13017600286026225059.Spec : Prop :=
  ∀ n, P13017600286026225059.a n = A176427 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13017600286026225059.correct : P13017600286026225059.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A176427] [A176427.P13017600286026225059.a, A176427.P137339694465555700.a] [A008292, A008292.P4316933739076784938.a, A022166, A022166.P334113423595562006.a, A176200, A176200.P15662120781180636396.a, A007318, A007318.P11755526479805562006.a, A157638, A157638.P4487463188860279648.a, A005329, A005329.P11063078373449312137.a]

end A176427

/-! ## A176427.P17417019754199493529

`2*A296548(n)/A117401(n)-A065826(n+1)/A002260(n+1)`
-/

namespace A176427.P17417019754199493529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A296548 n : ℚ) / (A117401 n : ℚ)) - (A065826 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A176427.P17417019754199493529

namespace A176427

/-- `2*A296548(n)/A117401(n)-A065826(n+1)/A002260(n+1)` -/
def P17417019754199493529.Spec : Prop :=
  ∀ n, P17417019754199493529.a n = (A176427 n : ℚ)

end A176427

/-! ## A176427.P5701259865649943011

`A004277(A022166(n))-A008292(n+1)`
-/

namespace A176427.P5701259865649943011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A022166 n).toNat - A008292 (n + 1)

end

end A176427.P5701259865649943011

namespace A176427

/-- `A004277(A022166(n))-A008292(n+1)` -/
def P5701259865649943011.Spec : Prop :=
  ∀ n, P5701259865649943011.a n = A176427 n

end A176427

/-! ## A176427.P9565399367698715892

`A004277(A022166(n))-ceil(A176200(n)/2)`
-/

namespace A176427.P9565399367698715892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A022166 n).toNat - ⌈(A176200 n : ℚ) / 2⌉

end

end A176427.P9565399367698715892

namespace A176427

/-- `A004277(A022166(n))-ceil(A176200(n)/2)` -/
def P9565399367698715892.Spec : Prop :=
  ∀ n, P9565399367698715892.a n = A176427 n

end A176427

/-!
# A176428: A symmetrical triangle sequence:q=3;c(n,q)=Product[1 - q^i, {i, 1, n}];t(n,m,q)=-Eulerian[n + 1, m] + 2*c(n, q)/(c(m, q)*c(n - m, q)).

The programs for A176428, the canonical program `A176428.P10739596251607841428` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176428 has offset 0).

The definition of A176428 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 449 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A176428.P16588172664778632763

`A174527(n)-2*A290448(n)`
-/

namespace A176428.P16588172664778632763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174527 n - 2 * A290448 n

end

end A176428.P16588172664778632763

namespace A176428

/-- `A174527(n)-2*A290448(n)` -/
def P16588172664778632763.Spec : Prop :=
  ∀ n, P16588172664778632763.a n = A176428 n

end A176428

/-! ## A176428.P10739596251607841428

`2*A022167(n)-A008292(n+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A176428

/-- `2*A022167(n)-A008292(n+1)` -/
def P10739596251607841428.Spec : Prop :=
  ∀ n, P10739596251607841428.a n = A176428 n

theorem P10739596251607841428.correct : P10739596251607841428.Spec := by
  intro n
  simp only [A176428]

end A176428

/-! ## A176428.P11925077395526855851

`2*A022167(n)-A173018(A007401(n+1))`
-/

namespace A176428.P11925077395526855851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022167 n - A173018 (A007401 (n + 1)).toNat

end

end A176428.P11925077395526855851

namespace A176428

/-- `2*A022167(n)-A173018(A007401(n+1))` -/
def P11925077395526855851.Spec : Prop :=
  ∀ n, P11925077395526855851.a n = A176428 n

end A176428

/-! ## A176428.P1269140064501707263

`A174527(n)-A005843(A290448(n))`
-/

namespace A176428.P1269140064501707263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174527 n - A005843 (A290448 n).toNat

end

end A176428.P1269140064501707263

namespace A176428

/-- `A174527(n)-A005843(A290448(n))` -/
def P1269140064501707263.Spec : Prop :=
  ∀ n, P1269140064501707263.a n = A176428 n

end A176428

/-! ## A176428.P1267796006410183119

`A004277(A022167(n))-A008292(n+1)`
-/

namespace A176428.P1267796006410183119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A022167 n).toNat - A008292 (n + 1)

end

end A176428.P1267796006410183119

namespace A176428

/-- `A004277(A022167(n))-A008292(n+1)` -/
def P1267796006410183119.Spec : Prop :=
  ∀ n, P1267796006410183119.a n = A176428 n

end A176428

/-!
# A176429: A symmetrical triangle sequence:q=4;c(n,q)=Product[1 - q^i, {i, 1, n}];t(n,m,q)=-Eulerian[n + 1, m] + 2*c(n, q)/(c(m, q)*c(n - m, q)).

The programs for A176429, the canonical program `A176429.P2995639245085358168` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176429 has offset 0).

The definition of A176429 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 363 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A176429.P4372179403679338191

`A174528(n)-2*A290448(n)`
-/

namespace A176429.P4372179403679338191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174528 n - 2 * A290448 n

end

end A176429.P4372179403679338191

namespace A176429

/-- `A174528(n)-2*A290448(n)` -/
def P4372179403679338191.Spec : Prop :=
  ∀ n, P4372179403679338191.a n = A176429 n

end A176429

/-! ## A176429.P2995639245085358168

`2*A022168(n)-A008292(n+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A176429

/-- `2*A022168(n)-A008292(n+1)` -/
def P2995639245085358168.Spec : Prop :=
  ∀ n, P2995639245085358168.a n = A176429 n

theorem P2995639245085358168.correct : P2995639245085358168.Spec := by
  intro n
  simp only [A176429]

end A176429

/-! ## A176429.P5773426739865192910

`2*A022168(n)-A123125(A014132(n+1))`
-/

namespace A176429.P5773426739865192910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022168 n - A123125 (A014132 (n + 1)).toNat

end

end A176429.P5773426739865192910

namespace A176429

/-- `2*A022168(n)-A123125(A014132(n+1))` -/
def P5773426739865192910.Spec : Prop :=
  ∀ n, P5773426739865192910.a n = A176429 n

end A176429

/-! ## A176429.P8726380870199794029

`2*A022168(n)-A173018(A007401(n+1))`
-/

namespace A176429.P8726380870199794029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022168 n - A173018 (A007401 (n + 1)).toNat

end

end A176429.P8726380870199794029

namespace A176429

/-- `2*A022168(n)-A173018(A007401(n+1))` -/
def P8726380870199794029.Spec : Prop :=
  ∀ n, P8726380870199794029.a n = A176429 n

end A176429

/-! ## A176429.P4272189749449333292

`A174528(n)-A005843(A290448(n))`
-/

namespace A176429.P4272189749449333292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174528 n - A005843 (A290448 n).toNat

end

end A176429.P4272189749449333292

namespace A176429

/-- `A174528(n)-A005843(A290448(n))` -/
def P4272189749449333292.Spec : Prop :=
  ∀ n, P4272189749449333292.a n = A176429 n

end A176429

/-!
# A176430: Integers equal to sqrt(A174864/4).

The programs for A176430, there is no canonical definition to state claims against.
-/

/-! ## A176430.P860633419290823220

`record[C(1+2*T(n-1,k), 2)]` with `a(0)=3`
-/

namespace A176430.P860633419290823220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  Nat.choose (1 + 2 * SequenceMachineLib.triUp f1 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A176430.P860633419290823220

/-!
# A176446: Integers equal to sqrt(A176299/400).

The programs for A176446, there is no canonical definition to state claims against.
-/

/-! ## A176446.P4681892740742963978

`a(n-1)+20*a(n-1)²` with `a(0)=1`
-/

namespace A176446.P4681892740742963978
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 20 * a (n - 1) ^ 2

end

end A176446.P4681892740742963978

/-! ## A176446.P4792974919420316651

`(20*a(n-1)+1)*a(n-1)` with `a(0)=1`
-/

namespace A176446.P4792974919420316651
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (20 * a (n - 1) + 1) * a (n - 1)

end

end A176446.P4792974919420316651

/-! ## A176446.P14973718900767413903

`lcm(lcm(20, a(n-1))+1, a(n-1))` with `a(0)=1`
-/

namespace A176446.P14973718900767413903
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm (Nat.lcm 20 (a (n - 1)) + 1) (a (n - 1))

end

end A176446.P14973718900767413903

/-!
# A176447: a(2n) = -n, a(2n+1) = 2n+1.

The programs for A176447, the canonical program `A176447.P3925027959972573313` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176447 has offset 0).

The definition of A176447 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A176447.P894576805987857924

`ogf((x-x^2+x^3)/(1-2x^2+x^4))`
-/

namespace A176447.P894576805987857924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1, 1] [1, 0, -2, 0, 1] n

end

end A176447.P894576805987857924

namespace A176447

/-- `ogf((x-x^2+x^3)/(1-2x^2+x^4))` -/
def P894576805987857924.Spec : Prop :=
  ∀ n, P894576805987857924.a n = A176447 n

/-- Found by the tactic `generating_function`. -/
theorem P894576805987857924.correct : P894576805987857924.Spec := by
  sequence_tactic Tactics.generating_function [A176447] [A176447.P894576805987857924.a, A176447.P3925027959972573313.a] [] {numerator := [0, 1, -1, 1], denominator := [1, 0, -2, 0, 1], expansion := "program", seeds := 4, shifts := [2, 4], features := []}

end A176447

/-! ## A176447.P7236394785438102797

`n*(1-3*(-1)^n)/4`
-/

namespace A176447.P7236394785438102797
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * (1 - 3 * (-1) ^ n) : ℚ) / 4

end

end A176447.P7236394785438102797

namespace A176447

/-- `n*(1-3*(-1)^n)/4` -/
def P7236394785438102797.Spec : Prop :=
  ∀ n, P7236394785438102797.a n = (A176447 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7236394785438102797.correct : P7236394785438102797.Spec := by
  sequence_tactic Tactics.recursion_induction [A176447] [A176447.P7236394785438102797.a, A176447.P3925027959972573313.a] [] {seeds := 4, shifts := [2, 4], recursive := "canonical"}

end A176447

/-! ## A176447.P3925027959972573313

`2*a(n-2)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=-1, a(3)=3`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A176447

/-- `2*a(n-2)-a(n-4)` -/
def P3925027959972573313.Spec : Prop :=
  ∀ n, P3925027959972573313.a n = A176447 n

theorem P3925027959972573313.correct : P3925027959972573313.Spec := by
  intro n
  simp only [A176447]

end A176447

/-! ## A176447.P10853508489377793083

`n/(2-gcd(2, n)²)`
-/

namespace A176447.P10853508489377793083
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (2 - (Nat.gcd 2 n ^ 2 : ℤ) : ℚ)

end

end A176447.P10853508489377793083

namespace A176447

/-- `n/(2-gcd(2, n)²)` -/
def P10853508489377793083.Spec : Prop :=
  ∀ n, P10853508489377793083.a n = (A176447 n : ℚ)

end A176447

/-! ## A176447.P9513064246408883467

`n/(3*n%2-2)`
-/

namespace A176447.P9513064246408883467
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (((3 * (n % 2) : ℕ) : ℤ) - 2 : ℚ)

end

end A176447.P9513064246408883467

namespace A176447

/-- `n/(3*n%2-2)` -/
def P9513064246408883467.Spec : Prop :=
  ∀ n, P9513064246408883467.a n = (A176447 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9513064246408883467.correct : P9513064246408883467.Spec := by
  sequence_tactic Tactics.offset_window_closers [A176447] [A176447.P9513064246408883467.a, A176447.P3925027959972573313.a] []

end A176447

/-! ## A176447.P6478958179900287793

`Δ[C(ceil(xor(1, n)/2), 2)]`
-/

namespace A176447.P6478958179900287793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌈(Nat.xor 1 n : ℚ) / 2⌉.toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A176447.P6478958179900287793

namespace A176447

/-- `Δ[C(ceil(xor(1, n)/2), 2)]` -/
def P6478958179900287793.Spec : Prop :=
  ∀ n, P6478958179900287793.a n = A176447 n

end A176447

/-! ## A176447.P2714234583579422430

`n/(-2)^((n+1)%2)`
-/

namespace A176447.P2714234583579422430
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / ((-2) ^ ((n + 1) % 2) : ℚ)

end

end A176447.P2714234583579422430

namespace A176447

/-- `n/(-2)^((n+1)%2)` -/
def P2714234583579422430.Spec : Prop :=
  ∀ n, P2714234583579422430.a n = (A176447 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2714234583579422430.correct : P2714234583579422430.Spec := by
  sequence_tactic Tactics.offset_window_closers [A176447] [A176447.P2714234583579422430.a, A176447.P3925027959972573313.a] []

end A176447

/-! ## A176447.P490230456103223284

`n/(-2)^and(1, n+1)`
-/

namespace A176447.P490230456103223284
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / ((-2) ^ Nat.land 1 (n + 1) : ℚ)

end

end A176447.P490230456103223284

namespace A176447

/-- `n/(-2)^and(1, n+1)` -/
def P490230456103223284.Spec : Prop :=
  ∀ n, P490230456103223284.a n = (A176447 n : ℚ)

end A176447

/-! ## A176447.P7536484721022948318

`n/xor(1, -and(1, n+1))`
-/

namespace A176447.P7536484721022948318
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Int.xor 1 (-(Nat.land 1 (n + 1) : ℤ)) : ℚ)

end

end A176447.P7536484721022948318

namespace A176447

/-- `n/xor(1, -and(1, n+1))` -/
def P7536484721022948318.Spec : Prop :=
  ∀ n, P7536484721022948318.a n = (A176447 n : ℚ)

end A176447

/-! ## A176447.P1007321947882484801

`lcm(2, 3*n)/2-2*n`
-/

namespace A176447.P1007321947882484801
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (3 * n) : ℚ) / 2 - (2 * n : ℚ)

end

end A176447.P1007321947882484801

namespace A176447

/-- `lcm(2, 3*n)/2-2*n` -/
def P1007321947882484801.Spec : Prop :=
  ∀ n, P1007321947882484801.a n = (A176447 n : ℚ)

end A176447

/-! ## A176447.P17096967099989238638

`-(C(n, 2)/a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A176447.P17096967099989238638
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  -((Nat.choose n 2 : ℚ) / a (n - 1))

end

end A176447.P17096967099989238638

namespace A176447

/-- `-(C(n, 2)/a(n-1))` -/
def P17096967099989238638.Spec : Prop :=
  ∀ n, P17096967099989238638.a n = (A176447 n : ℚ)

end A176447

/-! ## A176447.P8373068844271242942

`n/Δ[a(n-2)-1]` with `a(0)=2, a(1)=0`
-/

namespace A176447.P8373068844271242942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 0] fun n f1 =>
  f1 (n - 2) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A176447.P8373068844271242942

namespace A176447

/-- `n/Δ[a(n-2)-1]` -/
def P8373068844271242942.Spec : Prop :=
  ∀ n, P8373068844271242942.a n = (A176447 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P8373068844271242942.correct : P8373068844271242942.Spec := by
  sequence_tactic Tactics.offset_window_closers [A176447] [A176447.P8373068844271242942.f1, A176447.P8373068844271242942.a, A176447.P3925027959972573313.a] []

end A176447

/-! ## A176447.P8882432016116972682

`(n-∑[n])/a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A176447.P8882432016116972682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℚ) / a (n - 1)

end

end A176447.P8882432016116972682

namespace A176447

/-- `(n-∑[n])/a(n-1)` -/
def P8882432016116972682.Spec : Prop :=
  ∀ n, P8882432016116972682.a n = (A176447 n : ℚ)

end A176447

/-! ## A176447.P12799354617343955536

`gcd(2*n, (n+1)*∑[n])-n`
-/

namespace A176447.P12799354617343955536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd (2 * n) ((n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)) : ℤ) - (n : ℤ)

end

end A176447.P12799354617343955536

namespace A176447

/-- `gcd(2*n, (n+1)*∑[n])-n` -/
def P12799354617343955536.Spec : Prop :=
  ∀ n, P12799354617343955536.a n = A176447 n

end A176447

/-! ## A176447.P8361927996624726959

`(n-n²)/(2*a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A176447.P8361927996624726959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((n : ℤ) - (n ^ 2 : ℤ) : ℚ) / (2 * a (n - 1))

end

end A176447.P8361927996624726959

namespace A176447

/-- `(n-n²)/(2*a(n-1))` -/
def P8361927996624726959.Spec : Prop :=
  ∀ n, P8361927996624726959.a n = (A176447 n : ℚ)

end A176447

/-! ## A176447.P1913789090782145312

`n/((1-n)/a(n-1)-1)` with `a(0)=0, a(1)=1`
-/

namespace A176447.P1913789090782145312
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  (n : ℚ) / ((1 - (n : ℤ) : ℚ) / a (n - 1) - 1)

end

end A176447.P1913789090782145312

namespace A176447

/-- `n/((1-n)/a(n-1)-1)` -/
def P1913789090782145312.Spec : Prop :=
  ∀ n, P1913789090782145312.a n = (A176447 n : ℚ)

end A176447

/-! ## A176447.P18228377398426583042

`a(n-2)-Δ[a(n-2)-1]` with `a(0)=0, a(1)=1`
-/

namespace A176447.P18228377398426583042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 2) - 1

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) - (f1 (n + 1) - f1 n)

end

end A176447.P18228377398426583042

namespace A176447

/-- `a(n-2)-Δ[a(n-2)-1]` -/
def P18228377398426583042.Spec : Prop :=
  ∀ n, P18228377398426583042.a n = A176447 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18228377398426583042.correct : P18228377398426583042.Spec := by
  sequence_tactic Tactics.keepers_merged [A176447] [A176447.P18228377398426583042.f1, A176447.P18228377398426583042.a, A176447.P3925027959972573313.a] []

end A176447

/-! ## A176447.P15727570164131523530

`2*n/runs[val(2*n+1, 5)]-n`
-/

namespace A176447.P15727570164131523530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (2 * n + 1) 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) / ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℚ) - (n : ℚ)

end

end A176447.P15727570164131523530

namespace A176447

/-- `2*n/runs[val(2*n+1, 5)]-n` -/
def P15727570164131523530.Spec : Prop :=
  ∀ n, P15727570164131523530.a n = (A176447 n : ℚ)

end A176447

/-! ## A176447.P2801764380791298012

`∑[1-a(n-1)]-a(n-1)` with `a(0)=0, a(1)=1, a(2)=-1`
-/

namespace A176447.P2801764380791298012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, -1] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, -1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A176447.P2801764380791298012

namespace A176447

/-- `∑[1-a(n-1)]-a(n-1)` -/
def P2801764380791298012.Spec : Prop :=
  ∀ n, P2801764380791298012.a n = A176447 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2801764380791298012.correct : P2801764380791298012.Spec := by
  sequence_tactic Tactics.keepers_merged [A176447] [A176447.P2801764380791298012.f1, A176447.P2801764380791298012.a, A176447.P3925027959972573313.a] []

end A176447

/-! ## A176447.P5505568613027965796

`a(n-2)+3%(a(n-1)-n)-1` with `a(0)=0, a(1)=1`
-/

namespace A176447.P5505568613027965796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + Int.tmod 3 (a (n - 1) - (n : ℤ)) - 1

end

end A176447.P5505568613027965796

namespace A176447

/-- `a(n-2)+3%(a(n-1)-n)-1` -/
def P5505568613027965796.Spec : Prop :=
  ∀ n, P5505568613027965796.a n = A176447 n

end A176447

/-!
# A176448: a(n) = 7*2^n - 2.

The programs for A176448, the canonical program `A176448.P14409493927522167505` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176448 has offset 0).

The definition of A176448 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7*2^n-2` (program `A176448.P14409493927522167505`, by `A176448.P14409493927522167505.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A176448.P14409493927522167505

`7*2^n-2`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A176448

/-- `7*2^n-2` -/
def P14409493927522167505.Spec : Prop :=
  ∀ n, P14409493927522167505.a n = A176448 n

theorem P14409493927522167505.correct : P14409493927522167505.Spec := by
  intro n
  simp only [A176448]

end A176448

/-! ## A176448.P17014732493262435606

`ogf((5-3x)/(1-3x+2x^2))`
-/

namespace A176448.P17014732493262435606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -3] [1, -3, 2] n

end

end A176448.P17014732493262435606

namespace A176448

/-- `ogf((5-3x)/(1-3x+2x^2))` -/
def P17014732493262435606.Spec : Prop :=
  ∀ n, P17014732493262435606.a n = A176448 n

/-- Found by the tactic `generating_function`. -/
theorem P17014732493262435606.correct : P17014732493262435606.Spec := by
  sequence_tactic Tactics.generating_function [A176448] [A176448.P17014732493262435606.a, A176448.P14409493927522167505.a] [] {numerator := [5, -3], denominator := [1, -3, 2], expansion := "program", features := []}

end A176448

/-! ## A176448.P14019546835763183924

`2*(a(n-1)+1)` with `a(0)=5`
-/

namespace A176448.P14019546835763183924
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  2 * (a (n - 1) + 1)

end

end A176448.P14019546835763183924

namespace A176448

/-- `2*(a(n-1)+1)` -/
def P14019546835763183924.Spec : Prop :=
  ∀ n, (P14019546835763183924.a n : ℤ) = A176448 n

/-- Found by the tactic `recursion_induction`. -/
theorem P14019546835763183924.correct : P14019546835763183924.Spec := by
  sequence_tactic Tactics.recursion_induction [A176448] [A176448.P14019546835763183924.a, A176448.P14409493927522167505.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A176448

/-! ## A176448.P12856865589813915402

`A174317(n+3)`
-/

namespace A176448.P12856865589813915402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174317 (n + 3)

end

end A176448.P12856865589813915402

namespace A176448

/-- `A174317(n+3)` -/
def P12856865589813915402.Spec : Prop :=
  ∀ n, P12856865589813915402.a n = A176448 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12856865589813915402.correct : P12856865589813915402.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A176448] [A176448.P12856865589813915402.a, A176448.P14409493927522167505.a] [A174317, A174317.P14275896808837969391.a]

end A176448

/-! ## A176448.P2199505408492902481

`3*a(n-1)-2*a(n-2)` with `a(0)=5, a(1)=12`
-/

namespace A176448.P2199505408492902481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 12] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A176448.P2199505408492902481

namespace A176448

/-- `3*a(n-1)-2*a(n-2)` -/
def P2199505408492902481.Spec : Prop :=
  ∀ n, P2199505408492902481.a n = A176448 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2199505408492902481.correct : P2199505408492902481.Spec := by
  sequence_tactic Tactics.recursion_induction [A176448] [A176448.P2199505408492902481.a, A176448.P14409493927522167505.a] [] {seeds := 2, shifts := [1, 2], recursive := "program"}

end A176448

/-! ## A176448.P6497430666669753382

`abs(2-lcm(7, 2^n))`
-/

namespace A176448.P6497430666669753382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (Nat.lcm 7 (2 ^ n) : ℤ)|

end

end A176448.P6497430666669753382

namespace A176448

/-- `abs(2-lcm(7, 2^n))` -/
def P6497430666669753382.Spec : Prop :=
  ∀ n, P6497430666669753382.a n = A176448 n

end A176448

/-! ## A176448.P1757439274630731766

`∑[2*a(n-1)]` with `a(0)=5, a(1)=7`
-/

namespace A176448.P1757439274630731766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5, 7] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176448.P1757439274630731766

namespace A176448

/-- `∑[2*a(n-1)]` -/
def P1757439274630731766.Spec : Prop :=
  ∀ n, (P1757439274630731766.a n : ℤ) = A176448 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1757439274630731766.correct : P1757439274630731766.Spec := by
  sequence_tactic Tactics.keepers_merged [A176448] [A176448.P1757439274630731766.f1, A176448.P1757439274630731766.a, A176448.P14409493927522167505.a] []

end A176448

/-! ## A176448.P9430095280582969666

`lcm(2, a(n-1)+1)` with `a(0)=5, a(1)=12`
-/

namespace A176448.P9430095280582969666
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 12] fun n a =>
  Nat.lcm 2 (a (n - 1) + 1)

end

end A176448.P9430095280582969666

namespace A176448

/-- `lcm(2, a(n-1)+1)` -/
def P9430095280582969666.Spec : Prop :=
  ∀ n, (P9430095280582969666.a n : ℤ) = A176448 n

end A176448

/-! ## A176448.P7211407942588261766

`2*xor(1, a(n-1))` with `a(0)=5, a(1)=12`
-/

namespace A176448.P7211407942588261766
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 12] fun n a =>
  2 * Nat.xor 1 (a (n - 1))

end

end A176448.P7211407942588261766

namespace A176448

/-- `2*xor(1, a(n-1))` -/
def P7211407942588261766.Spec : Prop :=
  ∀ n, (P7211407942588261766.a n : ℤ) = A176448 n

end A176448

/-! ## A176448.P10619052935675073322

`or(2, 2*a(n-1))` with `a(0)=5, a(1)=12`
-/

namespace A176448.P10619052935675073322
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 12] fun n a =>
  Nat.lor 2 (2 * a (n - 1))

end

end A176448.P10619052935675073322

namespace A176448

/-- `or(2, 2*a(n-1))` -/
def P10619052935675073322.Spec : Prop :=
  ∀ n, (P10619052935675073322.a n : ℤ) = A176448 n

end A176448

/-! ## A176448.P11384875678102959794

`4-2*(1-a(n-1))` with `a(0)=5`
-/

namespace A176448.P11384875678102959794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  4 - 2 * (1 - a (n - 1))

end

end A176448.P11384875678102959794

namespace A176448

/-- `4-2*(1-a(n-1))` -/
def P11384875678102959794.Spec : Prop :=
  ∀ n, P11384875678102959794.a n = A176448 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11384875678102959794.correct : P11384875678102959794.Spec := by
  sequence_tactic Tactics.recursion_induction [A176448] [A176448.P11384875678102959794.a, A176448.P14409493927522167505.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A176448

/-! ## A176448.P1634452121551346125

`(a(n-1)+1)/(1-1/2)` with `a(0)=5`
-/

namespace A176448.P1634452121551346125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5] fun n a =>
  (a (n - 1) + 1) / (1 - (1 : ℚ) / 2)

end

end A176448.P1634452121551346125

namespace A176448

/-- `(a(n-1)+1)/(1-1/2)` -/
def P1634452121551346125.Spec : Prop :=
  ∀ n, P1634452121551346125.a n = (A176448 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1634452121551346125.correct : P1634452121551346125.Spec := by
  sequence_tactic Tactics.recursion_induction [A176448] [A176448.P1634452121551346125.a, A176448.P14409493927522167505.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A176448

/-! ## A176448.P5496102663479464103

`2-a(n-1)/(1/2-1)` with `a(0)=5`
-/

namespace A176448.P5496102663479464103
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5] fun n a =>
  2 - a (n - 1) / ((1 : ℚ) / 2 - 1)

end

end A176448.P5496102663479464103

namespace A176448

/-- `2-a(n-1)/(1/2-1)` -/
def P5496102663479464103.Spec : Prop :=
  ∀ n, P5496102663479464103.a n = (A176448 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5496102663479464103.correct : P5496102663479464103.Spec := by
  sequence_tactic Tactics.recursion_induction [A176448] [A176448.P5496102663479464103.a, A176448.P14409493927522167505.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A176448

/-! ## A176448.P3231522572523628038

`abs(a(n-1)+a(n-1)+2)` with `a(0)=5`
-/

namespace A176448.P3231522572523628038
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  a (n - 1) + (a (n - 1) + 2)

end

end A176448.P3231522572523628038

namespace A176448

/-- `abs(a(n-1)+a(n-1)+2)` -/
def P3231522572523628038.Spec : Prop :=
  ∀ n, (P3231522572523628038.a n : ℤ) = A176448 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3231522572523628038.correct : P3231522572523628038.Spec := by
  sequence_tactic Tactics.recursion_induction [A176448] [A176448.P3231522572523628038.a, A176448.P14409493927522167505.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A176448

/-! ## A176448.P16718238849115900254

`floor(a(n-1)+a(n-1)+2)` with `a(0)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A176448.P16718238849115900254
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  a (n - 1) + (a (n - 1) + 2)

end

end A176448.P16718238849115900254

namespace A176448

/-- `floor(a(n-1)+a(n-1)+2)` -/
def P16718238849115900254.Spec : Prop :=
  ∀ n, (P16718238849115900254.a n : ℤ) = A176448 n

/-- Found by the tactic `recursion_induction`. -/
theorem P16718238849115900254.correct : P16718238849115900254.Spec := by
  sequence_tactic Tactics.recursion_induction [A176448] [A176448.P16718238849115900254.a, A176448.P14409493927522167505.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A176448

/-! ## A176448.P17148432750049393262

`ceil(a(n-1)+a(n-1)+2)` with `a(0)=5`

`ceil` is left out, it is the identity on integers.
-/

namespace A176448.P17148432750049393262
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  a (n - 1) + (a (n - 1) + 2)

end

end A176448.P17148432750049393262

namespace A176448

/-- `ceil(a(n-1)+a(n-1)+2)` -/
def P17148432750049393262.Spec : Prop :=
  ∀ n, (P17148432750049393262.a n : ℤ) = A176448 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17148432750049393262.correct : P17148432750049393262.Spec := by
  sequence_tactic Tactics.recursion_induction [A176448] [A176448.P17148432750049393262.a, A176448.P14409493927522167505.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A176448

/-! ## A176448.P2654392836445533236

`round(a(n-1)+a(n-1)+2)` with `a(0)=5`

`round` is left out, it is the identity on integers.
-/

namespace A176448.P2654392836445533236
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  a (n - 1) + (a (n - 1) + 2)

end

end A176448.P2654392836445533236

namespace A176448

/-- `round(a(n-1)+a(n-1)+2)` -/
def P2654392836445533236.Spec : Prop :=
  ∀ n, (P2654392836445533236.a n : ℤ) = A176448 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2654392836445533236.correct : P2654392836445533236.Spec := by
  sequence_tactic Tactics.recursion_induction [A176448] [A176448.P2654392836445533236.a, A176448.P14409493927522167505.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A176448

/-! ## A176448.P10262696289676528964

`xor(1, a(n-1)+a(n-1)+3)` with `a(0)=5`
-/

namespace A176448.P10262696289676528964
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  Nat.xor 1 (a (n - 1) + (a (n - 1) + 3))

end

end A176448.P10262696289676528964

namespace A176448

/-- `xor(1, a(n-1)+a(n-1)+3)` -/
def P10262696289676528964.Spec : Prop :=
  ∀ n, (P10262696289676528964.a n : ℤ) = A176448 n

end A176448

/-! ## A176448.P1665174276727735759

`record[a(n-2)+a(n-2)+2]` with `a(0)=5, a(1)=0`
-/

namespace A176448.P1665174276727735759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5, 0] fun n f1 =>
  f1 (n - 2) + (f1 (n - 2) + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A176448.P1665174276727735759

namespace A176448

/-- `record[a(n-2)+a(n-2)+2]` -/
def P1665174276727735759.Spec : Prop :=
  ∀ n, (P1665174276727735759.a n : ℤ) = A176448 n

end A176448

/-! ## A176448.P12114446397688281589

`A026622(n+2)`
-/

namespace A176448.P12114446397688281589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026622 (n + 2)

end

end A176448.P12114446397688281589

namespace A176448

/-- `A026622(n+2)` -/
def P12114446397688281589.Spec : Prop :=
  ∀ n, P12114446397688281589.a n = A176448 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12114446397688281589.correct : P12114446397688281589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A176448] [A176448.P12114446397688281589.a, A176448.P14409493927522167505.a] [A026622, A026622.P7535639641386584913.a]

end A176448

/-!
# A176449: a(n) = 9*2^n - 2.

The programs for A176449, the canonical program `A176449.P17517383944047529496` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176449 has offset 0).

The definition of A176449 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*2^n-2` (program `A176449.P17517383944047529496`, by `A176449.P17517383944047529496.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A176449.P17517383944047529496

`9*2^n-2`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A176449

/-- `9*2^n-2` -/
def P17517383944047529496.Spec : Prop :=
  ∀ n, P17517383944047529496.a n = A176449 n

theorem P17517383944047529496.correct : P17517383944047529496.Spec := by
  intro n
  simp only [A176449]

end A176449

/-! ## A176449.P10959595317796705595

`ogf((7-5x)/(1-3x+2x^2))`
-/

namespace A176449.P10959595317796705595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -5] [1, -3, 2] n

end

end A176449.P10959595317796705595

namespace A176449

/-- `ogf((7-5x)/(1-3x+2x^2))` -/
def P10959595317796705595.Spec : Prop :=
  ∀ n, P10959595317796705595.a n = A176449 n

/-- Found by the tactic `generating_function`. -/
theorem P10959595317796705595.correct : P10959595317796705595.Spec := by
  sequence_tactic Tactics.generating_function [A176449] [A176449.P10959595317796705595.a, A176449.P17517383944047529496.a] [] {numerator := [7, -5], denominator := [1, -3, 2], expansion := "program", features := []}

end A176449

/-! ## A176449.P8117533711628973838

`2*(a(n-1)+1)` with `a(0)=7`
-/

namespace A176449.P8117533711628973838
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7] fun n a =>
  2 * (a (n - 1) + 1)

end

end A176449.P8117533711628973838

namespace A176449

/-- `2*(a(n-1)+1)` -/
def P8117533711628973838.Spec : Prop :=
  ∀ n, (P8117533711628973838.a n : ℤ) = A176449 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8117533711628973838.correct : P8117533711628973838.Spec := by
  sequence_tactic Tactics.recursion_induction [A176449] [A176449.P8117533711628973838.a, A176449.P17517383944047529496.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A176449

/-! ## A176449.P1679605334414909796

`3*a(n-1)-2*a(n-2)` with `a(0)=7, a(1)=16`
-/

namespace A176449.P1679605334414909796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 16] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A176449.P1679605334414909796

namespace A176449

/-- `3*a(n-1)-2*a(n-2)` -/
def P1679605334414909796.Spec : Prop :=
  ∀ n, P1679605334414909796.a n = A176449 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1679605334414909796.correct : P1679605334414909796.Spec := by
  sequence_tactic Tactics.recursion_induction [A176449] [A176449.P1679605334414909796.a, A176449.P17517383944047529496.a] [] {seeds := 2, shifts := [1, 2], recursive := "program"}

end A176449

/-! ## A176449.P8594108439123790466

`abs(2-lcm(9, 2^n))`
-/

namespace A176449.P8594108439123790466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (Nat.lcm 9 (2 ^ n) : ℤ)|

end

end A176449.P8594108439123790466

namespace A176449

/-- `abs(2-lcm(9, 2^n))` -/
def P8594108439123790466.Spec : Prop :=
  ∀ n, P8594108439123790466.a n = A176449 n

end A176449

/-! ## A176449.P9482182789787549071

`∑[2*a(n-1)]` with `a(0)=7, a(1)=9`
-/

namespace A176449.P9482182789787549071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 9] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176449.P9482182789787549071

namespace A176449

/-- `∑[2*a(n-1)]` -/
def P9482182789787549071.Spec : Prop :=
  ∀ n, (P9482182789787549071.a n : ℤ) = A176449 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9482182789787549071.correct : P9482182789787549071.Spec := by
  sequence_tactic Tactics.keepers_merged [A176449] [A176449.P9482182789787549071.f1, A176449.P9482182789787549071.a, A176449.P17517383944047529496.a] []

end A176449

/-! ## A176449.P16987435231178232305

`lcm(2, a(n-1)+1)` with `a(0)=7, a(1)=16`
-/

namespace A176449.P16987435231178232305
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7, 16] fun n a =>
  Nat.lcm 2 (a (n - 1) + 1)

end

end A176449.P16987435231178232305

namespace A176449

/-- `lcm(2, a(n-1)+1)` -/
def P16987435231178232305.Spec : Prop :=
  ∀ n, (P16987435231178232305.a n : ℤ) = A176449 n

end A176449

/-! ## A176449.P14990461064436639046

`2*or(1, a(n-1))` with `a(0)=7, a(1)=16`
-/

namespace A176449.P14990461064436639046
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7, 16] fun n a =>
  2 * Nat.lor 1 (a (n - 1))

end

end A176449.P14990461064436639046

namespace A176449

/-- `2*or(1, a(n-1))` -/
def P14990461064436639046.Spec : Prop :=
  ∀ n, (P14990461064436639046.a n : ℤ) = A176449 n

end A176449

/-! ## A176449.P2597922346274025610

`2*xor(1, a(n-1))` with `a(0)=7, a(1)=16`
-/

namespace A176449.P2597922346274025610
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7, 16] fun n a =>
  2 * Nat.xor 1 (a (n - 1))

end

end A176449.P2597922346274025610

namespace A176449

/-- `2*xor(1, a(n-1))` -/
def P2597922346274025610.Spec : Prop :=
  ∀ n, (P2597922346274025610.a n : ℤ) = A176449 n

end A176449

/-! ## A176449.P11913597258498893671

`4-2*(1-a(n-1))` with `a(0)=7`
-/

namespace A176449.P11913597258498893671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  4 - 2 * (1 - a (n - 1))

end

end A176449.P11913597258498893671

namespace A176449

/-- `4-2*(1-a(n-1))` -/
def P11913597258498893671.Spec : Prop :=
  ∀ n, P11913597258498893671.a n = A176449 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11913597258498893671.correct : P11913597258498893671.Spec := by
  sequence_tactic Tactics.recursion_induction [A176449] [A176449.P11913597258498893671.a, A176449.P17517383944047529496.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A176449

/-! ## A176449.P7001281679087507807

`∑[a(n-1)+a(n-1)]` with `a(0)=7, a(1)=9`
-/

namespace A176449.P7001281679087507807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 9] fun n f1 =>
  f1 (n - 1) + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176449.P7001281679087507807

namespace A176449

/-- `∑[a(n-1)+a(n-1)]` -/
def P7001281679087507807.Spec : Prop :=
  ∀ n, (P7001281679087507807.a n : ℤ) = A176449 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7001281679087507807.correct : P7001281679087507807.Spec := by
  sequence_tactic Tactics.keepers_merged [A176449] [A176449.P7001281679087507807.f1, A176449.P7001281679087507807.a, A176449.P17517383944047529496.a] []

end A176449

/-! ## A176449.P5784294554614219954

`floor(a(n-1)+a(n-1)+2)` with `a(0)=7`

`floor` is left out, it is the identity on integers.
-/

namespace A176449.P5784294554614219954
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7] fun n a =>
  a (n - 1) + (a (n - 1) + 2)

end

end A176449.P5784294554614219954

namespace A176449

/-- `floor(a(n-1)+a(n-1)+2)` -/
def P5784294554614219954.Spec : Prop :=
  ∀ n, (P5784294554614219954.a n : ℤ) = A176449 n

/-- Found by the tactic `recursion_induction`. -/
theorem P5784294554614219954.correct : P5784294554614219954.Spec := by
  sequence_tactic Tactics.recursion_induction [A176449] [A176449.P5784294554614219954.a, A176449.P17517383944047529496.a] [] {seeds := 1, shifts := [1], recursive := "program"}

end A176449

/-! ## A176449.P9363405333755422137

`record[A134693(n+1)-2]`
-/

namespace A176449.P9363405333755422137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134693 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A176449.P9363405333755422137

namespace A176449

/-- `record[A134693(n+1)-2]` -/
def P9363405333755422137.Spec : Prop :=
  ∀ n, P9363405333755422137.a n = A176449 n

end A176449

/-! ## A176449.P11178196045241451120

`A309523(A047617(n+1))`
-/

namespace A176449.P11178196045241451120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309523 (A047617 (n + 1)).toNat

end

end A176449.P11178196045241451120

namespace A176449

/-- `A309523(A047617(n+1))` -/
def P11178196045241451120.Spec : Prop :=
  ∀ n, P11178196045241451120.a n = A176449 n

end A176449

/-! ## A176449.P16677726809915232098

`Δ[a(n-1)+a(n-1)+n+3+n]` with `a(0)=2`
-/

namespace A176449.P16677726809915232098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + (n + 3 + n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A176449.P16677726809915232098

namespace A176449

/-- `Δ[a(n-1)+a(n-1)+n+3+n]` -/
def P16677726809915232098.Spec : Prop :=
  ∀ n, P16677726809915232098.a n = A176449 n

end A176449

/-! ## A176449.P10561520422304326967

`Δ[A099041(n)]`
-/

namespace A176449.P10561520422304326967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A176449.P10561520422304326967

namespace A176449

/-- `Δ[A099041(n)]` -/
def P10561520422304326967.Spec : Prop :=
  ∀ n, P10561520422304326967.a n = A176449 n

/-- Found by the tactic `unfold_references`. -/
theorem P10561520422304326967.correct : P10561520422304326967.Spec := by
  sequence_tactic Tactics.unfold_references [A176449] [A176449.P10561520422304326967.f1, A176449.P10561520422304326967.a, A176449.P17517383944047529496.a] [A099041, A099041.P8563892961990419018.a] {features := []}

end A176449

/-! ## A176449.P7686622006665486156

`Δ[A116454(n+2)]`
-/

namespace A176449.P7686622006665486156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116454 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A176449.P7686622006665486156

namespace A176449

/-- `Δ[A116454(n+2)]` -/
def P7686622006665486156.Spec : Prop :=
  ∀ n, P7686622006665486156.a n = A176449 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7686622006665486156.correct : P7686622006665486156.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A176449] [A176449.P7686622006665486156.f1, A176449.P7686622006665486156.a, A176449.P17517383944047529496.a] [A116454, A116454.P14948790028201453817.a]

end A176449

/-! ## A176449.P4860938166801092133

`A053209(n+2)/2`
-/

namespace A176449.P4860938166801092133
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053209 (n + 2) : ℚ) / 2

end

end A176449.P4860938166801092133

namespace A176449

/-- `A053209(n+2)/2` -/
def P4860938166801092133.Spec : Prop :=
  ∀ n, P4860938166801092133.a n = (A176449 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4860938166801092133.correct : P4860938166801092133.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A176449] [A176449.P4860938166801092133.a, A176449.P17517383944047529496.a] [A053209, A053209.P17662316802954712760.a]

end A176449

/-! ## A176449.P8378090206524793106

`Δ[A005010(n)-2*n]`
-/

namespace A176449.P8378090206524793106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005010 n - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A176449.P8378090206524793106

namespace A176449

/-- `Δ[A005010(n)-2*n]` -/
def P8378090206524793106.Spec : Prop :=
  ∀ n, P8378090206524793106.a n = A176449 n

/-- Found by the tactic `unfold_references`. -/
theorem P8378090206524793106.correct : P8378090206524793106.Spec := by
  sequence_tactic Tactics.unfold_references [A176449] [A176449.P8378090206524793106.f1, A176449.P8378090206524793106.a, A176449.P17517383944047529496.a] [A005010, A005010.P13530636184195266107.a] {features := []}

end A176449

/-! ## A176449.P10614836364018757852

`(A154251(n+2)+3)/2`
-/

namespace A176449.P10614836364018757852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A154251 (n + 2) + 3 : ℚ) / 2

end

end A176449.P10614836364018757852

namespace A176449

/-- `(A154251(n+2)+3)/2` -/
def P10614836364018757852.Spec : Prop :=
  ∀ n, P10614836364018757852.a n = (A176449 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10614836364018757852.correct : P10614836364018757852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A176449] [A176449.P10614836364018757852.a, A176449.P17517383944047529496.a] [A154251, A154251.P12135859548878711.a]

end A176449

/-!
# A176451: Number of primes between two consecutive nonprimes in A037143.

The programs for A176451, the canonical program `A176451.P36513650681906829` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176451 has offset 1).

The definition of A176451 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A176451.P36513650681906829

`A088700(4-4%(n+4)+n)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A176451

/-- `A088700(4-4%(n+4)+n)` -/
def P36513650681906829.Spec : Prop :=
  ∀ n, P36513650681906829.a n = A176451 (n + 1)

theorem P36513650681906829.correct : P36513650681906829.Spec := by
  intro n
  simp only [A176451, Nat.add_sub_cancel]

end A176451

/-! ## A176451.P7158244360541656173

`Δ[A088700(n-1)+a(n-1)]` with `a(0)=3, a(1)=5`
-/

namespace A176451.P7158244360541656173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 5] fun n f1 =>
  A088700 (n - 1) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A176451.P7158244360541656173

namespace A176451

/-- `Δ[A088700(n-1)+a(n-1)]` -/
def P7158244360541656173.Spec : Prop :=
  ∀ n, P7158244360541656173.a n = A176451 (n + 1)

end A176451

/-! ## A176451.P3249927594775547125

`A088700(n)+floor(a(a(n-1))/10)` with `a(0)=2, a(1)=1`
-/

namespace A176451.P3249927594775547125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  A088700 n + ⌊(a (a (n - 1)).toNat : ℚ) / 10⌋

end

end A176451.P3249927594775547125

namespace A176451

/-- `A088700(n)+floor(a(a(n-1))/10)` -/
def P3249927594775547125.Spec : Prop :=
  ∀ n, P3249927594775547125.a n = A176451 (n + 1)

end A176451

/-! ## A176451.P4718892061557058930

`A088700(A000007(n)+n)+A000007(n)`
-/

namespace A176451.P4718892061557058930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088700 (A000007 n + (n : ℤ)).toNat + A000007 n

end

end A176451.P4718892061557058930

namespace A176451

/-- `A088700(A000007(n)+n)+A000007(n)` -/
def P4718892061557058930.Spec : Prop :=
  ∀ n, P4718892061557058930.a n = A176451 (n + 1)

end A176451

/-! ## A176451.P15707198549974443173

`Δ[A000720(A176540(n+1))]`
-/

namespace A176451.P15707198549974443173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A176540 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A176451.P15707198549974443173

namespace A176451

/-- `Δ[A000720(A176540(n+1))]` -/
def P15707198549974443173.Spec : Prop :=
  ∀ n, P15707198549974443173.a n = A176451 (n + 1)

end A176451

/-! ## A176451.P12765620083005750402

`Δ[A000720(A207790(A131098(n+1)))]`
-/

namespace A176451.P12765620083005750402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A207790 (A131098 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A176451.P12765620083005750402

namespace A176451

/-- `Δ[A000720(A207790(A131098(n+1)))]` -/
def P12765620083005750402.Spec : Prop :=
  ∀ n, P12765620083005750402.a n = A176451 (n + 1)

end A176451

/-! ## A176451.P3812127060089357645

`Δ[A176539(n+1)]-1`
-/

namespace A176451.P3812127060089357645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A176451.P3812127060089357645

namespace A176451

/-- `Δ[A176539(n+1)]-1` -/
def P3812127060089357645.Spec : Prop :=
  ∀ n, P3812127060089357645.a n = A176451 (n + 1)

end A176451

/-!
# A176453: Decimal expansion of 4+2*sqrt(5).

The programs for A176453, there is no canonical definition to state claims against.
-/

/-! ## A176453.P15256987174402474305

`A010476(n)+A000038(n)²`
-/

namespace A176453.P15256987174402474305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010476 (n + 1) + A000038 n ^ 2

end

end A176453.P15256987174402474305

/-! ## A176453.P12879494946410173526

`(3-A040000(n))*A010476(n)`
-/

namespace A176453.P12879494946410173526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - A040000 n) * A010476 (n + 1)

end

end A176453.P12879494946410173526

/-! ## A176453.P4228206783974685717

`4/A040002(n)*A010476(n)`
-/

namespace A176453.P4228206783974685717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 / (A040002 n : ℚ) * (A010476 (n + 1) : ℚ)

end

end A176453.P4228206783974685717

/-! ## A176453.P3185817741295206892

`30/A040210(n)*A010476(n)`
-/

namespace A176453.P3185817741295206892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  30 / (A040210 n : ℚ) * (A010476 (n + 1) : ℚ)

end

end A176453.P3185817741295206892

/-! ## A176453.P8476646257693656155

`50/A040600(n)*A010476(n)`
-/

namespace A176453.P8476646257693656155
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  50 / (A040600 n : ℚ) * (A010476 (n + 1) : ℚ)

end

end A176453.P8476646257693656155

/-! ## A176453.P18256192094877026806

`52/A040650(n)*A010476(n)`
-/

namespace A176453.P18256192094877026806
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  52 / (A040650 n : ℚ) * (A010476 (n + 1) : ℚ)

end

end A176453.P18256192094877026806

/-! ## A176453.P12677443351464092510

`(A000007(n)+1)²*A134974(n)`
-/

namespace A176453.P12677443351464092510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000007 n + 1) ^ 2 * A134974 (n + 1)

end

end A176453.P12677443351464092510

/-! ## A176453.P10209098166326103557

`(3-A040000(n))²*A134974(n)`
-/

namespace A176453.P10209098166326103557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - A040000 n) ^ 2 * A134974 (n + 1)

end

end A176453.P10209098166326103557

/-! ## A176453.P3078522445418839753

`A010476(n)*(3-A040001(2*n))`
-/

namespace A176453.P3078522445418839753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010476 (n + 1) * (3 - A040001 (2 * n))

end

end A176453.P3078522445418839753

/-! ## A176453.P16690865059926032801

`(12/2)²/A040306(n)*A010476(n)`
-/

namespace A176453.P16690865059926032801
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((12 : ℚ) / 2) ^ 2 / (A040306 n : ℚ) * (A010476 (n + 1) : ℚ)

end

end A176453.P16690865059926032801

/-! ## A176453.P10142161123461653528

`A010476(n)*A035214(A001316(n))`
-/

namespace A176453.P10142161123461653528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010476 (n + 1) * A035214 (A001316 n).toNat

end

end A176453.P10142161123461653528

/-! ## A176453.P3456637804836894980

`lcm(A010476(n), A040071(A004273(n)))`
-/

namespace A176453.P3456637804836894980
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010476 (n + 1)) (A040071 (A004273 n).toNat)

end

end A176453.P3456637804836894980

/-! ## A176453.P7820181572525054175

`A007318(Δ[A027709(n)])*A010476(n)`
-/

namespace A176453.P7820181572525054175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027709 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (f1 (n + 1) - f1 n).toNat * A010476 (n + 1)

end

end A176453.P7820181572525054175

/-! ## A176453.P15323727658113831180

`A010476(n)*A081604(Δ[A027709(n)])`
-/

namespace A176453.P15323727658113831180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027709 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010476 (n + 1) * A081604 (f1 (n + 1) - f1 n).toNat

end

end A176453.P15323727658113831180

/-! ## A176453.P17084833202273632645

`A010476(n)*A329683(Δ[A027709(n)])`
-/

namespace A176453.P17084833202273632645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027709 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010476 (n + 1) * A329683 (f1 (n + 1) - f1 n).toNat

end

end A176453.P17084833202273632645

/-! ## A176453.P13424440774871378666

`A000038(n)+A134974(n)+A000038(n)²`
-/

namespace A176453.P13424440774871378666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n + (A134974 (n + 1) + A000038 n ^ 2)

end

end A176453.P13424440774871378666

/-! ## A176453.P9072619370758295789

`A380982(n+1)`
-/

namespace A176453.P9072619370758295789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380982 (n + 1 + 1)

end

end A176453.P9072619370758295789

/-! ## A176453.P15630165215004314995

`A010698(n+1)+A010476(n)-A040015(n)`
-/

namespace A176453.P15630165215004314995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010698 (n + 1) + (A010476 (n + 1) - A040015 n)

end

end A176453.P15630165215004314995

/-! ## A176453.P313371527253417072

`A010476(n)*A040001(A016789(n))/A040001(n)`
-/

namespace A176453.P313371527253417072
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010476 (n + 1) * A040001 (A016789 n).toNat : ℚ) / (A040001 n : ℚ)

end

end A176453.P313371527253417072

/-!
# A176458: Decimal expansion of 4+sqrt(17).

The programs for A176458, there is no canonical definition to state claims against.
-/

/-! ## A176458.P17266741110026305605

`A010473(n)*A054977(n)`
-/

namespace A176458.P17266741110026305605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010473 (n + 1) * A054977 n

end

end A176458.P17266741110026305605

/-! ## A176458.P13083518454769251277

`A010473(n)+A000038(n)²`
-/

namespace A176458.P13083518454769251277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010473 (n + 1) + A000038 n ^ 2

end

end A176458.P13083518454769251277

/-! ## A176458.P9642885742556763914

`(A000007(n)+1)*A010473(n)`
-/

namespace A176458.P9642885742556763914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000007 n + 1) * A010473 (n + 1)

end

end A176458.P9642885742556763914

/-! ## A176458.P1268995639224119444

`2*A010473(n)/A040000(n)`
-/

namespace A176458.P1268995639224119444
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A010473 (n + 1) : ℚ) / (A040000 n : ℚ))

end

end A176458.P1268995639224119444

/-! ## A176458.P9568301852174894443

`4/A040002(n)*A010473(n)`
-/

namespace A176458.P9568301852174894443
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 / (A040002 n : ℚ) * (A010473 (n + 1) : ℚ)

end

end A176458.P9568301852174894443

/-! ## A176458.P9787227749054743285

`8+A010473(n)-A040012(n)`
-/

namespace A176458.P9787227749054743285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 + (A010473 (n + 1) - A040012 n)

end

end A176458.P9787227749054743285

/-! ## A176458.P345928415286988836

`12*A010473(n)/A040030(n)`
-/

namespace A176458.P345928415286988836
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  12 * ((A010473 (n + 1) : ℚ) / (A040030 n : ℚ))

end

end A176458.P345928415286988836

/-! ## A176458.P9762532218507561400

`16*A010473(n)/A040056(n)`
-/

namespace A176458.P9762532218507561400
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (16 * A010473 (n + 1) : ℚ) / (A040056 n : ℚ)

end

end A176458.P9762532218507561400

/-! ## A176458.P2204599053184194753

`40/A040380(n)*A010473(n)`
-/

namespace A176458.P2204599053184194753
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  40 / (A040380 n : ℚ) * (A010473 (n + 1) : ℚ)

end

end A176458.P2204599053184194753

/-! ## A176458.P4909922598911790514

`62/A040930(n)*A010473(n)`
-/

namespace A176458.P4909922598911790514
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  62 / (A040930 n : ℚ) * (A010473 (n + 1) : ℚ)

end

end A176458.P4909922598911790514

/-! ## A176458.P9308579144236154927

`A000034(A008458(n))*A010473(n)`
-/

namespace A176458.P9308579144236154927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A008458 n).toNat * A010473 (n + 1)

end

end A176458.P9308579144236154927

/-! ## A176458.P15656286415364711944

`A010473(n)*A014963(A017089(n))`
-/

namespace A176458.P15656286415364711944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010473 (n + 1) * A014963 (A017089 n).toNat

end

end A176458.P15656286415364711944

/-! ## A176458.P14733973209847547526

`A010473(n)*A014963(A017113(n))`
-/

namespace A176458.P14733973209847547526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010473 (n + 1) * A014963 (A017113 n).toNat

end

end A176458.P14733973209847547526

/-!
# A176462: Numbers k such that neither k-1 nor k+1 is prime or semiprime.

The programs for A176462, there is no canonical definition to state claims against.
-/

/-! ## A176462.P14263789277165786215

`A130773(eq[A178334(n), A323162(n+1)])`
-/

namespace A176462.P14263789277165786215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323162 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130773 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A176462.P14263789277165786215

/-! ## A176462.P16697357196174910465

`A199969(2*eq[A178334(n), A323162(n+1)]+2)`
-/

namespace A176462.P16697357196174910465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323162 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199969 (2 * SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2)

end

end A176462.P16697357196174910465

/-! ## A176462.P5900177324755359734

`A057427(n)+2*eq[A178334(n), A323162(n+1)]`
-/

namespace A176462.P5900177324755359734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323162 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + (2 * SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ)

end

end A176462.P5900177324755359734

/-! ## A176462.P12999268671315578449

`A166685(n+2)%A001043(A301695(n))`
-/

namespace A176462.P12999268671315578449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A166685 (n + 2)) (A001043 (A301695 n).toNat)

end

end A176462.P12999268671315578449

/-! ## A176462.P2481595229940329571

`A166685(n+2)-A010816(A093931(n+1))`
-/

namespace A176462.P2481595229940329571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166685 (n + 2) - A010816 (A093931 (n + 1)).toNat

end

end A176462.P2481595229940329571

/-! ## A176462.P1222424310226353006

`A043545(A023187(n+1))*A166685(n+2)`
-/

namespace A176462.P1222424310226353006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043545 (A023187 (n + 1)).toNat * A166685 (n + 2)

end

end A176462.P1222424310226353006

/-! ## A176462.P15239520342524209758

`A166685(n+2)-A010816(A093922(n+1))`
-/

namespace A176462.P15239520342524209758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166685 (n + 2) - A010816 (A093922 (n + 1)).toNat

end

end A176462.P15239520342524209758

/-! ## A176462.P16571922520898822878

`eq[n, A004442(A000267(A180107(n)))]`
-/

namespace A176462.P16571922520898822878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A000267 (A180107 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A176462.P16571922520898822878

/-!
# A176463: Irregular triangle read by rows: T(n,k) = number of Huffman-equivalence classes of ternary trees with 3n+1 leaves and 4k leaves on the bottom level (n>=1, k>=1).

The programs for A176463, there is no canonical definition to state claims against.
-/

/-! ## A176463.P6628037968747727067

`A140997(n)*A140997(A389757(n+4)²)`
-/

namespace A176463.P6628037968747727067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140997 n * A140997 (A389757 (n + 4) ^ 2).toNat

end

end A176463.P6628037968747727067

/-!
# A176464: The positions of primes in A065516.

The programs for A176464, the canonical program `A176464.P12477043484382010831` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176464 has offset 1).

The definition of A176464 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5049 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A176464.P10726822593770750283

`A072000(A272309(1+n))`
-/

namespace A176464.P10726822593770750283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072000 (A272309 (1 + n)).toNat

end

end A176464.P10726822593770750283

namespace A176464

/-- `A072000(A272309(1+n))` -/
def P10726822593770750283.Spec : Prop :=
  ∀ n, P10726822593770750283.a n = A176464 (n + 1)

end A176464

/-! ## A176464.P12477043484382010831

`eq[1, A001222(A065516(1+n))]+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A176464

/-- `eq[1, A001222(A065516(1+n))]+1` -/
def P12477043484382010831.Spec : Prop :=
  ∀ n, (P12477043484382010831.a n : ℤ) = A176464 (n + 1)

theorem P12477043484382010831.correct : P12477043484382010831.Spec := by
  intro n
  simp only [A176464, Nat.add_sub_cancel]

end A176464

/-! ## A176464.P415327649290159249

`eq[2, A300223(A065516(n+1))]+1`
-/

namespace A176464.P415327649290159249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300223 (A065516 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A176464.P415327649290159249

namespace A176464

/-- `eq[2, A300223(A065516(n+1))]+1` -/
def P415327649290159249.Spec : Prop :=
  ∀ n, (P415327649290159249.a n : ℤ) = A176464 (n + 1)

end A176464

/-! ## A176464.P5955322644675113360

`eq[1, A001222(Δ[A001358(n+1)])]+1`
-/

namespace A176464.P5955322644675113360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (f3 (n + 1) - f3 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A176464.P5955322644675113360

namespace A176464

/-- `eq[1, A001222(Δ[A001358(n+1)])]+1` -/
def P5955322644675113360.Spec : Prop :=
  ∀ n, (P5955322644675113360.a n : ℤ) = A176464 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5955322644675113360.correct : P5955322644675113360.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A176464] [A176464.P5955322644675113360.f1, A176464.P5955322644675113360.f3, A176464.P5955322644675113360.f2, A176464.P5955322644675113360.a, A176464.P12477043484382010831.f1, A176464.P12477043484382010831.f2, A176464.P12477043484382010831.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A001358, A001358.P632087320844056370.a, A065516, A065516.P1921636422831940081.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a, A072000, A072000.P3706059858088101648.a]

end A176464

/-! ## A176464.P9544067712641056157

`A058933(A272309(n+1))`
-/

namespace A176464.P9544067712641056157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A272309 (n + 1)).toNat

end

end A176464.P9544067712641056157

namespace A176464

/-- `A058933(A272309(n+1))` -/
def P9544067712641056157.Spec : Prop :=
  ∀ n, P9544067712641056157.a n = A176464 (n + 1)

end A176464

/-! ## A176464.P7431218723483131422

`∑{d}[A272309(n+1), A174956(#)]`
-/

namespace A176464.P7431218723483131422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272309 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A174956 d

end

end A176464.P7431218723483131422

namespace A176464

/-- `∑{d}[A272309(n+1), A174956(#)]` -/
def P7431218723483131422.Spec : Prop :=
  ∀ n, P7431218723483131422.a n = A176464 (n + 1)

end A176464

/-!
# A176467: A symmetrical triangle:q=2;c(n,q)=Product[1 - q^i, {i, 1, n}];t(n,m,q)=A060187(n,m)-c(n,q)/(c(m,q)*c(n-m,q))+1.

The programs for A176467, the canonical program `A176467.P16757025080021930580` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176467 has offset 0).

The definition of A176467 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 719 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A176467.P16757025080021930580

`A060187(n+1)+1-A022166(n)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A176467

/-- `A060187(n+1)+1-A022166(n)` -/
def P16757025080021930580.Spec : Prop :=
  ∀ n, P16757025080021930580.a n = A176467 n

theorem P16757025080021930580.correct : P16757025080021930580.Spec := by
  intro n
  simp only [A176467]

end A176467

/-! ## A176467.P12788646113067011474

`A154695(n)/A271709(n)+1-A022166(n)`
-/

namespace A176467.P12788646113067011474
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A154695 n : ℚ) / (A271709 n : ℚ) + 1 - (A022166 n : ℚ)

end

end A176467.P12788646113067011474

namespace A176467

/-- `A154695(n)/A271709(n)+1-A022166(n)` -/
def P12788646113067011474.Spec : Prop :=
  ∀ n, P12788646113067011474.a n = (A176467 n : ℚ)

end A176467

/-! ## A176467.P2651777304832988359

`(A168551(n)+A168517(n))/2+1-A022166(n)`
-/

namespace A176467.P2651777304832988359
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A168551 n + A168517 n : ℚ) / 2 + (1 - A022166 n : ℚ)

end

end A176467.P2651777304832988359

namespace A176467

/-- `(A168551(n)+A168517(n))/2+1-A022166(n)` -/
def P2651777304832988359.Spec : Prop :=
  ∀ n, P2651777304832988359.a n = (A176467 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2651777304832988359.correct : P2651777304832988359.Spec := by
  sequence_tactic Tactics.unfold_references [A176467] [A176467.P2651777304832988359.a, A176467.P16757025080021930580.a] [A022166, A022166.P334113423595562006.a, A060187, A060187.P2858299442381557721.a, A168517, A168517.P3987419255871127776.a, A168551, A168551.P16251001762095970515.a, A007318, A007318.P11755526479805562006.a, A008292, A008292.P4316933739076784938.a, A141689, A141689.P17765687442390039653.a, A157638, A157638.P4487463188860279648.a, A005329, A005329.P11063078373449312137.a, A014473, A014473.P14186955903002457323.a] {features := ["choose"]}

end A176467

/-! ## A176467.P12618067613434164889

`A256890(n)/A257613(n)*A257612(n)+1-A022166(n)`
-/

namespace A176467.P12618067613434164889
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A256890 n : ℚ) / (A257613 n : ℚ) * (A257612 n : ℚ) + (1 - A022166 n : ℚ)

end

end A176467.P12618067613434164889

namespace A176467

/-- `A256890(n)/A257613(n)*A257612(n)+1-A022166(n)` -/
def P12618067613434164889.Spec : Prop :=
  ∀ n, P12618067613434164889.a n = (A176467 n : ℚ)

end A176467

/-! ## A176467.P15009716055132504136

`A008292(n+1)+A168524(n)-A141696(n+1)+1-A022166(n)`
-/

namespace A176467.P15009716055132504136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008292 (n + 1) + (A168524 n - A141696 (n + 1)) + 1 - A022166 n

end

end A176467.P15009716055132504136

namespace A176467

/-- `A008292(n+1)+A168524(n)-A141696(n+1)+1-A022166(n)` -/
def P15009716055132504136.Spec : Prop :=
  ∀ n, P15009716055132504136.a n = A176467 n

end A176467

/-!
# A176468: A symmetrical triangle:q=3;c(n,q)=Product[1 - q^i, {i, 1, n}];t(n,m,q)=A060187(n,m)-c(n,q)/(c(m,q)*c(n-m,q))+1.

The programs for A176468, the canonical program `A176468.P3050704525356450530` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176468 has offset 0).

The definition of A176468 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 449 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A176468.P3050704525356450530

`A060187(n+1)+1-A022167(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A176468

/-- `A060187(n+1)+1-A022167(n)` -/
def P3050704525356450530.Spec : Prop :=
  ∀ n, P3050704525356450530.a n = A176468 n

theorem P3050704525356450530.correct : P3050704525356450530.Spec := by
  intro n
  simp only [A176468]

end A176468

/-! ## A176468.P4153114519415856242

`A176420(n)+A176467(n)-A176421(n)`
-/

namespace A176468.P4153114519415856242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176420 n + (A176467 n - A176421 n)

end

end A176468.P4153114519415856242

namespace A176468

/-- `A176420(n)+A176467(n)-A176421(n)` -/
def P4153114519415856242.Spec : Prop :=
  ∀ n, P4153114519415856242.a n = A176468 n

end A176468

/-! ## A176468.P6454978969477356854

`A257625(n)/A098355(n)+1-A022167(n)`
-/

namespace A176468.P6454978969477356854
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257625 n : ℚ) / (A098355 n : ℚ) + 1 - (A022167 n : ℚ)

end

end A176468.P6454978969477356854

namespace A176468

/-- `A257625(n)/A098355(n)+1-A022167(n)` -/
def P6454978969477356854.Spec : Prop :=
  ∀ n, P6454978969477356854.a n = (A176468 n : ℚ)

end A176468

/-! ## A176468.P4399311465542165910

`A257612(n)/A137688(n)+1-A022167(n)`
-/

namespace A176468.P4399311465542165910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257612 n : ℚ) / (A137688 n : ℚ) + 1 - (A022167 n : ℚ)

end

end A176468.P4399311465542165910

namespace A176468

/-- `A257612(n)/A137688(n)+1-A022167(n)` -/
def P4399311465542165910.Spec : Prop :=
  ∀ n, P4399311465542165910.a n = (A176468 n : ℚ)

end A176468

/-! ## A176468.P6742139954897726746

`2*A154335(n)-A154336(n)+1-A022167(n)`
-/

namespace A176468.P6742139954897726746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A154335 n - A154336 n + 1 - A022167 n

end

end A176468.P6742139954897726746

namespace A176468

/-- `2*A154335(n)-A154336(n)+1-A022167(n)` -/
def P6742139954897726746.Spec : Prop :=
  ∀ n, P6742139954897726746.a n = A176468 n

/-- Found by the tactic `unfold_references`. -/
theorem P6742139954897726746.correct : P6742139954897726746.Spec := by
  sequence_tactic Tactics.unfold_references [A176468] [A176468.P6742139954897726746.a, A176468.P3050704525356450530.a] [A022167, A022167.P8163767395088102603.a, A060187, A060187.P2858299442381557721.a, A154335, A154335.P1248576058103309358.a, A154336, A154336.P13527652642687108654.a, A008292, A008292.P4316933739076784938.a] {features := []}

end A176468

/-!
# A176469: A symmetrical triangle:q=4;c(n,q)=Product[1 - q^i, {i, 1, n}];t(n,m,q)=A060187(n,m)-c(n,q)/(c(m,q)*c(n-m,q))+1.

The programs for A176469, the canonical program `A176469.P12344556614526809129` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176469 has offset 0).

The definition of A176469 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 363 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A176469.P12344556614526809129

`A060187(n+1)+1-A022168(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A176469

/-- `A060187(n+1)+1-A022168(n)` -/
def P12344556614526809129.Spec : Prop :=
  ∀ n, P12344556614526809129.a n = A176469 n

theorem P12344556614526809129.correct : P12344556614526809129.Spec := by
  intro n
  simp only [A176469]

end A176469

/-! ## A176469.P1957038816899515810

`A022166(n)+A176467(n)-A022168(n)`
-/

namespace A176469.P1957038816899515810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n + (A176467 n - A022168 n)

end

end A176469.P1957038816899515810

namespace A176469

/-- `A022166(n)+A176467(n)-A022168(n)` -/
def P1957038816899515810.Spec : Prop :=
  ∀ n, P1957038816899515810.a n = A176469 n

/-- Found by the tactic `unfold_references`. -/
theorem P1957038816899515810.correct : P1957038816899515810.Spec := by
  sequence_tactic Tactics.unfold_references [A176469] [A176469.P1957038816899515810.a, A176469.P12344556614526809129.a] [A022166, A022166.P334113423595562006.a, A022168, A022168.P11201324017692014771.a, A060187, A060187.P2858299442381557721.a, A176467, A176467.P16757025080021930580.a, A007318, A007318.P11755526479805562006.a, A157638, A157638.P4487463188860279648.a, A005329, A005329.P11063078373449312137.a] {features := ["choose"]}

end A176469

/-! ## A176469.P12713610330164365866

`A176420(n)+A176467(n)-A176422(n)`
-/

namespace A176469.P12713610330164365866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176420 n + (A176467 n - A176422 n)

end

end A176469.P12713610330164365866

namespace A176469

/-- `A176420(n)+A176467(n)-A176422(n)` -/
def P12713610330164365866.Spec : Prop :=
  ∀ n, P12713610330164365866.a n = A176469 n

end A176469

/-! ## A176469.P13990058927682206683

`A176421(n)+A176468(n)-A176422(n)`
-/

namespace A176469.P13990058927682206683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176421 n + (A176468 n - A176422 n)

end

end A176469.P13990058927682206683

namespace A176469

/-- `A176421(n)+A176468(n)-A176422(n)` -/
def P13990058927682206683.Spec : Prop :=
  ∀ n, P13990058927682206683.a n = A176469 n

end A176469

/-! ## A176469.P4501031283237402538

`A060187(n+1)-A004442(A022168(n))`
-/

namespace A176469.P4501031283237402538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060187 (n + 1) - A004442 (A022168 n).toNat

end

end A176469.P4501031283237402538

namespace A176469

/-- `A060187(n+1)-A004442(A022168(n))` -/
def P4501031283237402538.Spec : Prop :=
  ∀ n, P4501031283237402538.a n = A176469 n

end A176469

/-!
# A176470: Primes of the form 5*x^2 - 3*y^2, where x and y are consecutive numbers.

The programs for A176470, the canonical program `A176470.P1022862602826551583` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176470 has offset 1).

The definition of A176470 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 118 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A176470.P706565377970102139

`∩[A107167(n+1), A307028(n+1)]`
-/

namespace A176470.P706565377970102139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107167 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307028 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A176470.P706565377970102139

namespace A176470

/-- `∩[A107167(n+1), A307028(n+1)]` -/
def P706565377970102139.Spec : Prop :=
  ∀ n, (P706565377970102139.a n : ℤ) = A176470 (n + 1)

end A176470

/-! ## A176470.P2639447989719398080

`∩[A141303(n+1), A307028(n+1)]`
-/

namespace A176470.P2639447989719398080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141303 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307028 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A176470.P2639447989719398080

namespace A176470

/-- `∩[A141303(n+1), A307028(n+1)]` -/
def P2639447989719398080.Spec : Prop :=
  ∀ n, (P2639447989719398080.a n : ℤ) = A176470 (n + 1)

end A176470

/-! ## A176470.P1022862602826551583

`p?[∑[4*n]-7]`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A176470

/-- `p?[∑[4*n]-7]` -/
def P1022862602826551583.Spec : Prop :=
  ∀ n, P1022862602826551583.a n = A176470 (n + 1)

theorem P1022862602826551583.correct : P1022862602826551583.Spec := by
  intro n
  simp only [A176470, Nat.add_sub_cancel]

end A176470

/-! ## A176470.P8318872336322958688

`or(1, p?[(n+1)*2*n-7])`
-/

namespace A176470.P8318872336322958688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (2 * n) : ℤ) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A176470.P8318872336322958688

namespace A176470

/-- `or(1, p?[(n+1)*2*n-7])` -/
def P8318872336322958688.Spec : Prop :=
  ∀ n, P8318872336322958688.a n = A176470 (n + 1)

end A176470

/-! ## A176470.P8489959360202372894

`xor(1, p?[(n+1)*2*n-7]-1)`
-/

namespace A176470.P8489959360202372894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (2 * n) : ℤ) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 1)

end

end A176470.P8489959360202372894

namespace A176470

/-- `xor(1, p?[(n+1)*2*n-7]-1)` -/
def P8489959360202372894.Spec : Prop :=
  ∀ n, P8489959360202372894.a n = A176470 (n + 1)

end A176470

/-! ## A176470.P1032161439480112051

`-xor(p?[4*C(n, 2)-7]-1, -1)`
-/

namespace A176470.P1032161439480112051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * Nat.choose n 2 : ℤ) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 1) (-1)

end

end A176470.P1032161439480112051

namespace A176470

/-- `-xor(p?[4*C(n, 2)-7]-1, -1)` -/
def P1032161439480112051.Spec : Prop :=
  ∀ n, P1032161439480112051.a n = A176470 (n + 1)

end A176470

/-! ## A176470.P13395720531269828595

`abs(1-p?[(n+1)*2*n-7])+1`
-/

namespace A176470.P13395720531269828595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (2 * n) : ℤ) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)| + 1

end

end A176470.P13395720531269828595

namespace A176470

/-- `abs(1-p?[(n+1)*2*n-7])+1` -/
def P13395720531269828595.Spec : Prop :=
  ∀ n, P13395720531269828595.a n = A176470 (n + 1)

end A176470

/-! ## A176470.P6964498091032806631

`p?[A000982(n+4)-8]%A018252(n+2)²²`
-/

namespace A176470.P6964498091032806631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 (n + 4) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) ((A018252 (n + 2) ^ 2) ^ 2)

end

end A176470.P6964498091032806631

namespace A176470

/-- `p?[A000982(n+4)-8]%A018252(n+2)²²` -/
def P6964498091032806631.Spec : Prop :=
  ∀ n, P6964498091032806631.a n = A176470 (n + 1)

end A176470

/-! ## A176470.P11012855790816346012

`∩[A040117(n+1), A307028(n+1)]`
-/

namespace A176470.P11012855790816346012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307028 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A176470.P11012855790816346012

namespace A176470

/-- `∩[A040117(n+1), A307028(n+1)]` -/
def P11012855790816346012.Spec : Prop :=
  ∀ n, (P11012855790816346012.a n : ℤ) = A176470 (n + 1)

end A176470

/-! ## A176470.P14539426440393964180

`∩[A106859(n+1), A307028(n+1)]`
-/

namespace A176470.P14539426440393964180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106859 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307028 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A176470.P14539426440393964180

namespace A176470

/-- `∩[A106859(n+1), A307028(n+1)]` -/
def P14539426440393964180.Spec : Prop :=
  ∀ n, (P14539426440393964180.a n : ℤ) = A176470 (n + 1)

end A176470

/-!
# A176473: The coefficients (times n!) of the expansion of the sum {k=1 to Inf.} of Sin(x^n).

The programs for A176473, there is no canonical definition to state claims against.
-/

/-! ## A176473.P2525535512246591558

`∑[A150172(n)]-A258037(A047970(n))`
-/

namespace A176473.P2525535512246591558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A150172 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A258037 (A047970 n).toNat

end

end A176473.P2525535512246591558

/-! ## A176473.P14129826116852291630

`A328310(A006318(n+1))+A070946(n)`
-/

namespace A176473.P14129826116852291630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328310 (A006318 (n + 1)).toNat + A070946 n

end

end A176473.P14129826116852291630

/-!
# A176475: The coefficients (times n!) of the expansion of the sum {k=1 to Inf.} of Tan(x^n).

The programs for A176475, there is no canonical definition to state claims against.
-/

/-! ## A176475.P14969288999401881210

`∑[A007305((n+1)^n)]-1`
-/

namespace A176475.P14969288999401881210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007305 ((n + 1) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A176475.P14969288999401881210

/-! ## A176475.P12562490860585968421

`A209253(∏[∑[2^floor(n/2)]])`
-/

namespace A176475.P12562490860585968421
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209253 (SequenceMachineLib.roundAway (∏ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A176475.P12562490860585968421

/-!
# A176476: Partial sums of A012814.

The programs for A176476, the canonical program `A176476.P7775561646492067395` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176476 has offset 0).

The definition of A176476 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A176476.P3859930484884987842

`ogf(x/(1-6x+9x^2-5x^3+x^4))`
-/

namespace A176476.P3859930484884987842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -6, 9, -5, 1] n

end

end A176476.P3859930484884987842

namespace A176476

/-- `ogf(x/(1-6x+9x^2-5x^3+x^4))` -/
def P3859930484884987842.Spec : Prop :=
  ∀ n, P3859930484884987842.a n = A176476 n

/-- Found by the tactic `generating_function`. -/
theorem P3859930484884987842.correct : P3859930484884987842.Spec := by
  sequence_tactic Tactics.generating_function [A176476] [A176476.P3859930484884987842.a, A176476.P7775561646492067395.a] [] {numerator := [0, 1], denominator := [1, -6, 9, -5, 1], expansion := "program", seeds := 4, shifts := [1, 2, 3, 4], features := []}

end A176476

/-! ## A176476.P7775561646492067395

`6*a(n-1)-9*a(n-2)+5*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=6, a(3)=27`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A176476

/-- `6*a(n-1)-9*a(n-2)+5*a(n-3)-a(n-4)` -/
def P7775561646492067395.Spec : Prop :=
  ∀ n, P7775561646492067395.a n = A176476 n

theorem P7775561646492067395.correct : P7775561646492067395.Spec := by
  intro n
  simp only [A176476]

end A176476

/-! ## A176476.P17931412528572913124

`A012855(n+3)-1`
-/

namespace A176476.P17931412528572913124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012855 (n + 3) - 1

end

end A176476.P17931412528572913124

namespace A176476

/-- `A012855(n+3)-1` -/
def P17931412528572913124.Spec : Prop :=
  ∀ n, P17931412528572913124.a n = A176476 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17931412528572913124.correct : P17931412528572913124.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A176476] [A176476.P17931412528572913124.a, A176476.P7775561646492067395.a] [A012855, A012855.P6186638549755812045.a]

end A176476

/-! ## A176476.P5879706174778737633

`∑[A012814(n)]`
-/

namespace A176476.P5879706174778737633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012814 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176476.P5879706174778737633

namespace A176476

/-- `∑[A012814(n)]` -/
def P5879706174778737633.Spec : Prop :=
  ∀ n, P5879706174778737633.a n = A176476 n

end A176476

/-! ## A176476.P14768758332930148126

`∑[∑[A012781(n)]]`
-/

namespace A176476.P14768758332930148126
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012781 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176476.P14768758332930148126

namespace A176476

/-- `∑[∑[A012781(n)]]` -/
def P14768758332930148126.Spec : Prop :=
  ∀ n, P14768758332930148126.a n = A176476 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14768758332930148126.correct : P14768758332930148126.Spec := by
  sequence_tactic Tactics.window7_closers_references [A176476] [A176476.P14768758332930148126.f2, A176476.P14768758332930148126.f1, A176476.P14768758332930148126.a, A176476.P7775561646492067395.a] [A012781, A012781.P2702030886372314705.a]

end A176476

/-! ## A176476.P3048669277802633063

`A182097(5*n)-1`
-/

namespace A176476.P3048669277802633063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (5 * n) - 1

end

end A176476.P3048669277802633063

namespace A176476

/-- `A182097(5*n)-1` -/
def P3048669277802633063.Spec : Prop :=
  ∀ n, P3048669277802633063.a n = A176476 n

end A176476

/-! ## A176476.P1801868169767558920

`A052954(5*n)-2`
-/

namespace A176476.P1801868169767558920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052954 (5 * n) - 2

end

end A176476.P1801868169767558920

namespace A176476

/-- `A052954(5*n)-2` -/
def P1801868169767558920.Spec : Prop :=
  ∀ n, P1801868169767558920.a n = A176476 n

end A176476

/-! ## A176476.P13875652897140361930

`∑[A000931(5*n+2)]`
-/

namespace A176476.P13875652897140361930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (5 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176476.P13875652897140361930

namespace A176476

/-- `∑[A000931(5*n+2)]` -/
def P13875652897140361930.Spec : Prop :=
  ∀ n, P13875652897140361930.a n = A176476 n

end A176476

/-! ## A176476.P2719109465116810094

`A078027(5*(n+1))-1`
-/

namespace A176476.P2719109465116810094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (5 * (n + 1)) - 1

end

end A176476.P2719109465116810094

namespace A176476

/-- `A078027(5*(n+1))-1` -/
def P2719109465116810094.Spec : Prop :=
  ∀ n, P2719109465116810094.a n = A176476 n

end A176476

/-! ## A176476.P7245031951775074566

`A000931(5*n+3)-1`
-/

namespace A176476.P7245031951775074566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (5 * n + 3) - 1

end

end A176476.P7245031951775074566

namespace A176476

/-- `A000931(5*n+3)-1` -/
def P7245031951775074566.Spec : Prop :=
  ∀ n, P7245031951775074566.a n = A176476 n

end A176476

/-! ## A176476.P7686318552962843764

`∑[∑[A133034(5*(n+1))]]`
-/

namespace A176476.P7686318552962843764
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133034 (5 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176476.P7686318552962843764

namespace A176476

/-- `∑[∑[A133034(5*(n+1))]]` -/
def P7686318552962843764.Spec : Prop :=
  ∀ n, P7686318552962843764.a n = A176476 n

end A176476

/-! ## A176476.P14841922601267470791

`∑[∑[A000931(A016861(n))]]`
-/

namespace A176476.P14841922601267470791
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (A016861 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176476.P14841922601267470791

namespace A176476

/-- `∑[∑[A000931(A016861(n))]]` -/
def P14841922601267470791.Spec : Prop :=
  ∀ n, P14841922601267470791.a n = A176476 n

end A176476

/-! ## A176476.P401085826435087319

`A012772(n)-(A012814(n)+1)`
-/

namespace A176476.P401085826435087319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012772 n - (A012814 n + 1)

end

end A176476.P401085826435087319

namespace A176476

/-- `A012772(n)-(A012814(n)+1)` -/
def P401085826435087319.Spec : Prop :=
  ∀ n, P401085826435087319.a n = A176476 n

end A176476

/-! ## A176476.P2766683578596764938

`A012781(n)+A012864(n)-1`
-/

namespace A176476.P2766683578596764938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012781 n + (A012864 n - 1)

end

end A176476.P2766683578596764938

namespace A176476

/-- `A012781(n)+A012864(n)-1` -/
def P2766683578596764938.Spec : Prop :=
  ∀ n, P2766683578596764938.a n = A176476 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2766683578596764938.correct : P2766683578596764938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A176476] [A176476.P2766683578596764938.a, A176476.P7775561646492067395.a] [A012781, A012781.P2702030886372314705.a, A012864, A012864.P11561687042486611278.a]

end A176476

/-! ## A176476.P15278691026610688926

`∑[∑[A000931(A008706(n)+1)]]`
-/

namespace A176476.P15278691026610688926
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (A008706 n + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176476.P15278691026610688926

namespace A176476

/-- `∑[∑[A000931(A008706(n)+1)]]` -/
def P15278691026610688926.Spec : Prop :=
  ∀ n, P15278691026610688926.a n = A176476 n

end A176476

/-! ## A176476.P45927527711109240

`A127682(A160912(n+1)+2)-1`
-/

namespace A176476.P45927527711109240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127682 (A160912 (n + 1) + 2).toNat - 1

end

end A176476.P45927527711109240

namespace A176476

/-- `A127682(A160912(n+1)+2)-1` -/
def P45927527711109240.Spec : Prop :=
  ∀ n, P45927527711109240.a n = A176476 n

end A176476

/-! ## A176476.P8000767857461142332

`A134816(A131098(n+1)+n)-1`
-/

namespace A176476.P8000767857461142332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134816 (A131098 (n + 1) + (n : ℤ)).toNat - 1

end

end A176476.P8000767857461142332

namespace A176476

/-- `A134816(A131098(n+1)+n)-1` -/
def P8000767857461142332.Spec : Prop :=
  ∀ n, P8000767857461142332.a n = A176476 n

end A176476

/-! ## A176476.P14240227237560307026

`A012814(n)-(1-A078027(A008587(n)))`
-/

namespace A176476.P14240227237560307026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012814 n - (1 - A078027 (A008587 n).toNat)

end

end A176476.P14240227237560307026

namespace A176476

/-- `A012814(n)-(1-A078027(A008587(n)))` -/
def P14240227237560307026.Spec : Prop :=
  ∀ n, P14240227237560307026.a n = A176476 n

end A176476

/-! ## A176476.P2958491032641136630

`Δ[A012814(n)]-(A012493(n)+1)`
-/

namespace A176476.P2958491032641136630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012814 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A012493 n + 1)

end

end A176476.P2958491032641136630

namespace A176476

/-- `Δ[A012814(n)]-(A012493(n)+1)` -/
def P2958491032641136630.Spec : Prop :=
  ∀ n, P2958491032641136630.a n = A176476 n

end A176476

/-!
# A176478: Years in which there are five Saturdays in the month of February.

The programs for A176478, there is no canonical definition to state claims against.
-/

/-! ## A176478.P9747760313756746732

`A224948(n+7)`
-/

namespace A176478.P9747760313756746732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224948 (n + 7)

end

end A176478.P9747760313756746732

/-!
# A176479: a(n) = (n+1)*A001003(n).

The programs for A176479, the canonical program `A176479.P6065574295959308531` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176479 has offset 0).

The definition of A176479 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A176479.P6065574295959308531

`(n+1)*A001003(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A176479

/-- `(n+1)*A001003(n)` -/
def P6065574295959308531.Spec : Prop :=
  ∀ n, P6065574295959308531.a n = A176479 n

theorem P6065574295959308531.correct : P6065574295959308531.Spec := by
  intro n
  simp only [A176479]

end A176479

/-! ## A176479.P8813733834450695028

`A247623(2*n)`
-/

namespace A176479.P8813733834450695028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247623 (2 * n)

end

end A176479.P8813733834450695028

namespace A176479

/-- `A247623(2*n)` -/
def P8813733834450695028.Spec : Prop :=
  ∀ n, P8813733834450695028.a n = A176479 n

end A176479

/-! ## A176479.P2082002057598348928

`ceil(A050146(n+1)/2)`
-/

namespace A176479.P2082002057598348928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A050146 (n + 1) : ℚ) / 2⌉

end

end A176479.P2082002057598348928

namespace A176479

/-- `ceil(A050146(n+1)/2)` -/
def P2082002057598348928.Spec : Prop :=
  ∀ n, P2082002057598348928.a n = A176479 n

end A176479

/-! ## A176479.P16434277739020643347

`ceil(A110110(2*n)/2)`
-/

namespace A176479.P16434277739020643347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A110110 (2 * n) : ℚ) / 2⌉

end

end A176479.P16434277739020643347

namespace A176479

/-- `ceil(A110110(2*n)/2)` -/
def P16434277739020643347.Spec : Prop :=
  ∀ n, P16434277739020643347.a n = A176479 n

end A176479

/-! ## A176479.P13864944495152390414

`abs((n+1)*A080243(n))`
-/

namespace A176479.P13864944495152390414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n + 1 : ℤ) * A080243 n|

end

end A176479.P13864944495152390414

namespace A176479

/-- `abs((n+1)*A080243(n))` -/
def P13864944495152390414.Spec : Prop :=
  ∀ n, P13864944495152390414.a n = A176479 n

end A176479

/-! ## A176479.P10575897178117084149

`(n+1)*A104219(∑[n])`
-/

namespace A176479.P10575897178117084149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A104219 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A176479.P10575897178117084149

namespace A176479

/-- `(n+1)*A104219(∑[n])` -/
def P10575897178117084149.Spec : Prop :=
  ∀ n, P10575897178117084149.a n = A176479 n

end A176479

/-! ## A176479.P7968672445677163134

`(n+1)*A144156(∑[n])`
-/

namespace A176479.P7968672445677163134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A144156 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A176479.P7968672445677163134

namespace A176479

/-- `(n+1)*A144156(∑[n])` -/
def P7968672445677163134.Spec : Prop :=
  ∀ n, P7968672445677163134.a n = A176479 n

end A176479

/-! ## A176479.P18218420264882404339

`(n+1)*A172094(∑[n])`
-/

namespace A176479.P18218420264882404339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A172094 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A176479.P18218420264882404339

namespace A176479

/-- `(n+1)*A172094(∑[n])` -/
def P18218420264882404339.Spec : Prop :=
  ∀ n, P18218420264882404339.a n = A176479 n

end A176479

/-! ## A176479.P1061101169553592396

`(n+1)*A186826(∑[n])`
-/

namespace A176479.P1061101169553592396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A186826 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A176479.P1061101169553592396

namespace A176479

/-- `(n+1)*A186826(∑[n])` -/
def P1061101169553592396.Spec : Prop :=
  ∀ n, P1061101169553592396.a n = A176479 n

end A176479

/-! ## A176479.P8350160980077221399

`record[A247623(A014681(n))]`
-/

namespace A176479.P8350160980077221399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247623 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A176479.P8350160980077221399

namespace A176479

/-- `record[A247623(A014681(n))]` -/
def P8350160980077221399.Spec : Prop :=
  ∀ n, P8350160980077221399.a n = A176479 n

end A176479

/-! ## A176479.P1180849255270679356

`record[A247623(A083220(n))]`
-/

namespace A176479.P1180849255270679356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247623 (A083220 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A176479.P1180849255270679356

namespace A176479

/-- `record[A247623(A083220(n))]` -/
def P1180849255270679356.Spec : Prop :=
  ∀ n, P1180849255270679356.a n = A176479 n

end A176479

/-! ## A176479.P16301550357240457276

`record[A247623(A124625(n))]`
-/

namespace A176479.P16301550357240457276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247623 (A124625 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A176479.P16301550357240457276

namespace A176479

/-- `record[A247623(A124625(n))]` -/
def P16301550357240457276.Spec : Prop :=
  ∀ n, P16301550357240457276.a n = A176479 n

end A176479

/-! ## A176479.P507646765876857232

`A110110(A004277(n))/2`
-/

namespace A176479.P507646765876857232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110110 (A004277 n).toNat : ℚ) / 2

end

end A176479.P507646765876857232

namespace A176479

/-- `A110110(A004277(n))/2` -/
def P507646765876857232.Spec : Prop :=
  ∀ n, P507646765876857232.a n = (A176479 n : ℚ)

end A176479

/-! ## A176479.P10768993230204611063

`A050151(n)+A001003(n)`
-/

namespace A176479.P10768993230204611063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050151 n + A001003 n

end

end A176479.P10768993230204611063

namespace A176479

/-- `A050151(n)+A001003(n)` -/
def P10768993230204611063.Spec : Prop :=
  ∀ n, P10768993230204611063.a n = A176479 n

end A176479

/-! ## A176479.P3498820277277105498

`A001850(n)-A047781(n)`
-/

namespace A176479.P3498820277277105498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001850 n - A047781 n

end

end A176479.P3498820277277105498

namespace A176479

/-- `A001850(n)-A047781(n)` -/
def P3498820277277105498.Spec : Prop :=
  ∀ n, P3498820277277105498.a n = A176479 n

end A176479

/-! ## A176479.P7642138961594692420

`record[A247623(abs(A099254(n)))]`
-/

namespace A176479.P7642138961594692420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247623 |A099254 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A176479.P7642138961594692420

namespace A176479

/-- `record[A247623(abs(A099254(n)))]` -/
def P7642138961594692420.Spec : Prop :=
  ∀ n, P7642138961594692420.a n = A176479 n

end A176479

/-! ## A176479.P3089004305670418536

`A110110(A004273(n)+1)/2`
-/

namespace A176479.P3089004305670418536
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110110 (A004273 n + 1).toNat : ℚ) / 2

end

end A176479.P3089004305670418536

namespace A176479

/-- `A110110(A004273(n)+1)/2` -/
def P3089004305670418536.Spec : Prop :=
  ∀ n, P3089004305670418536.a n = (A176479 n : ℚ)

end A176479

/-! ## A176479.P6506842079800010694

`(n+1)*A011117(A000096(n))`
-/

namespace A176479.P6506842079800010694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A011117 (A000096 n).toNat

end

end A176479.P6506842079800010694

namespace A176479

/-- `(n+1)*A011117(A000096(n))` -/
def P6506842079800010694.Spec : Prop :=
  ∀ n, P6506842079800010694.a n = A176479 n

end A176479

/-! ## A176479.P11852602398243227246

`A001850(n)-A002003(n)/2`
-/

namespace A176479.P11852602398243227246
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001850 n : ℚ) - (A002003 n : ℚ) / 2

end

end A176479.P11852602398243227246

namespace A176479

/-- `A001850(n)-A002003(n)/2` -/
def P11852602398243227246.Spec : Prop :=
  ∀ n, P11852602398243227246.a n = (A176479 n : ℚ)

end A176479

/-! ## A176479.P16136785718020109825

`A110110(2*n)/A040000(n)`
-/

namespace A176479.P16136785718020109825
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110110 (2 * n) : ℚ) / (A040000 n : ℚ)

end

end A176479.P16136785718020109825

namespace A176479

/-- `A110110(2*n)/A040000(n)` -/
def P16136785718020109825.Spec : Prop :=
  ∀ n, P16136785718020109825.a n = (A176479 n : ℚ)

end A176479

/-! ## A176479.P16680940745481541882

`∑{#}[n, C(n+1, #+1)*C(n+#, #)*(-1)^(n-#)*2^#]`
-/

namespace A176479.P16680940745481541882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) (k + 1) * Nat.choose (n + k) k : ℚ) * (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (2 ^ k : ℚ)

end

end A176479.P16680940745481541882

namespace A176479

/-- `∑{#}[n, C(n+1, #+1)*C(n+#, #)*(-1)^(n-#)*2^#]` -/
def P16680940745481541882.Spec : Prop :=
  ∀ n, P16680940745481541882.a n = (A176479 n : ℚ)

end A176479

/-!
# A176480: Triangle: let b(n) = 3*b(n - 1) - 2*b(n - 2) + b(n - 3), then T(n,m) = b(n) - b(m) - b(n - m) + 1.

The programs for A176480, there is no canonical definition to state claims against.
-/

/-! ## A176480.P13375625035021222739

`A227394(A176481(n))`
-/

namespace A176480.P13375625035021222739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227394 (A176481 n).toNat

end

end A176480.P13375625035021222739

/-! ## A176480.P18324715778652919223

`A055570(ceil(sqrt(A174639(n))))`
-/

namespace A176480.P18324715778652919223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055570 ⌈Real.sqrt (A174639 n : ℝ)⌉.toNat

end

end A176480.P18324715778652919223

/-! ## A176480.P12340674503436246418

`A276775(A131235(n))`
-/

namespace A176480.P12340674503436246418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276775 (A131235 n).toNat

end

end A176480.P12340674503436246418

/-! ## A176480.P17150971332786549749

`A352745(A300923(n+1)+1)`
-/

namespace A176480.P17150971332786549749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352745 (A300923 (n + 1) + 1).toNat

end

end A176480.P17150971332786549749

/-!
# A176481: Triangle, read by rows, defined by T(n, k) = b(n) - b(k) - b(n-k) + 2, where b(n) = A001333(n).

The programs for A176481, there is no canonical definition to state claims against.
-/

/-! ## A176481.P18047170341030618177

`A157454(or(6, A174528(n)))`
-/

namespace A176481.P18047170341030618177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157454 (Int.lor 6 (A174528 n)).toNat

end

end A176481.P18047170341030618177

/-! ## A176481.P10492548077255650640

`A007305(A172377(n+1)+2)`
-/

namespace A176481.P10492548077255650640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007305 (A172377 (n + 1) + 2).toNat

end

end A176481.P10492548077255650640

/-!
# A176482: Triangle, read by rows, defined by T(n, k) = b(n) - b(k) - b(n-k) + 1 (see formula section for recurrence for b(n)).

The programs for A176482, there is no canonical definition to state claims against.
-/

/-! ## A176482.P3704928965918873225

`or(1, A176698(A004874(n+1)))`
-/

namespace A176482.P3704928965918873225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A176698 (A004874 (n + 1)).toNat)

end

end A176482.P3704928965918873225

/-! ## A176482.P3795374898763085609

`A045912(n)-A185036(A283674(n))`
-/

namespace A176482.P3795374898763085609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045912 n - A185036 (A283674 n).toNat

end

end A176482.P3795374898763085609

/-! ## A176482.P13670562389054681402

`A045912(n)-A185036(A341014(n))`
-/

namespace A176482.P13670562389054681402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045912 n - A185036 (A341014 n).toNat

end

end A176482.P13670562389054681402

/-! ## A176482.P7846989490534827797

`or(A176698(n), A354993(A176677(n)))`
-/

namespace A176482.P7846989490534827797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A176698 n) (A354993 (A176677 n).toNat)

end

end A176482.P7846989490534827797

/-! ## A176482.P13560599866063774425

`A045912(n)%A003991(A284119(n+1))`
-/

namespace A176482.P13560599866063774425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A045912 n) (A003991 (A284119 (n + 1)).toNat)

end

end A176482.P13560599866063774425

/-!
# A176483: Triangle, read by rows, defined by T(n, k) = b(n) - b(k) - b(n-k) + 1, where b(n) = 5*b(n-1) - 4*b(n-2) + 3*b(n-3) - 2*b(n-4) - b(n-5) and b(0) = 0, b(1) = 1, b(2) = 5, b(3) = 21, b(4) = 88.

The programs for A176483, there is no canonical definition to state claims against.
-/

/-! ## A176483.P11623318799081794038

`A111795(A008459(n))`
-/

namespace A176483.P11623318799081794038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111795 (A008459 n).toNat

end

end A176483.P11623318799081794038

/-! ## A176483.P15691815706110712053

`A028237(A099759(n))`
-/

namespace A176483.P15691815706110712053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028237 (A099759 n).toNat

end

end A176483.P15691815706110712053

/-! ## A176483.P5904442873892319205

`A013914(A143087(n))`
-/

namespace A176483.P5904442873892319205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013914 (A143087 n).toNat

end

end A176483.P5904442873892319205

/-! ## A176483.P11453263373040084428

`A032844(A157221(n))`
-/

namespace A176483.P11453263373040084428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032844 (A157221 n).toNat

end

end A176483.P11453263373040084428

/-! ## A176483.P18138569747079113713

`A054428(A156584(n))`
-/

namespace A176483.P18138569747079113713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054428 (A156584 n).toNat

end

end A176483.P18138569747079113713

/-!
# A176484: Triangle t(n,m) read by rows: t(n,n)= 1, t(n,m) = (-1)^(n+m)*(m+1), 0<=m<n.

The programs for A176484, the canonical program `A176484.P14452982715804649953` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176484 has offset 0).

The definition of A176484 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A176484.P14452982715804649953

`T(n-1,k-1)*T(T(n-1,k+1), 2*T(n-1,k+1))-T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A176484

/-- `T(n-1,k-1)*T(T(n-1,k+1), 2*T(n-1,k+1))-T(n-1,k)` -/
def P14452982715804649953.Spec : Prop :=
  ∀ n, P14452982715804649953.a n = A176484 n

theorem P14452982715804649953.correct : P14452982715804649953.Spec := by
  intro n
  simp only [A176484]

end A176484

/-! ## A176484.P5947243946812159744

`T(n-1,k-1)+(T(n-1,k)-T(n-2,k-1))*col(n)-T(n-1,k)` with `a(0)=1`
-/

namespace A176484.P5947243946812159744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUp a n - SequenceMachineLib.triUp2Left a n) * (SequenceMachineLib.triCol n : ℤ) - SequenceMachineLib.triUp a n

end

end A176484.P5947243946812159744

namespace A176484

/-- `T(n-1,k-1)+(T(n-1,k)-T(n-2,k-1))*col(n)-T(n-1,k)` -/
def P5947243946812159744.Spec : Prop :=
  ∀ n, P5947243946812159744.a n = A176484 n

end A176484

/-! ## A176484.P12266032078756962000

`T(col(n)*T(n-1,k), (col(n)-T(n-1,k))*T(n-1,k))-T(n-1,k)` with `a(0)=1`
-/

namespace A176484.P12266032078756962000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) * SequenceMachineLib.triUp a n) (((SequenceMachineLib.triCol n : ℤ) - SequenceMachineLib.triUp a n) * SequenceMachineLib.triUp a n) - SequenceMachineLib.triUp a n

end

end A176484.P12266032078756962000

namespace A176484

/-- `T(col(n)*T(n-1,k), (col(n)-T(n-1,k))*T(n-1,k))-T(n-1,k)` -/
def P12266032078756962000.Spec : Prop :=
  ∀ n, P12266032078756962000.a n = A176484 n

end A176484

/-! ## A176484.P11885638615808343802

`T(n-1,k-1)-T(row(n)-(col(n)+1), T(T(n-1,k+1), T(n-1,k)))` with `a(0)=1`
-/

namespace A176484.P11885638615808343802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ)) (SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n))

end

end A176484.P11885638615808343802

namespace A176484

/-- `T(n-1,k-1)-T(row(n)-(col(n)+1), T(T(n-1,k+1), T(n-1,k)))` -/
def P11885638615808343802.Spec : Prop :=
  ∀ n, P11885638615808343802.a n = A176484 n

end A176484

/-! ## A176484.P10974143131600490550

`T(n-1,k-1)-T(row(n)-(col(n)+1), T(T(n-1,k-1), T(n-1,k)))` with `a(0)=1`
-/

namespace A176484.P10974143131600490550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ)) (SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUp a n))

end

end A176484.P10974143131600490550

namespace A176484

/-- `T(n-1,k-1)-T(row(n)-(col(n)+1), T(T(n-1,k-1), T(n-1,k)))` -/
def P10974143131600490550.Spec : Prop :=
  ∀ n, P10974143131600490550.a n = A176484 n

end A176484

/-! ## A176484.P13955196156822423562

`T(n-1,k-1)-T(row(n)-(col(n)+1), T(T(n-1,k+1), row(n)))` with `a(0)=1`
-/

namespace A176484.P13955196156822423562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ)) (SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triRow n : ℤ))

end

end A176484.P13955196156822423562

namespace A176484

/-- `T(n-1,k-1)-T(row(n)-(col(n)+1), T(T(n-1,k+1), row(n)))` -/
def P13955196156822423562.Spec : Prop :=
  ∀ n, P13955196156822423562.a n = A176484 n

end A176484

/-! ## A176484.P29118294012156758

`A140756(n*char[comp[∑[n-1]]]+1)`
-/

namespace A176484.P29118294012156758
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140756 (n * (if ∃ j, f1 j = n then 1 else 0) + 1)

end

end A176484.P29118294012156758

namespace A176484

/-- `A140756(n*char[comp[∑[n-1]]]+1)` -/
def P29118294012156758.Spec : Prop :=
  ∀ n, P29118294012156758.a n = A176484 n

end A176484

/-! ## A176484.P17757347284188129105

`A140756(n+1)^(1-char[∑[n-1]])`
-/

namespace A176484.P17757347284188129105
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140756 (n + 1) : ℚ) ^ (1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) : ℤ)

end

end A176484.P17757347284188129105

namespace A176484

/-- `A140756(n+1)^(1-char[∑[n-1]])` -/
def P17757347284188129105.Spec : Prop :=
  ∀ n, P17757347284188129105.a n = (A176484 n : ℚ)

end A176484

/-! ## A176484.P9323666425380832253

`(and(2, comp[∑[n]]+n)-1)*A128227(n)`
-/

namespace A176484.P9323666425380832253
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.land 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n) : ℤ) - 1) * A128227 n

end

end A176484.P9323666425380832253

namespace A176484

/-- `(and(2, comp[∑[n]]+n)-1)*A128227(n)` -/
def P9323666425380832253.Spec : Prop :=
  ∀ n, P9323666425380832253.a n = A176484 n

end A176484

/-! ## A176484.P5109232077813987744

`A097807(n)*A128227(n)`
-/

namespace A176484.P5109232077813987744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A128227 n

end

end A176484.P5109232077813987744

namespace A176484

/-- `A097807(n)*A128227(n)` -/
def P5109232077813987744.Spec : Prop :=
  ∀ n, P5109232077813987744.a n = A176484 n

end A176484

/-! ## A176484.P2246775845418762861

`A140756(n+1)/A051340(n)`
-/

namespace A176484.P2246775845418762861
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140756 (n + 1) : ℚ) / (A051340 n : ℚ)

end

end A176484.P2246775845418762861

namespace A176484

/-- `A140756(n+1)/A051340(n)` -/
def P2246775845418762861.Spec : Prop :=
  ∀ n, P2246775845418762861.a n = (A176484 n : ℚ)

end A176484

/-! ## A176484.P15854032087742807625

`Δ[A057028(n+1)]^(1-char[∑[n-1]])`
-/

namespace A176484.P15854032087742807625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057028 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (1 - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) : ℤ)

end

end A176484.P15854032087742807625

namespace A176484

/-- `Δ[A057028(n+1)]^(1-char[∑[n-1]])` -/
def P15854032087742807625.Spec : Prop :=
  ∀ n, P15854032087742807625.a n = (A176484 n : ℚ)

end A176484

/-!
# A176485: First column of triangle in A176452.

The programs for A176485, there is no canonical definition to state claims against.
-/

/-! ## A176485.P5373404570656365790

`A294775(∑[n+3])`
-/

namespace A176485.P5373404570656365790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294775 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A176485.P5373404570656365790

/-! ## A176485.P11051439129798102677

`A003056(A004251(n))`
-/

namespace A176485.P11051439129798102677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A004251 n).toNat

end

end A176485.P11051439129798102677

/-! ## A176485.P10968534453966230211

`A000196(A085139(n))`
-/

namespace A176485.P10968534453966230211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A085139 n).toNat

end

end A176485.P10968534453966230211

/-! ## A176485.P13447975990520362333

`A000194(A148453(n))`
-/

namespace A176485.P13447975990520362333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A148453 n).toNat

end

end A176485.P13447975990520362333

/-! ## A176485.P9384087349772104036

`A111654(A187044(n))`
-/

namespace A176485.P9384087349772104036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111654 (A187044 n).toNat

end

end A176485.P9384087349772104036

/-!
# A176487: Triangle read by rows: T(n,k) = binomial(n,k) + A008292(n+1,k+1) - 1.

The programs for A176487, the canonical program `A176487.P15728579597324187168` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176487 has offset 0).

The definition of A176487 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008292, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A176487.P15154602381782693585

`2*A141689(C(row(n)+1, 2)+col(n)+1)-1`
-/

namespace A176487.P15154602381782693585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A141689 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + (SequenceMachineLib.triCol n + 1)) - 1

end

end A176487.P15154602381782693585

namespace A176487

/-- `2*A141689(C(row(n)+1, 2)+col(n)+1)-1` -/
def P15154602381782693585.Spec : Prop :=
  ∀ n, P15154602381782693585.a n = A176487 n

end A176487

/-! ## A176487.P15728579597324187168

`C(row(n), col(n))+A008292(C(row(n)+1, 2)+col(n)+1)-1`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A176487

/-- `C(row(n), col(n))+A008292(C(row(n)+1, 2)+col(n)+1)-1` -/
def P15728579597324187168.Spec : Prop :=
  ∀ n, P15728579597324187168.a n = A176487 n

theorem P15728579597324187168.correct : P15728579597324187168.Spec := by
  intro n
  simp only [A176487]

end A176487

/-! ## A176487.P10689551251039020926

`2*A141689(1+n)-1`
-/

namespace A176487.P10689551251039020926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A141689 (1 + n) - 1

end

end A176487.P10689551251039020926

namespace A176487

/-- `2*A141689(1+n)-1` -/
def P10689551251039020926.Spec : Prop :=
  ∀ n, P10689551251039020926.a n = A176487 n

end A176487

/-! ## A176487.P1360335029344090376

`A008292(n+1)+C(row(n), col(n))-1`
-/

namespace A176487.P1360335029344090376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008292 (n + 1) + ((Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) - 1)

end

end A176487.P1360335029344090376

namespace A176487

/-- `A008292(n+1)+C(row(n), col(n))-1` -/
def P1360335029344090376.Spec : Prop :=
  ∀ n, P1360335029344090376.a n = A176487 n

end A176487

/-! ## A176487.P5024915074260981774

`A014473(n)+A008292(n+1)`
-/

namespace A176487.P5024915074260981774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n + A008292 (n + 1)

end

end A176487.P5024915074260981774

namespace A176487

/-- `A014473(n)+A008292(n+1)` -/
def P5024915074260981774.Spec : Prop :=
  ∀ n, P5024915074260981774.a n = A176487 n

end A176487

/-! ## A176487.P7497268243461304304

`A123125(comp[∑[n]])+A014473(n)`
-/

namespace A176487.P7497268243461304304
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123125 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) + A014473 n

end

end A176487.P7497268243461304304

namespace A176487

/-- `A123125(comp[∑[n]])+A014473(n)` -/
def P7497268243461304304.Spec : Prop :=
  ∀ n, P7497268243461304304.a n = A176487 n

end A176487

/-! ## A176487.P16133174643934053673

`A008292(n+1)+A007318(n)-1`
-/

namespace A176487.P16133174643934053673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008292 (n + 1) + (A007318 n - 1)

end

end A176487.P16133174643934053673

namespace A176487

/-- `A008292(n+1)+A007318(n)-1` -/
def P16133174643934053673.Spec : Prop :=
  ∀ n, P16133174643934053673.a n = A176487 n

end A176487

/-! ## A176487.P1144788218855867254

`(A141690(n)+A131060(n))/2`
-/

namespace A176487.P1144788218855867254
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A141690 n + A131060 n : ℚ) / 2

end

end A176487.P1144788218855867254

namespace A176487

/-- `(A141690(n)+A131060(n))/2` -/
def P1144788218855867254.Spec : Prop :=
  ∀ n, P1144788218855867254.a n = (A176487 n : ℚ)

end A176487

/-! ## A176487.P16939004334806204657

`(A176200(n)+A109128(n))/2`
-/

namespace A176487.P16939004334806204657
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176200 n + A109128 n : ℚ) / 2

end

end A176487.P16939004334806204657

namespace A176487

/-- `(A176200(n)+A109128(n))/2` -/
def P16939004334806204657.Spec : Prop :=
  ∀ n, P16939004334806204657.a n = (A176487 n : ℚ)

end A176487

/-! ## A176487.P14410747713178517853

`A176200(n)-2*A290448(n)`
-/

namespace A176487.P14410747713178517853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176200 n - 2 * A290448 n

end

end A176487.P14410747713178517853

namespace A176487

/-- `A176200(n)-2*A290448(n)` -/
def P14410747713178517853.Spec : Prop :=
  ∀ n, P14410747713178517853.a n = A176487 n

end A176487

/-! ## A176487.P11500613316658966427

`floor(A007318(n)+A176200(n)/2)`
-/

namespace A176487.P11500613316658966427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007318 n : ℚ) + (A176200 n : ℚ) / 2⌋

end

end A176487.P11500613316658966427

namespace A176487

/-- `floor(A007318(n)+A176200(n)/2)` -/
def P11500613316658966427.Spec : Prop :=
  ∀ n, P11500613316658966427.a n = A176487 n

end A176487

/-! ## A176487.P9490273243507426003

`A176492(n)+A007318(n)-A176491(n)`
-/

namespace A176487.P9490273243507426003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176492 n + A007318 n - A176491 n

end

end A176487.P9490273243507426003

namespace A176487

/-- `A176492(n)+A007318(n)-A176491(n)` -/
def P9490273243507426003.Spec : Prop :=
  ∀ n, P9490273243507426003.a n = A176487 n

end A176487

/-! ## A176487.P2648973378938212150

`A176490(n)+A007318(n)-A060187(n+1)`
-/

namespace A176487.P2648973378938212150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176490 n + A007318 n - A060187 (n + 1)

end

end A176487.P2648973378938212150

namespace A176487

/-- `A176490(n)+A007318(n)-A060187(n+1)` -/
def P2648973378938212150.Spec : Prop :=
  ∀ n, P2648973378938212150.a n = A176487 n

end A176487

/-! ## A176487.P1223446698387184990

`A176491(n)+A008292(n+1)-A176490(n)`
-/

namespace A176487.P1223446698387184990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176491 n + A008292 (n + 1) - A176490 n

end

end A176487.P1223446698387184990

namespace A176487

/-- `A176491(n)+A008292(n+1)-A176490(n)` -/
def P1223446698387184990.Spec : Prop :=
  ∀ n, P1223446698387184990.a n = A176487 n

end A176487

/-!
# A176488: Triangle T(n,k) = A008292(n+1,k+1) + A176487(n,k) - 1, 0<=k<=n.

The programs for A176488, the canonical program `A176488.P13849974014666011081` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176488 has offset 0).

The definition of A176488 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008292, A176487, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A176488.P13849974014666011081

`A008292(C(row(n)+1, 2)+col(n)+1)+A176487(C(row(n)+1, 2)+col(n))-1`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A176488

/-- `A008292(C(row(n)+1, 2)+col(n)+1)+A176487(C(row(n)+1, 2)+col(n))-1` -/
def P13849974014666011081.Spec : Prop :=
  ∀ n, P13849974014666011081.a n = A176488 n

theorem P13849974014666011081.correct : P13849974014666011081.Spec := by
  intro n
  simp only [A176488]

end A176488

/-! ## A176488.P5213123199040244171

`A176200(n)+A014473(n)`
-/

namespace A176488.P5213123199040244171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176200 n + A014473 n

end

end A176488.P5213123199040244171

namespace A176488

/-- `A176200(n)+A014473(n)` -/
def P5213123199040244171.Spec : Prop :=
  ∀ n, P5213123199040244171.a n = A176488 n

end A176488

/-! ## A176488.P5101811528732484625

`A007318(n)+A176200(n)-1`
-/

namespace A176488.P5101811528732484625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A176200 n - 1)

end

end A176488.P5101811528732484625

namespace A176488

/-- `A007318(n)+A176200(n)-1` -/
def P5101811528732484625.Spec : Prop :=
  ∀ n, P5101811528732484625.a n = A176488 n

end A176488

/-! ## A176488.P1863898054016953517

`A109128(n)+A141690(n)-1`
-/

namespace A176488.P1863898054016953517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109128 n + (A141690 n - 1)

end

end A176488.P1863898054016953517

namespace A176488

/-- `A109128(n)+A141690(n)-1` -/
def P1863898054016953517.Spec : Prop :=
  ∀ n, P1863898054016953517.a n = A176488 n

end A176488

/-! ## A176488.P6020262973203154896

`A176204(n)+1-A141690(n)`
-/

namespace A176488.P6020262973203154896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176204 n + (1 - A141690 n)

end

end A176488.P6020262973203154896

namespace A176488

/-- `A176204(n)+1-A141690(n)` -/
def P6020262973203154896.Spec : Prop :=
  ∀ n, P6020262973203154896.a n = A176488 n

end A176488

/-! ## A176488.P9024737782975822299

`A028326(n)+A141690(n)-2`
-/

namespace A176488.P9024737782975822299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n + (A141690 n - 2)

end

end A176488.P9024737782975822299

namespace A176488

/-- `A028326(n)+A141690(n)-2` -/
def P9024737782975822299.Spec : Prop :=
  ∀ n, P9024737782975822299.a n = A176488 n

end A176488

/-! ## A176488.P12578221667663158257

`A141690(n)+2*A014473(n)`
-/

namespace A176488.P12578221667663158257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141690 n + 2 * A014473 n

end

end A176488.P12578221667663158257

namespace A176488

/-- `A141690(n)+2*A014473(n)` -/
def P12578221667663158257.Spec : Prop :=
  ∀ n, P12578221667663158257.a n = A176488 n

end A176488

/-! ## A176488.P16981360175083453081

`2*A176487(n)-A007318(n)`
-/

namespace A176488.P16981360175083453081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A176487 n - A007318 n

end

end A176488.P16981360175083453081

namespace A176488

/-- `2*A176487(n)-A007318(n)` -/
def P16981360175083453081.Spec : Prop :=
  ∀ n, P16981360175083453081.a n = A176488 n

end A176488

/-! ## A176488.P16283110384825306106

`(A176204(n)+A109128(n))/2`
-/

namespace A176488.P16283110384825306106
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176204 n + A109128 n : ℚ) / 2

end

end A176488.P16283110384825306106

namespace A176488

/-- `(A176204(n)+A109128(n))/2` -/
def P16283110384825306106.Spec : Prop :=
  ∀ n, P16283110384825306106.a n = (A176488 n : ℚ)

end A176488

/-! ## A176488.P6460385359607037294

`A176492(n)+A176487(n)-A176491(n)`
-/

namespace A176488.P6460385359607037294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176492 n + A176487 n - A176491 n

end

end A176488.P6460385359607037294

namespace A176488

/-- `A176492(n)+A176487(n)-A176491(n)` -/
def P6460385359607037294.Spec : Prop :=
  ∀ n, P6460385359607037294.a n = A176488 n

end A176488

/-! ## A176488.P5796765121029873745

`A176492(n)+A008292(n+1)-A176490(n)`
-/

namespace A176488.P5796765121029873745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176492 n + A008292 (n + 1) - A176490 n

end

end A176488.P5796765121029873745

namespace A176488

/-- `A176492(n)+A008292(n+1)-A176490(n)` -/
def P5796765121029873745.Spec : Prop :=
  ∀ n, P5796765121029873745.a n = A176488 n

end A176488

/-! ## A176488.P8174942849953673427

`A176490(n)+A176487(n)-A060187(n+1)`
-/

namespace A176488.P8174942849953673427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176490 n + A176487 n - A060187 (n + 1)

end

end A176488.P8174942849953673427

namespace A176488

/-- `A176490(n)+A176487(n)-A060187(n+1)` -/
def P8174942849953673427.Spec : Prop :=
  ∀ n, P8174942849953673427.a n = A176488 n

end A176488

/-! ## A176488.P10990601438713541531

`A176491(n)+A008292(n+1)-A060187(n+1)`
-/

namespace A176488.P10990601438713541531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176491 n + A008292 (n + 1) - A060187 (n + 1)

end

end A176488.P10990601438713541531

namespace A176488

/-- `A176491(n)+A008292(n+1)-A060187(n+1)` -/
def P10990601438713541531.Spec : Prop :=
  ∀ n, P10990601438713541531.a n = A176488 n

end A176488

/-!
# A176489: Triangle T(n,k) = A176487(n,k)+A176488(n,k)-1 read by rows 0<=k<=n.

The programs for A176489, the canonical program `A176489.P1397157500870737628` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176489 has offset 0).

The definition of A176489 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A176487, A176488, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A176489.P1397157500870737628

`A176487(C(row(n)+1, 2)+col(n))+A176488(C(row(n)+1, 2)+col(n))-1`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A176489

/-- `A176487(C(row(n)+1, 2)+col(n))+A176488(C(row(n)+1, 2)+col(n))-1` -/
def P1397157500870737628.Spec : Prop :=
  ∀ n, P1397157500870737628.a n = A176489 n

theorem P1397157500870737628.correct : P1397157500870737628.Spec := by
  intro n
  simp only [A176489]

end A176489

/-! ## A176489.P16225985188862991390

`A176487(n)+A176488(n)-1`
-/

namespace A176489.P16225985188862991390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176487 n + (A176488 n - 1)

end

end A176489.P16225985188862991390

namespace A176489

/-- `A176487(n)+A176488(n)-1` -/
def P16225985188862991390.Spec : Prop :=
  ∀ n, P16225985188862991390.a n = A176489 n

end A176489

/-! ## A176489.P8826419244259247

`A141696(n+1)+A131061(n)-1`
-/

namespace A176489.P8826419244259247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141696 (n + 1) + (A131061 n - 1)

end

end A176489.P8826419244259247

namespace A176489

/-- `A141696(n+1)+A131061(n)-1` -/
def P8826419244259247.Spec : Prop :=
  ∀ n, P8826419244259247.a n = A176489 n

end A176489

/-! ## A176489.P14066475218223573982

`2*A176488(n)-A008292(n+1)`
-/

namespace A176489.P14066475218223573982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A176488 n - A008292 (n + 1)

end

end A176489.P14066475218223573982

namespace A176489

/-- `2*A176488(n)-A008292(n+1)` -/
def P14066475218223573982.Spec : Prop :=
  ∀ n, P14066475218223573982.a n = A176489 n

end A176489

/-! ## A176489.P13627440748333445036

`A131060(n)+A176204(n)-A176487(n)`
-/

namespace A176489.P13627440748333445036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131060 n + (A176204 n - A176487 n)

end

end A176489.P13627440748333445036

namespace A176489

/-- `A131060(n)+A176204(n)-A176487(n)` -/
def P13627440748333445036.Spec : Prop :=
  ∀ n, P13627440748333445036.a n = A176489 n

end A176489

/-! ## A176489.P12949888494087567622

`A176204(n)+A176487(n)-A141690(n)`
-/

namespace A176489.P12949888494087567622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176204 n + (A176487 n - A141690 n)

end

end A176489.P12949888494087567622

namespace A176489

/-- `A176204(n)+A176487(n)-A141690(n)` -/
def P12949888494087567622.Spec : Prop :=
  ∀ n, P12949888494087567622.a n = A176489 n

end A176489

/-! ## A176489.P5125333085023549735

`A109128(n)+A176204(n)-A008292(n+1)`
-/

namespace A176489.P5125333085023549735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109128 n + (A176204 n - A008292 (n + 1))

end

end A176489.P5125333085023549735

namespace A176489

/-- `A109128(n)+A176204(n)-A008292(n+1)` -/
def P5125333085023549735.Spec : Prop :=
  ∀ n, P5125333085023549735.a n = A176489 n

end A176489

/-! ## A176489.P16431562554702397841

`A176492(n)+A176487(n)-A060187(n+1)`
-/

namespace A176489.P16431562554702397841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176492 n + A176487 n - A060187 (n + 1)

end

end A176489.P16431562554702397841

namespace A176489

/-- `A176492(n)+A176487(n)-A060187(n+1)` -/
def P16431562554702397841.Spec : Prop :=
  ∀ n, P16431562554702397841.a n = A176489 n

end A176489

/-! ## A176489.P7258475056393783037

`A141696(n+1)+A008586(A014473(n))`
-/

namespace A176489.P7258475056393783037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141696 (n + 1) + A008586 (A014473 n).toNat

end

end A176489.P7258475056393783037

namespace A176489

/-- `A141696(n+1)+A008586(A014473(n))` -/
def P7258475056393783037.Spec : Prop :=
  ∀ n, P7258475056393783037.a n = A176489 n

end A176489

/-! ## A176489.P17849974508464888827

`A141696(n+1)+A004442(A131061(n))`
-/

namespace A176489.P17849974508464888827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141696 (n + 1) + A004442 (A131061 n).toNat

end

end A176489.P17849974508464888827

namespace A176489

/-- `A141696(n+1)+A004442(A131061(n))` -/
def P17849974508464888827.Spec : Prop :=
  ∀ n, P17849974508464888827.a n = A176489 n

end A176489

/-!
# A176490: Triangle T(n,k) = A008292(n+1,k+1) + A060187(n+1,k+1)- 1 read along rows 0<=k<=n.

The programs for A176490, the canonical program `A176490.P10640837429419099208` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176490 has offset 0).

The definition of A176490 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008292, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A176490.P10640837429419099208

`A008292(C(row(n)+1, 2)+col(n)+1)+A060187(C(row(n)+1, 2)+col(n)+1)-1`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A176490

/-- `A008292(C(row(n)+1, 2)+col(n)+1)+A060187(C(row(n)+1, 2)+col(n)+1)-1` -/
def P10640837429419099208.Spec : Prop :=
  ∀ n, P10640837429419099208.a n = A176490 n

theorem P10640837429419099208.correct : P10640837429419099208.Spec := by
  intro n
  simp only [A176490]

end A176490

/-! ## A176490.P13412981079541467444

`2*A154334(n)-1`
-/

namespace A176490.P13412981079541467444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A154334 n - 1

end

end A176490.P13412981079541467444

namespace A176490

/-- `2*A154334(n)-1` -/
def P13412981079541467444.Spec : Prop :=
  ∀ n, P13412981079541467444.a n = A176490 n

end A176490

/-! ## A176490.P7289976170640180140

`A176491(n)-A014473(n)`
-/

namespace A176490.P7289976170640180140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176491 n - A014473 n

end

end A176490.P7289976170640180140

namespace A176490

/-- `A176491(n)-A014473(n)` -/
def P7289976170640180140.Spec : Prop :=
  ∀ n, P7289976170640180140.a n = A176490 n

end A176490

/-! ## A176490.P12458757930786799534

`A176487(n)+A060187(n+1)-A007318(n)`
-/

namespace A176490.P12458757930786799534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176487 n + A060187 (n + 1) - A007318 n

end

end A176490.P12458757930786799534

namespace A176490

/-- `A176487(n)+A060187(n+1)-A007318(n)` -/
def P12458757930786799534.Spec : Prop :=
  ∀ n, P12458757930786799534.a n = A176490 n

end A176490

/-! ## A176490.P11493250314166069264

`A176491(n)+A008292(n+1)-A176487(n)`
-/

namespace A176490.P11493250314166069264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176491 n + A008292 (n + 1) - A176487 n

end

end A176490.P11493250314166069264

namespace A176490

/-- `A176491(n)+A008292(n+1)-A176487(n)` -/
def P11493250314166069264.Spec : Prop :=
  ∀ n, P11493250314166069264.a n = A176490 n

end A176490

/-! ## A176490.P12761414670135792953

`A176492(n)+A008292(n+1)-A176488(n)`
-/

namespace A176490.P12761414670135792953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176492 n + A008292 (n + 1) - A176488 n

end

end A176490.P12761414670135792953

namespace A176490

/-- `A176492(n)+A008292(n+1)-A176488(n)` -/
def P12761414670135792953.Spec : Prop :=
  ∀ n, P12761414670135792953.a n = A176490 n

end A176490

/-! ## A176490.P5387324623777010322

`A176492(n)+A060187(n+1)-A176491(n)`
-/

namespace A176490.P5387324623777010322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176492 n + A060187 (n + 1) - A176491 n

end

end A176490.P5387324623777010322

namespace A176490

/-- `A176492(n)+A060187(n+1)-A176491(n)` -/
def P5387324623777010322.Spec : Prop :=
  ∀ n, P5387324623777010322.a n = A176490 n

end A176490

/-! ## A176490.P737084536994934021

`A168523(n)+A014473(n)`
-/

namespace A176490.P737084536994934021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168523 n + A014473 n

end

end A176490.P737084536994934021

namespace A176490

/-- `A168523(n)+A014473(n)` -/
def P737084536994934021.Spec : Prop :=
  ∀ n, P737084536994934021.a n = A176490 n

end A176490

/-! ## A176490.P1085016687270900663

`A007318(n)+A168523(n)-1`
-/

namespace A176490.P1085016687270900663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A168523 n - 1)

end

end A176490.P1085016687270900663

namespace A176490

/-- `A007318(n)+A168523(n)-1` -/
def P1085016687270900663.Spec : Prop :=
  ∀ n, P1085016687270900663.a n = A176490 n

end A176490

/-! ## A176490.P16854734515441608370

`A176560(n)+A176491(n)-A176561(n)`
-/

namespace A176490.P16854734515441608370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176560 n + A176491 n - A176561 n

end

end A176490.P16854734515441608370

namespace A176490

/-- `A176560(n)+A176491(n)-A176561(n)` -/
def P16854734515441608370.Spec : Prop :=
  ∀ n, P16854734515441608370.a n = A176490 n

end A176490

/-!
# A176491: Triangle T(n,k) = binomial(n,k) + A176490(n,k) - 1 read along rows 0<=k<=n.

The programs for A176491, the canonical program `A176491.P691799222938170806` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176491 has offset 0).

The definition of A176491 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A176490, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A176491.P691799222938170806

`C(row(n), col(n))+A176490(C(row(n)+1, 2)+col(n))-1`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A176491

/-- `C(row(n), col(n))+A176490(C(row(n)+1, 2)+col(n))-1` -/
def P691799222938170806.Spec : Prop :=
  ∀ n, P691799222938170806.a n = A176491 n

theorem P691799222938170806.correct : P691799222938170806.Spec := by
  intro n
  simp only [A176491]

end A176491

/-! ## A176491.P8870911265399511112

`A176490(n)+A014473(n)`
-/

namespace A176491.P8870911265399511112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176490 n + A014473 n

end

end A176491.P8870911265399511112

namespace A176491

/-- `A176490(n)+A014473(n)` -/
def P8870911265399511112.Spec : Prop :=
  ∀ n, P8870911265399511112.a n = A176491 n

end A176491

/-! ## A176491.P4897305671057494960

`A007318(n)+A176490(n)-1`
-/

namespace A176491.P4897305671057494960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A176490 n - 1)

end

end A176491.P4897305671057494960

namespace A176491

/-- `A007318(n)+A176490(n)-1` -/
def P4897305671057494960.Spec : Prop :=
  ∀ n, P4897305671057494960.a n = A176491 n

end A176491

/-! ## A176491.P10434701455936732581

`A176492(n)+A007318(n)-A176487(n)`
-/

namespace A176491.P10434701455936732581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176492 n + A007318 n - A176487 n

end

end A176491.P10434701455936732581

namespace A176491

/-- `A176492(n)+A007318(n)-A176487(n)` -/
def P10434701455936732581.Spec : Prop :=
  ∀ n, P10434701455936732581.a n = A176491 n

end A176491

/-! ## A176491.P156519911050498759

`A176492(n)+A176487(n)-A176488(n)`
-/

namespace A176491.P156519911050498759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176492 n + A176487 n - A176488 n

end

end A176491.P156519911050498759

namespace A176491

/-- `A176492(n)+A176487(n)-A176488(n)` -/
def P156519911050498759.Spec : Prop :=
  ∀ n, P156519911050498759.a n = A176491 n

end A176491

/-! ## A176491.P17726286644385831714

`A176490(n)+A176487(n)-A008292(n+1)`
-/

namespace A176491.P17726286644385831714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176490 n + A176487 n - A008292 (n + 1)

end

end A176491.P17726286644385831714

namespace A176491

/-- `A176490(n)+A176487(n)-A008292(n+1)` -/
def P17726286644385831714.Spec : Prop :=
  ∀ n, P17726286644385831714.a n = A176491 n

end A176491

/-! ## A176491.P6146377662352112709

`A176492(n)+A060187(n+1)-A176490(n)`
-/

namespace A176491.P6146377662352112709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176492 n + A060187 (n + 1) - A176490 n

end

end A176491.P6146377662352112709

namespace A176491

/-- `A176492(n)+A060187(n+1)-A176490(n)` -/
def P6146377662352112709.Spec : Prop :=
  ∀ n, P6146377662352112709.a n = A176491 n

end A176491

/-! ## A176491.P13756456862960733175

`A109128(n)+A168523(n)-1`
-/

namespace A176491.P13756456862960733175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109128 n + (A168523 n - 1)

end

end A176491.P13756456862960733175

namespace A176491

/-- `A109128(n)+A168523(n)-1` -/
def P13756456862960733175.Spec : Prop :=
  ∀ n, P13756456862960733175.a n = A176491 n

end A176491

/-! ## A176491.P7578836433214330737

`A028326(n)+A168523(n)-2`
-/

namespace A176491.P7578836433214330737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n + (A168523 n - 2)

end

end A176491.P7578836433214330737

namespace A176491

/-- `A028326(n)+A168523(n)-2` -/
def P7578836433214330737.Spec : Prop :=
  ∀ n, P7578836433214330737.a n = A176491 n

end A176491

/-! ## A176491.P18082429501303444444

`A176561(n)+A176490(n)-A176560(n)`
-/

namespace A176491.P18082429501303444444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176561 n + A176490 n - A176560 n

end

end A176491.P18082429501303444444

namespace A176491

/-- `A176561(n)+A176490(n)-A176560(n)` -/
def P18082429501303444444.Spec : Prop :=
  ∀ n, P18082429501303444444.a n = A176491 n

end A176491

/-!
# A176492: Triangle T(n,k) = A176491(n,k) + A008292(n+1,k+1) - 1 read along rows 0<=k<=n.

The programs for A176492, the canonical program `A176492.P12321422718995569691` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176492 has offset 0).

The definition of A176492 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008292, A176491, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A176492.P12321422718995569691

`A176491(C(row(n)+1, 2)+col(n))+A008292(C(row(n)+1, 2)+col(n)+1)-1`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A176492

/-- `A176491(C(row(n)+1, 2)+col(n))+A008292(C(row(n)+1, 2)+col(n)+1)-1` -/
def P12321422718995569691.Spec : Prop :=
  ∀ n, P12321422718995569691.a n = A176492 n

theorem P12321422718995569691.correct : P12321422718995569691.Spec := by
  intro n
  simp only [A176492]

end A176492

/-! ## A176492.P10145561954000579806

`A141690(n)+A178122(n)-1`
-/

namespace A176492.P10145561954000579806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141690 n + (A178122 n - 1)

end

end A176492.P10145561954000579806

namespace A176492

/-- `A141690(n)+A178122(n)-1` -/
def P10145561954000579806.Spec : Prop :=
  ∀ n, P10145561954000579806.a n = A176492 n

end A176492

/-! ## A176492.P3385916666378355456

`A176487(n)+A176490(n)-1`
-/

namespace A176492.P3385916666378355456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176487 n + (A176490 n - 1)

end

end A176492.P3385916666378355456

namespace A176492

/-- `A176487(n)+A176490(n)-1` -/
def P3385916666378355456.Spec : Prop :=
  ∀ n, P3385916666378355456.a n = A176492 n

end A176492

/-! ## A176492.P9949782768231809383

`A008292(n+1)+A176491(n)-1`
-/

namespace A176492.P9949782768231809383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008292 (n + 1) + (A176491 n - 1)

end

end A176492.P9949782768231809383

namespace A176492

/-- `A008292(n+1)+A176491(n)-1` -/
def P9949782768231809383.Spec : Prop :=
  ∀ n, P9949782768231809383.a n = A176492 n

end A176492

/-! ## A176492.P449874093743637211

`A060187(n+1)+A176488(n)-1`
-/

namespace A176492.P449874093743637211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060187 (n + 1) + (A176488 n - 1)

end

end A176492.P449874093743637211

namespace A176492

/-- `A060187(n+1)+A176488(n)-1` -/
def P449874093743637211.Spec : Prop :=
  ∀ n, P449874093743637211.a n = A176492 n

end A176492

/-! ## A176492.P18222849983953657397

`A176491(n)+A176487(n)-A007318(n)`
-/

namespace A176492.P18222849983953657397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176491 n + A176487 n - A007318 n

end

end A176492.P18222849983953657397

namespace A176492

/-- `A176491(n)+A176487(n)-A007318(n)` -/
def P18222849983953657397.Spec : Prop :=
  ∀ n, P18222849983953657397.a n = A176492 n

end A176492

/-! ## A176492.P10107434312234086935

`A176490(n)+A176489(n)-A176488(n)`
-/

namespace A176492.P10107434312234086935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176490 n + A176489 n - A176488 n

end

end A176492.P10107434312234086935

namespace A176492

/-- `A176490(n)+A176489(n)-A176488(n)` -/
def P10107434312234086935.Spec : Prop :=
  ∀ n, P10107434312234086935.a n = A176492 n

end A176492

/-! ## A176492.P7549365361832013320

`A176490(n)+A176488(n)-A008292(n+1)`
-/

namespace A176492.P7549365361832013320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176490 n + A176488 n - A008292 (n + 1)

end

end A176492.P7549365361832013320

namespace A176492

/-- `A176490(n)+A176488(n)-A008292(n+1)` -/
def P7549365361832013320.Spec : Prop :=
  ∀ n, P7549365361832013320.a n = A176492 n

end A176492

/-! ## A176492.P14021735271226655252

`A176491(n)+A176490(n)-A060187(n+1)`
-/

namespace A176492.P14021735271226655252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176491 n + A176490 n - A060187 (n + 1)

end

end A176492.P14021735271226655252

namespace A176492

/-- `A176491(n)+A176490(n)-A060187(n+1)` -/
def P14021735271226655252.Spec : Prop :=
  ∀ n, P14021735271226655252.a n = A176492 n

end A176492

/-! ## A176492.P11516183149806867320

`A168524(n)+3*A014473(n)`
-/

namespace A176492.P11516183149806867320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168524 n + 3 * A014473 n

end

end A176492.P11516183149806867320

namespace A176492

/-- `A168524(n)+3*A014473(n)` -/
def P11516183149806867320.Spec : Prop :=
  ∀ n, P11516183149806867320.a n = A176492 n

end A176492

/-!
# A176493: A091137(n)/(n+1).

The programs for A176493, the canonical program `A176493.P3138652312455790460` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176493 has offset 0).

The definition of A176493 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A091137, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A176493.P727744373029735095

`A174727(n)/A027760(n+1)`
-/

namespace A176493.P727744373029735095
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174727 n : ℚ) / (A027760 (n + 1) : ℚ)

end

end A176493.P727744373029735095

namespace A176493

/-- `A174727(n)/A027760(n+1)` -/
def P727744373029735095.Spec : Prop :=
  ∀ n, P727744373029735095.a n = (A176493 n : ℚ)

end A176493

/-! ## A176493.P3138652312455790460

`A091137(n)/(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A176493

/-- `A091137(n)/(n+1)` -/
def P3138652312455790460.Spec : Prop :=
  ∀ n, P3138652312455790460.a n = (A176493 n : ℚ)

end A176493

/-! ## A176493.P8001237261848432971

`n!*A363596(n)`
-/

namespace A176493.P8001237261848432971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A363596 n

end

end A176493.P8001237261848432971

namespace A176493

/-- `n!*A363596(n)` -/
def P8001237261848432971.Spec : Prop :=
  ∀ n, P8001237261848432971.a n = A176493 n

end A176493

/-! ## A176493.P9895307854140795221

`A000142(n)*A363596(n)`
-/

namespace A176493.P9895307854140795221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A363596 n

end

end A176493.P9895307854140795221

namespace A176493

/-- `A000142(n)*A363596(n)` -/
def P9895307854140795221.Spec : Prop :=
  ∀ n, P9895307854140795221.a n = A176493 n

end A176493

/-! ## A176493.P1968022264449132402

`∏[A141056(n)]/(n+1)`
-/

namespace A176493.P1968022264449132402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141056 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A176493.P1968022264449132402

namespace A176493

/-- `∏[A141056(n)]/(n+1)` -/
def P1968022264449132402.Spec : Prop :=
  ∀ n, P1968022264449132402.a n = (A176493 n : ℚ)

end A176493

/-! ## A176493.P1727174918433988794

`A165313(∑[n+1])/(n+1)`
-/

namespace A176493.P1727174918433988794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165313 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / (n + 1 : ℚ)

end

end A176493.P1727174918433988794

namespace A176493

/-- `A165313(∑[n+1])/(n+1)` -/
def P1727174918433988794.Spec : Prop :=
  ∀ n, P1727174918433988794.a n = (A176493 n : ℚ)

end A176493

/-!
# A176494: Least m >= 1 for which |2^m - prime(n)| is prime.

The programs for A176494, there is no canonical definition to state claims against.
-/

/-! ## A176494.P6888240031505522989

`A252168(A006254(n+1))`
-/

namespace A176494.P6888240031505522989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252168 (A006254 (n + 1)).toNat

end

end A176494.P6888240031505522989

/-! ## A176494.P15593812366542757891

`A338199(A296936(n+1))`
-/

namespace A176494.P15593812366542757891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338199 (A296936 (n + 1)).toNat

end

end A176494.P15593812366542757891

/-! ## A176494.P14758465968610748477

`A325498(A379367(n+1))`
-/

namespace A176494.P14758465968610748477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325498 (A379367 (n + 1)).toNat

end

end A176494.P14758465968610748477

/-!
# A176495: Primes of the form 3^(3*k)+2.

The programs for A176495, there is no canonical definition to state claims against.
-/

/-! ## A176495.P15272039977234400804

`A168607(3*lt[A013598(3*n), 3])`
-/

namespace A176495.P15272039977234400804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013598 (3 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168607 (3 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A176495.P15272039977234400804

/-!
# A176496: a(n) = Sum_{k=1..n} 2^nonprime(k).

The programs for A176496, the canonical program `A176496.P3468510325933949683` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176496 has offset 1).

The definition of A176496 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A176496.P3468510325933949683

`a(n-1)+2^A018252(n+1)` with `a(0)=2`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A176496

/-- `a(n-1)+2^A018252(n+1)` -/
def P3468510325933949683.Spec : Prop :=
  ∀ n, P3468510325933949683.a n = (A176496 (n + 1) : ℚ)

end A176496

/-! ## A176496.P2247646201836417834

`∑[2^lt[∑{p}[n, #], n]]`
-/

namespace A176496.P2247646201836417834
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), p

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => f2 j < f4 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176496.P2247646201836417834

namespace A176496

/-- `∑[2^lt[∑{p}[n, #], n]]` -/
def P2247646201836417834.Spec : Prop :=
  ∀ n, (P2247646201836417834.a n : ℤ) = A176496 (n + 1)

end A176496

/-! ## A176496.P2289206244049230806

`∑[2^Δ[A051349(n)]]`
-/

namespace A176496.P2289206244049230806
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (f2 (n + 1) - f2 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176496.P2289206244049230806

namespace A176496

/-- `∑[2^Δ[A051349(n)]]` -/
def P2289206244049230806.Spec : Prop :=
  ∀ n, P2289206244049230806.a n = (A176496 (n + 1) : ℚ)

end A176496

/-! ## A176496.P4355223337701104122

`∑[2^comp[A047814(n)]]`
-/

namespace A176496.P4355223337701104122
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047814 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176496.P4355223337701104122

namespace A176496

/-- `∑[2^comp[A047814(n)]]` -/
def P4355223337701104122.Spec : Prop :=
  ∀ n, (P4355223337701104122.a n : ℤ) = A176496 (n + 1)

end A176496

/-! ## A176496.P16332049060318707822

`∑[2^comp[A330421(n)]]`
-/

namespace A176496.P16332049060318707822
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330421 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176496.P16332049060318707822

namespace A176496

/-- `∑[2^comp[A330421(n)]]` -/
def P16332049060318707822.Spec : Prop :=
  ∀ n, (P16332049060318707822.a n : ℤ) = A176496 (n + 1)

end A176496

/-! ## A176496.P1959685918795543210

`∑[2^A018252(1+n)]`
-/

namespace A176496.P1959685918795543210
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A018252 (1 + n) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176496.P1959685918795543210

namespace A176496

/-- `∑[2^A018252(1+n)]` -/
def P1959685918795543210.Spec : Prop :=
  ∀ n, P1959685918795543210.a n = (A176496 (n + 1) : ℚ)

end A176496

/-! ## A176496.P5717214950970265455

`∑[2^A141468(n+2)]`
-/

namespace A176496.P5717214950970265455
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A141468 (n + 2) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176496.P5717214950970265455

namespace A176496

/-- `∑[2^A141468(n+2)]` -/
def P5717214950970265455.Spec : Prop :=
  ∀ n, P5717214950970265455.a n = (A176496 (n + 1) : ℚ)

end A176496

/-! ## A176496.P13173385725684377611

`∑[2^A222307(Δ[n²])]`
-/

namespace A176496.P13173385725684377611
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A222307 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176496.P13173385725684377611

namespace A176496

/-- `∑[2^A222307(Δ[n²])]` -/
def P13173385725684377611.Spec : Prop :=
  ∀ n, P13173385725684377611.a n = (A176496 (n + 1) : ℚ)

end A176496

/-! ## A176496.P13167462002184165574

`A073718(n)+a(n-1)` with `a(0)=2`
-/

namespace A176496.P13167462002184165574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A073718 n + a (n - 1)

end

end A176496.P13167462002184165574

namespace A176496

/-- `A073718(n)+a(n-1)` -/
def P13167462002184165574.Spec : Prop :=
  ∀ n, P13167462002184165574.a n = A176496 (n + 1)

end A176496

/-! ## A176496.P11208351639464476589

`∑[2^comp[A006530(n+1)]]+1`
-/

namespace A176496.P11208351639464476589
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A176496.P11208351639464476589

namespace A176496

/-- `∑[2^comp[A006530(n+1)]]+1` -/
def P11208351639464476589.Spec : Prop :=
  ∀ n, (P11208351639464476589.a n : ℤ) = A176496 (n + 1)

end A176496

/-! ## A176496.P13993794695171213

`∑[2^comp[A014963(n+1)]]+1`
-/

namespace A176496.P13993794695171213
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A176496.P13993794695171213

namespace A176496

/-- `∑[2^comp[A014963(n+1)]]+1` -/
def P13993794695171213.Spec : Prop :=
  ∀ n, (P13993794695171213.a n : ℤ) = A176496 (n + 1)

end A176496

/-! ## A176496.P13319111335533241718

`∑[2^comp[A020639(n+1)]]+1`
-/

namespace A176496.P13319111335533241718
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A176496.P13319111335533241718

namespace A176496

/-- `∑[2^comp[A020639(n+1)]]+1` -/
def P13319111335533241718.Spec : Prop :=
  ∀ n, (P13319111335533241718.a n : ℤ) = A176496 (n + 1)

end A176496

/-! ## A176496.P292244082773866565

`∑[2^(comp[record[A000010(n+1)]]+1)]`
-/

namespace A176496.P292244082773866565
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176496.P292244082773866565

namespace A176496

/-- `∑[2^(comp[record[A000010(n+1)]]+1)]` -/
def P292244082773866565.Spec : Prop :=
  ∀ n, (P292244082773866565.a n : ℤ) = A176496 (n + 1)

end A176496

/-! ## A176496.P17242732128663279514

`∑[2^(comp[A000040(n+1)-1]+1)]`
-/

namespace A176496.P17242732128663279514
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176496.P17242732128663279514

namespace A176496

/-- `∑[2^(comp[A000040(n+1)-1]+1)]` -/
def P17242732128663279514.Spec : Prop :=
  ∀ n, (P17242732128663279514.a n : ℤ) = A176496 (n + 1)

end A176496

/-! ## A176496.P12689045654764532389

`∑[2^(comp[eq[1, A001222(n+1)]]+1)]`
-/

namespace A176496.P12689045654764532389
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176496.P12689045654764532389

namespace A176496

/-- `∑[2^(comp[eq[1, A001222(n+1)]]+1)]` -/
def P12689045654764532389.Spec : Prop :=
  ∀ n, (P12689045654764532389.a n : ℤ) = A176496 (n + 1)

end A176496

/-! ## A176496.P10807278882650219116

`∑[A000079(A018252(n+1))]`
-/

namespace A176496.P10807278882650219116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A018252 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176496.P10807278882650219116

namespace A176496

/-- `∑[A000079(A018252(n+1))]` -/
def P10807278882650219116.Spec : Prop :=
  ∀ n, P10807278882650219116.a n = A176496 (n + 1)

end A176496

/-! ## A176496.P2060609348495699013

`∑[A048656(A007821(n+1))]`
-/

namespace A176496.P2060609348495699013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048656 (A007821 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176496.P2060609348495699013

namespace A176496

/-- `∑[A048656(A007821(n+1))]` -/
def P2060609348495699013.Spec : Prop :=
  ∀ n, P2060609348495699013.a n = A176496 (n + 1)

end A176496

/-! ## A176496.P11900946990962675272

`∑[A000079(A141468(n+2))]`
-/

namespace A176496.P11900946990962675272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A141468 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176496.P11900946990962675272

namespace A176496

/-- `∑[A000079(A141468(n+2))]` -/
def P11900946990962675272.Spec : Prop :=
  ∀ n, P11900946990962675272.a n = A176496 (n + 1)

end A176496

/-! ## A176496.P13146186173279651608

`∑[A011782(A018252(n+1)+1)]`
-/

namespace A176496.P13146186173279651608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A018252 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A176496.P13146186173279651608

namespace A176496

/-- `∑[A011782(A018252(n+1)+1)]` -/
def P13146186173279651608.Spec : Prop :=
  ∀ n, P13146186173279651608.a n = A176496 (n + 1)

end A176496

/-! ## A176496.P9612286222075384837

`∑[A000225(comp[A006530(n+1)])+1]+1`
-/

namespace A176496.P9612286222075384837
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A176496.P9612286222075384837

namespace A176496

/-- `∑[A000225(comp[A006530(n+1)])+1]+1` -/
def P9612286222075384837.Spec : Prop :=
  ∀ n, P9612286222075384837.a n = A176496 (n + 1)

end A176496

/-!
# A176497: a(n) is the cardinality of the "Cross Set" which is the subset of distinct resistances that can be produced by a circuit of n unit resistors using only series or parallel combinations which cannot be decomposed as a single unit resistor in either series or parallel with a circuit of n-1 unit resistors.

The programs for A176497, there is no canonical definition to state claims against.
-/

/-! ## A176497.P5092267613387320195

`A048211(n+1)%A048211(n^floor(atan(n)))`
-/

namespace A176497.P5092267613387320195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048211 (n + 1)) (A048211 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ))).toNat)

end

end A176497.P5092267613387320195

/-! ## A176497.P4480779866237075773

`A048211(n+1)%A048211(A028310(n))`
-/

namespace A176497.P4480779866237075773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048211 (n + 1)) (A048211 (A028310 n).toNat)

end

end A176497.P4480779866237075773

/-!
# A176499: Haros-Farey sequence whose argument is the Fibonacci number; Farey(m) where m = Fibonacci(n + 1).

The programs for A176499, the canonical program `A176499.P11961058461514971734` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A176499 has offset 1).

The definition of A176499 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A176499.P11961058461514971734

`A005728(A000045(n+2))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A176499

/-- `A005728(A000045(n+2))` -/
def P11961058461514971734.Spec : Prop :=
  ∀ n, P11961058461514971734.a n = A176499 (n + 1)

theorem P11961058461514971734.correct : P11961058461514971734.Spec := by
  intro n
  simp only [A176499, Nat.add_sub_cancel]

end A176499

/-! ## A176499.P3940679213373811787

`(A176500(n+1)+3)/2`
-/

namespace A176499.P3940679213373811787
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176500 (n + 1) + 3 : ℚ) / 2

end

end A176499.P3940679213373811787

namespace A176499

/-- `(A176500(n+1)+3)/2` -/
def P3940679213373811787.Spec : Prop :=
  ∀ n, P3940679213373811787.a n = (A176499 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3940679213373811787.correct : P3940679213373811787.Spec := by
  sequence_tactic Tactics.unfold_references [A176499] [A176499.P3940679213373811787.a, A176499.P11961058461514971734.a] [A000045, A000045.P1633355882836688186.a, A005728, A005728.P12032251568510858139.a, A176500, A176500.P10455789036156632366.a, A002088, A002088.P11293466613211840242.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a] {features := []}

end A176499

/-! ## A176499.P16242253893992875689

`Δ[A178717(n+1)/2]+1`
-/

namespace A176499.P16242253893992875689
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178717 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A176499.P16242253893992875689

namespace A176499

/-- `Δ[A178717(n+1)/2]+1` -/
def P16242253893992875689.Spec : Prop :=
  ∀ n, P16242253893992875689.a n = (A176499 (n + 1) : ℚ)

end A176499

/-! ## A176499.P10500229917513435063

`A002088(record[A058071(n)])+1`
-/

namespace A176499.P10500229917513435063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058071 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat + 1

end

end A176499.P10500229917513435063

namespace A176499

/-- `A002088(record[A058071(n)])+1` -/
def P10500229917513435063.Spec : Prop :=
  ∀ n, P10500229917513435063.a n = A176499 (n + 1)

end A176499

/-! ## A176499.P14657713233136863041

`A002088(record[A247309(n)])+1`
-/

namespace A176499.P14657713233136863041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247309 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat + 1

end

end A176499.P14657713233136863041

namespace A176499

/-- `A002088(record[A247309(n)])+1` -/
def P14657713233136863041.Spec : Prop :=
  ∀ n, P14657713233136863041.a n = A176499 (n + 1)

end A176499

