import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C050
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
import Seq.B001.C011
import Seq.B001.C012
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
import Seq.B005.C003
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
import SequenceMachineLib.Triangle
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold
import Tactics.Generated.unfold_grind_references
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A373400: Numbers k such that the k-th maximal run of composite numbers has length different from all prior maximal runs. Sorted positions of first appearances in A176246 (or A046933 shifted).

The programs for A373400, there is no canonical definition to state claims against.
-/

/-! ## A373400.P4006124563021058461

`A038664(A014321(n+1))-1`
-/

namespace A373400.P4006124563021058461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038664 (A014321 (n + 1)).toNat - 1

end

end A373400.P4006124563021058461

/-! ## A373400.P15717388389350578071

`A073051(A014321(n+1))`
-/

namespace A373400.P15717388389350578071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073051 (A014321 (n + 1)).toNat

end

end A373400.P15717388389350578071

/-! ## A373400.P6614592130274474254

`eq[A056926(n), A274121(n+1)]`
-/

namespace A373400.P6614592130274474254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274121 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373400.P6614592130274474254

/-! ## A373400.P8560868795599533325

`∑[A131702(n+1)+1]`
-/

namespace A373400.P8560868795599533325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131702 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373400.P8560868795599533325

/-! ## A373400.P13794216064095105270

`A000720(A335366(n+2)-1)`
-/

namespace A373400.P13794216064095105270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A335366 (n + 2) - 1).toNat

end

end A373400.P13794216064095105270

/-!
# A373401: Least k such that the k-th maximal antirun of prime numbers > 3 has length n. Position of first appearance of n in A027833. The sequence ends if no such antirun exists.

The programs for A373401, there is no canonical definition to state claims against.
-/

/-! ## A373401.P8114809280035504530

`fo[A027833(n+1)-1]+1`
-/

namespace A373401.P8114809280035504530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027833 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A373401.P8114809280035504530

/-!
# A373402: Numbers k such that the k-th maximal antirun of prime numbers > 3 has length different from all prior maximal antiruns. Sorted list of positions of first appearances in A027833.

The programs for A373402, there is no canonical definition to state claims against.
-/

/-! ## A373402.P7356127936154336695

`record[A373401(A027833(n+1))]`
-/

namespace A373402.P7356127936154336695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373401 (A027833 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373402.P7356127936154336695

/-! ## A373402.P17289349508059108314

`eq[0, 1-char[A373401(n+1)]]`
-/

namespace A373402.P17289349508059108314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373401 (n + 1)

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A373402.P17289349508059108314

/-! ## A373402.P4810025405162165237

`comp[comp[A373401(n+1)]%A164203(n+2)]`
-/

namespace A373402.P4810025405162165237
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373401 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) (A164203 (n + 2))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A373402.P4810025405162165237

/-!
# A373403: Length of the n-th maximal antirun of composite numbers differing by more than one.

The programs for A373403, the canonical program `A373403.P4292012826288602854` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373403 has offset 1).

The definition of A373403 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7542 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373403.P4292012826288602854

`runs[p?[A107286(n)]]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373403

/-- `runs[p?[A107286(n)]]` -/
def P4292012826288602854.Spec : Prop :=
  ∀ n, (P4292012826288602854.a n : ℤ) = A373403 (n + 1)

theorem P4292012826288602854.correct : P4292012826288602854.Spec := by
  intro n
  simp only [A373403, Nat.add_sub_cancel]

end A373403

/-! ## A373403.P8399440813849900191

`runs[A053543(n+1)]`
-/

namespace A373403.P8399440813849900191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053543 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373403.P8399440813849900191

namespace A373403

/-- `runs[A053543(n+1)]` -/
def P8399440813849900191.Spec : Prop :=
  ∀ n, (P8399440813849900191.a n : ℤ) = A373403 (n + 1)

end A373403

/-! ## A373403.P15782668718736955008

`runs[A056608(1+n)]`
-/

namespace A373403.P15782668718736955008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056608 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373403.P15782668718736955008

namespace A373403

/-- `runs[A056608(1+n)]` -/
def P15782668718736955008.Spec : Prop :=
  ∀ n, (P15782668718736955008.a n : ℤ) = A373403 (n + 1)

end A373403

/-! ## A373403.P1992690232803013333

`runs[A361121(n+1)]`
-/

namespace A373403.P1992690232803013333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361121 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373403.P1992690232803013333

namespace A373403

/-- `runs[A361121(n+1)]` -/
def P1992690232803013333.Spec : Prop :=
  ∀ n, (P1992690232803013333.a n : ℤ) = A373403 (n + 1)

end A373403

/-! ## A373403.P9406885676824633644

`runs[A181923(n+2)]`
-/

namespace A373403.P9406885676824633644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181923 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373403.P9406885676824633644

namespace A373403

/-- `runs[A181923(n+2)]` -/
def P9406885676824633644.Spec : Prop :=
  ∀ n, (P9406885676824633644.a n : ℤ) = A373403 (n + 1)

end A373403

/-! ## A373403.P5570895934329418566

`runs[A163751(n+3)]`
-/

namespace A373403.P5570895934329418566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163751 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373403.P5570895934329418566

namespace A373403

/-- `runs[A163751(n+3)]` -/
def P5570895934329418566.Spec : Prop :=
  ∀ n, (P5570895934329418566.a n : ℤ) = A373403 (n + 1)

end A373403

/-! ## A373403.P7919972506663472709

`runs[p?[A063918(n+1)]]`
-/

namespace A373403.P7919972506663472709
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063918 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373403.P7919972506663472709

namespace A373403

/-- `runs[p?[A063918(n+1)]]` -/
def P7919972506663472709.Spec : Prop :=
  ∀ n, (P7919972506663472709.a n : ℤ) = A373403 (n + 1)

end A373403

/-! ## A373403.P1801317154891844963

`runs[p?[A074828(n+1)]]`
-/

namespace A373403.P1801317154891844963
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074828 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373403.P1801317154891844963

namespace A373403

/-- `runs[p?[A074828(n+1)]]` -/
def P1801317154891844963.Spec : Prop :=
  ∀ n, (P1801317154891844963.a n : ℤ) = A373403 (n + 1)

end A373403

/-! ## A373403.P17318728092505783673

`runs[char[A336407(n+1)]]`
-/

namespace A373403.P17318728092505783673
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336407 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373403.P17318728092505783673

namespace A373403

/-- `runs[char[A336407(n+1)]]` -/
def P17318728092505783673.Spec : Prop :=
  ∀ n, (P17318728092505783673.a n : ℤ) = A373403 (n + 1)

end A373403

/-! ## A373403.P1674397783595621070

`runs[fp[A375929(n+1)]]`
-/

namespace A373403.P1674397783595621070
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375929 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373403.P1674397783595621070

namespace A373403

/-- `runs[fp[A375929(n+1)]]` -/
def P1674397783595621070.Spec : Prop :=
  ∀ n, (P1674397783595621070.a n : ℤ) = A373403 (n + 1)

end A373403

/-! ## A373403.P16272908353348336570

`runs[char[A065855(2*n+1)]]`
-/

namespace A373403.P16272908353348336570
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065855 (2 * n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373403.P16272908353348336570

namespace A373403

/-- `runs[char[A065855(2*n+1)]]` -/
def P16272908353348336570.Spec : Prop :=
  ∀ n, (P16272908353348336570.a n : ℤ) = A373403 (n + 1)

end A373403

/-! ## A373403.P8764497791079469680

`runs[char[A375929(2*n+1)]]`
-/

namespace A373403.P8764497791079469680
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375929 (2 * n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373403.P8764497791079469680

namespace A373403

/-- `runs[char[A375929(2*n+1)]]` -/
def P8764497791079469680.Spec : Prop :=
  ∀ n, (P8764497791079469680.a n : ℤ) = A373403 (n + 1)

end A373403

/-! ## A373403.P14377532852131282782

`runs[A118663(n+1)]`
-/

namespace A373403.P14377532852131282782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118663 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373403.P14377532852131282782

namespace A373403

/-- `runs[A118663(n+1)]` -/
def P14377532852131282782.Spec : Prop :=
  ∀ n, (P14377532852131282782.a n : ℤ) = A373403 (n + 1)

end A373403

/-! ## A373403.P14949403235408027448

`runs[Δ[A163296(n+3)]]`
-/

namespace A373403.P14949403235408027448
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163296 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373403.P14949403235408027448

namespace A373403

/-- `runs[Δ[A163296(n+3)]]` -/
def P14949403235408027448.Spec : Prop :=
  ∀ n, (P14949403235408027448.a n : ℤ) = A373403 (n + 1)

end A373403

/-! ## A373403.P12437303643505382969

`runs[A241845(n+2)]`
-/

namespace A373403.P12437303643505382969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241845 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373403.P12437303643505382969

namespace A373403

/-- `runs[A241845(n+2)]` -/
def P12437303643505382969.Spec : Prop :=
  ∀ n, (P12437303643505382969.a n : ℤ) = A373403 (n + 1)

end A373403

/-!
# A373404: Sum of the n-th maximal antirun of composite numbers differing by more than one.

The programs for A373404, the canonical program `A373404.P14596251374124951270` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373404 has offset 1).

The definition of A373404 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7542 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373404.P14596251374124951270

`(A005381(n+1)-A373403(n+1))*A373403(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373404

/-- `(A005381(n+1)-A373403(n+1))*A373403(n+1)` -/
def P14596251374124951270.Spec : Prop :=
  ∀ n, P14596251374124951270.a n = A373404 (n + 1)

theorem P14596251374124951270.correct : P14596251374124951270.Spec := by
  intro n
  simp only [A373404, Nat.add_sub_cancel]

end A373404

/-! ## A373404.P11230678079959376382

`runs[A111655(n+1)%2]`
-/

namespace A373404.P11230678079959376382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A111655 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373404.P11230678079959376382

namespace A373404

/-- `runs[A111655(n+1)%2]` -/
def P11230678079959376382.Spec : Prop :=
  ∀ n, (P11230678079959376382.a n : ℤ) = A373404 (n + 1)

end A373404

/-! ## A373404.P5521202311310914602

`runs[A256244(A111655(n+1))]`
-/

namespace A373404.P5521202311310914602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256244 (A111655 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373404.P5521202311310914602

namespace A373404

/-- `runs[A256244(A111655(n+1))]` -/
def P5521202311310914602.Spec : Prop :=
  ∀ n, (P5521202311310914602.a n : ℤ) = A373404 (n + 1)

end A373404

/-!
# A373405: Sum of the n-th maximal antirun of odd primes differing by more than two.

The programs for A373405, the canonical program `A373405.P15328104760004499897` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373405 has offset 1).

The definition of A373405 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 205 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373405.P15328104760004499897

`Δ[A034387(A124588(n+1))]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A373405

/-- `Δ[A034387(A124588(n+1))]` -/
def P15328104760004499897.Spec : Prop :=
  ∀ n, P15328104760004499897.a n = A373405 (n + 1)

theorem P15328104760004499897.correct : P15328104760004499897.Spec := by
  intro n
  simp only [A373405, Nat.add_sub_cancel]

end A373405

/-! ## A373405.P4803431540682997943

`Δ[A007504(A179269(3*n+1)^A283820(n+1))]`
-/

namespace A373405.P4803431540682997943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (SequenceMachineLib.roundAway ((A179269 (3 * n + 1) : ℚ) ^ (A283820 (n + 1) : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373405.P4803431540682997943

namespace A373405

/-- `Δ[A007504(A179269(3*n+1)^A283820(n+1))]` -/
def P4803431540682997943.Spec : Prop :=
  ∀ n, P4803431540682997943.a n = A373405 (n + 1)

end A373405

/-!
# A373406: Sum of the n-th maximal run of odd primes differing by two.

The programs for A373406, the canonical program `A373406.P16577841641406595213` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373406 has offset 1).

The definition of A373406 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8366 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373406.P16577841641406595213

`A104280(n+1)²-A104279(n+1)²`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A373406

/-- `A104280(n+1)²-A104279(n+1)²` -/
def P16577841641406595213.Spec : Prop :=
  ∀ n, P16577841641406595213.a n = A373406 (n + 1)

theorem P16577841641406595213.correct : P16577841641406595213.Spec := by
  intro n
  simp only [A373406, Nat.add_sub_cancel]

end A373406

/-! ## A373406.P5776549319386926053

`Δ[A034387(A067774(n+1))]`
-/

namespace A373406.P5776549319386926053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (A067774 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373406.P5776549319386926053

namespace A373406

/-- `Δ[A034387(A067774(n+1))]` -/
def P5776549319386926053.Spec : Prop :=
  ∀ n, P5776549319386926053.a n = A373406 (n + 1)

end A373406

/-!
# A373408: Minimum of the n-th maximal antirun of squarefree numbers differing by more than one.

The programs for A373408, the canonical program `A373408.P18165017305102231708` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373408 has offset 1).

The definition of A373408 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8068 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373408.P6165771117861601500

`A007674(n)+a(A000038(n))` with `a(0)=1`
-/

namespace A373408.P6165771117861601500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007674 n + a (A000038 n).toNat

end

end A373408.P6165771117861601500

namespace A373408

/-- `A007674(n)+a(A000038(n))` -/
def P6165771117861601500.Spec : Prop :=
  ∀ n, P6165771117861601500.a n = A373408 (n + 1)

end A373408

/-! ## A373408.P18165017305102231708

`record[A007913(n+1)-A105570(n)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A373408

/-- `record[A007913(n+1)-A105570(n)]` -/
def P18165017305102231708.Spec : Prop :=
  ∀ n, P18165017305102231708.a n = A373408 (n + 1)

theorem P18165017305102231708.correct : P18165017305102231708.Spec := by
  intro n
  simp only [A373408, Nat.add_sub_cancel]

end A373408

/-! ## A373408.P18321705939597856822

`record[A007947(n+1)-A105570(n)]`
-/

namespace A373408.P18321705939597856822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) - A105570 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373408.P18321705939597856822

namespace A373408

/-- `record[A007947(n+1)-A105570(n)]` -/
def P18321705939597856822.Spec : Prop :=
  ∀ n, P18321705939597856822.a n = A373408 (n + 1)

end A373408

/-! ## A373408.P16366248558444835984

`record[A003967(n+1)-A105570(n)]`
-/

namespace A373408.P16366248558444835984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003967 (n + 1) - A105570 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373408.P16366248558444835984

namespace A373408

/-- `record[A003967(n+1)-A105570(n)]` -/
def P16366248558444835984.Spec : Prop :=
  ∀ n, P16366248558444835984.a n = A373408 (n + 1)

end A373408

/-! ## A373408.P3244259071950196230

`record[A007913(A105587(n))]`
-/

namespace A373408.P3244259071950196230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A105587 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373408.P3244259071950196230

namespace A373408

/-- `record[A007913(A105587(n))]` -/
def P3244259071950196230.Spec : Prop :=
  ∀ n, P3244259071950196230.a n = A373408 (n + 1)

end A373408

/-! ## A373408.P10759167484237818771

`eq[n, A285734(2*n+1)]+1`
-/

namespace A373408.P10759167484237818771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285734 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373408.P10759167484237818771

namespace A373408

/-- `eq[n, A285734(2*n+1)]+1` -/
def P10759167484237818771.Spec : Prop :=
  ∀ n, (P10759167484237818771.a n : ℤ) = A373408 (n + 1)

end A373408

/-! ## A373408.P9923981816325859971

`lt[A285735(2*n+1), n+2]+1`
-/

namespace A373408.P9923981816325859971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285735 (2 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A373408.P9923981816325859971

namespace A373408

/-- `lt[A285735(2*n+1), n+2]+1` -/
def P9923981816325859971.Spec : Prop :=
  ∀ n, (P9923981816325859971.a n : ℤ) = A373408 (n + 1)

end A373408

/-! ## A373408.P2200358774848535867

`record[(n+1)/∏{e}[n²+n, #]]`
-/

namespace A373408.P2200358774848535867
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373408.P2200358774848535867

namespace A373408

/-- `record[(n+1)/∏{e}[n²+n, #]]` -/
def P2200358774848535867.Spec : Prop :=
  ∀ n, P2200358774848535867.a n = (A373408 (n + 1) : ℚ)

end A373408

/-! ## A373408.P10118535782341051535

`lt[(1-n)², ∏{p}[n²-n, #]]`
-/

namespace A373408.P10118535782341051535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - (n : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A373408.P10118535782341051535

namespace A373408

/-- `lt[(1-n)², ∏{p}[n²-n, #]]` -/
def P10118535782341051535.Spec : Prop :=
  ∀ n, (P10118535782341051535.a n : ℤ) = A373408 (n + 1)

end A373408

/-! ## A373408.P8890464325044088067

`lt[A389072(A103505(n)), n]`
-/

namespace A373408.P8890464325044088067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389072 (A103505 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A373408.P8890464325044088067

namespace A373408

/-- `lt[A389072(A103505(n)), n]` -/
def P8890464325044088067.Spec : Prop :=
  ∀ n, (P8890464325044088067.a n : ℤ) = A373408 (n + 1)

end A373408

/-!
# A373409: Length of the n-th maximal antirun of nonsquarefree numbers differing by more than one.

The programs for A373409, there is no canonical definition to state claims against.
-/

/-! ## A373409.P17583348168535161750

`Δ[comp[A243348(4+n)]]`
-/

namespace A373409.P17583348168535161750
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243348 (4 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373409.P17583348168535161750

/-! ## A373409.P2808612998343981004

`Δ[comp[∑[A053797(n+1)]]]`
-/

namespace A373409.P2808612998343981004
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053797 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373409.P2808612998343981004

/-! ## A373409.P7900561561099973550

`Δ[eq[1, A078147(abs(n-1)+1)]]`
-/

namespace A373409.P7900561561099973550
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078147 (|(n : ℤ) - 1| + 1).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373409.P7900561561099973550

/-! ## A373409.P5097113046538810958

`Δ[comp[A005117(n+4)-A109043(2*(n+2))+n]]`
-/

namespace A373409.P5097113046538810958
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 4) - A109043 (2 * (n + 2)) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373409.P5097113046538810958

/-! ## A373409.P1410332549036325116

`runs[fp[A375709(n+1)]]`
-/

namespace A373409.P1410332549036325116
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375709 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373409.P1410332549036325116

/-!
# A373410: Minimum of the n-th maximal antirun of nonsquarefree numbers differing by more than one.

The programs for A373410, there is no canonical definition to state claims against.
-/

/-! ## A373410.P3082032767635908087

`lt[25, ((3*a(n-1))²+7)*A087049(n)]` with `a(0)=1, a(1)=3, a(2)=6, a(3)=12`
-/

namespace A373410.P3082032767635908087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  25

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 6, 12] fun n f2 =>
  ((3 * f2 (n - 1)) ^ 2 + 7) * A087049 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A373410.P3082032767635908087

/-! ## A373410.P9016536465216338887

`∪[A068781(n+1)+1, A001248(n+1)]`
-/

namespace A373410.P9016536465216338887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068781 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A373410.P9016536465216338887

/-! ## A373410.P3793594919205798767

`lt[A008574(n+2), A286877(A285718(n+1))]`
-/

namespace A373410.P3793594919205798767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286877 (A285718 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A373410.P3793594919205798767

/-! ## A373410.P9988731759853496528

`lt[A060875(n+3), A165155(A285718(n+1))]`
-/

namespace A373410.P9988731759853496528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060875 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165155 (A285718 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A373410.P9988731759853496528

/-! ## A373410.P13450265491205728026

`lt[A003056(2*n+3), A108459(A285718(n+1))]`
-/

namespace A373410.P13450265491205728026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108459 (A285718 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A373410.P13450265491205728026

/-! ## A373410.P11518170627137728551

`lt[A001615(3*n+4), A286877(A285718(n+1))]`
-/

namespace A373410.P11518170627137728551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (3 * n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286877 (A285718 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A373410.P11518170627137728551

/-!
# A373414: Sum of the n-th maximal run of nonsquarefree numbers differing by one.

The programs for A373414, the canonical program `A373414.P10899958949874278853` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373414 has offset 1).

The definition of A373414 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2852 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373414.P10899958949874278853

`Δ[record[A294246(A007947(n+1))]]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A373414

/-- `Δ[record[A294246(A007947(n+1))]]` -/
def P10899958949874278853.Spec : Prop :=
  ∀ n, P10899958949874278853.a n = A373414 (n + 1)

theorem P10899958949874278853.correct : P10899958949874278853.Spec := by
  intro n
  simp only [A373414, Nat.add_sub_cancel]

end A373414

/-!
# A373415: Maximum of the n-th maximal run of squarefree numbers.

The programs for A373415, the canonical program `A373415.P15935449717397456572` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373415 has offset 1).

The definition of A373415 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A072284, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373415.P14262852481177934895

`A053806(n+1)-1`
-/

namespace A373415.P14262852481177934895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053806 (n + 1) - 1

end

end A373415.P14262852481177934895

namespace A373415

/-- `A053806(n+1)-1` -/
def P14262852481177934895.Spec : Prop :=
  ∀ n, P14262852481177934895.a n = A373415 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14262852481177934895.correct : P14262852481177934895.Spec := by
  sequence_tactic Tactics.unfold_references [A373415] [A373415.P14262852481177934895.a, A373415.P15935449717397456572.a] [A053806, A053806.P2914688566939015278.a, A070321, A070321.P7130479332265893626.a, A072284, A072284.P10214590110291181418.f1, A072284.P10214590110291181418.a, A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A007913, A007913.P8131970495124731496.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, A105570, A105570.P2580365927554311039.f1, A105570.P2580365927554311039.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a] {features := []}

end A373415

/-! ## A373415.P15935449717397456572

`A070321(A072284(n+2)-1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A373415

/-- `A070321(A072284(n+2)-1)` -/
def P15935449717397456572.Spec : Prop :=
  ∀ n, P15935449717397456572.a n = A373415 (n + 1)

theorem P15935449717397456572.correct : P15935449717397456572.Spec := by
  intro n
  simp only [A373415, Nat.add_sub_cancel]

end A373415

/-! ## A373415.P4207316662432608661

`comp[A087049(n)+n-1]`
-/

namespace A373415.P4207316662432608661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087049 n + ((n : ℤ) - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A373415.P4207316662432608661

namespace A373415

/-- `comp[A087049(n)+n-1]` -/
def P4207316662432608661.Spec : Prop :=
  ∀ n, (P4207316662432608661.a n : ℤ) = A373415 (n + 1)

end A373415

/-! ## A373415.P16755799330710313027

`comp[1-A008966(n+1)+n]`
-/

namespace A373415.P16755799330710313027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A008966 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A373415.P16755799330710313027

namespace A373415

/-- `comp[1-A008966(n+1)+n]` -/
def P16755799330710313027.Spec : Prop :=
  ∀ n, (P16755799330710313027.a n : ℤ) = A373415 (n + 1)

end A373415

/-! ## A373415.P4601489659590263537

`comp[n+1-A008683(n+1)²]`
-/

namespace A373415.P4601489659590263537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A008683 (n + 1) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A373415.P4601489659590263537

namespace A373415

/-- `comp[n+1-A008683(n+1)²]` -/
def P4601489659590263537.Spec : Prop :=
  ∀ n, (P4601489659590263537.a n : ℤ) = A373415 (n + 1)

end A373415

/-! ## A373415.P9611224042861614990

`A005117(A375930(n+1))`
-/

namespace A373415.P9611224042861614990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (A375930 (n + 1)).toNat

end

end A373415.P9611224042861614990

namespace A373415

/-- `A005117(A375930(n+1))` -/
def P9611224042861614990.Spec : Prop :=
  ∀ n, P9611224042861614990.a n = A373415 (n + 1)

end A373415

/-! ## A373415.P8282053886230678298

`eq[A008683(n+1), A105570(n)]`
-/

namespace A373415.P8282053886230678298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373415.P8282053886230678298

namespace A373415

/-- `eq[A008683(n+1), A105570(n)]` -/
def P8282053886230678298.Spec : Prop :=
  ∀ n, (P8282053886230678298.a n : ℤ) = A373415 (n + 1)

end A373415

/-! ## A373415.P4319605763314272089

`eq[A008966(n+1), A105570(n)]`
-/

namespace A373415.P4319605763314272089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373415.P4319605763314272089

namespace A373415

/-- `eq[A008966(n+1), A105570(n)]` -/
def P4319605763314272089.Spec : Prop :=
  ∀ n, (P4319605763314272089.a n : ℤ) = A373415 (n + 1)

end A373415

/-! ## A373415.P9631966621554492470

`A376164(n+1)-A053797(n+1)`
-/

namespace A373415.P9631966621554492470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376164 (n + 1) - A053797 (n + 1)

end

end A373415.P9631966621554492470

namespace A373415

/-- `A376164(n+1)-A053797(n+1)` -/
def P9631966621554492470.Spec : Prop :=
  ∀ n, P9631966621554492470.a n = A373415 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9631966621554492470.correct : P9631966621554492470.Spec := by
  sequence_tactic Tactics.unfold_references [A373415] [A373415.P9631966621554492470.a, A373415.P15935449717397456572.a] [A053797, A053797.P12604746864527782063.a, A070321, A070321.P7130479332265893626.a, A072284, A072284.P10214590110291181418.f1, A072284.P10214590110291181418.a, A376164, A376164.P9633293229623041647.a, A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A007913, A007913.P8131970495124731496.a, A013928, A013928.P10879382919085182663.f1, A013928.P10879382919085182663.a, A105570, A105570.P2580365927554311039.f1, A105570.P2580365927554311039.a, A378619, A378619.P2385869951809444344.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a] {features := []}

end A373415

/-! ## A373415.P3153939864382037706

`eq[A077618(n+1), A105570(n)]`
-/

namespace A373415.P3153939864382037706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373415.P3153939864382037706

namespace A373415

/-- `eq[A077618(n+1), A105570(n)]` -/
def P3153939864382037706.Spec : Prop :=
  ∀ n, (P3153939864382037706.a n : ℤ) = A373415 (n + 1)

end A373415

/-! ## A373415.P8224485917716458798

`eq[1, A378619(n+1)]`
-/

namespace A373415.P8224485917716458798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378619 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A373415.P8224485917716458798

namespace A373415

/-- `eq[1, A378619(n+1)]` -/
def P8224485917716458798.Spec : Prop :=
  ∀ n, (P8224485917716458798.a n : ℤ) = A373415 (n + 1)

end A373415

/-! ## A373415.P17730947303064395858

`filter[A069122(n+1), A008966(#)]`
-/

namespace A373415.P17730947303064395858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069122 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A373415.P17730947303064395858

namespace A373415

/-- `filter[A069122(n+1), A008966(#)]` -/
def P17730947303064395858.Spec : Prop :=
  ∀ n, P17730947303064395858.a n = A373415 (n + 1)

end A373415

/-! ## A373415.P13861083162842563241

`∩[A005117(n+1), A069122(n+1)]`
-/

namespace A373415.P13861083162842563241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069122 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373415.P13861083162842563241

namespace A373415

/-- `∩[A005117(n+1), A069122(n+1)]` -/
def P13861083162842563241.Spec : Prop :=
  ∀ n, (P13861083162842563241.a n : ℤ) = A373415 (n + 1)

end A373415

/-! ## A373415.P17283705016694100670

`filter[A079710(n+1), A008966(#)]`
-/

namespace A373415.P17283705016694100670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079710 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A373415.P17283705016694100670

namespace A373415

/-- `filter[A079710(n+1), A008966(#)]` -/
def P17283705016694100670.Spec : Prop :=
  ∀ n, P17283705016694100670.a n = A373415 (n + 1)

end A373415

/-! ## A373415.P12729108243177142688

`∩[A005117(n+1), A079710(n+1)]`
-/

namespace A373415.P12729108243177142688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079710 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373415.P12729108243177142688

namespace A373415

/-- `∩[A005117(n+1), A079710(n+1)]` -/
def P12729108243177142688.Spec : Prop :=
  ∀ n, (P12729108243177142688.a n : ℤ) = A373415 (n + 1)

end A373415

/-! ## A373415.P4662504839636882911

`eq[A055615(n+1), A105570(n)]`
-/

namespace A373415.P4662504839636882911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055615 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373415.P4662504839636882911

namespace A373415

/-- `eq[A055615(n+1), A105570(n)]` -/
def P4662504839636882911.Spec : Prop :=
  ∀ n, (P4662504839636882911.a n : ℤ) = A373415 (n + 1)

end A373415

/-! ## A373415.P91597668935620492

`A162902(2*(n+1))-1`
-/

namespace A373415.P91597668935620492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162902 (2 * (n + 1)) - 1

end

end A373415.P91597668935620492

namespace A373415

/-- `A162902(2*(n+1))-1` -/
def P91597668935620492.Spec : Prop :=
  ∀ n, P91597668935620492.a n = A373415 (n + 1)

end A373415

/-! ## A373415.P17762833952656736426

`∩[A069122(n+1), A144338(n+1)]`
-/

namespace A373415.P17762833952656736426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069122 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144338 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373415.P17762833952656736426

namespace A373415

/-- `∩[A069122(n+1), A144338(n+1)]` -/
def P17762833952656736426.Spec : Prop :=
  ∀ n, (P17762833952656736426.a n : ℤ) = A373415 (n + 1)

end A373415

/-! ## A373415.P11785564039123030522

`∩[A079710(n+1), A144338(n+1)]`
-/

namespace A373415.P11785564039123030522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079710 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144338 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373415.P11785564039123030522

namespace A373415

/-- `∩[A079710(n+1), A144338(n+1)]` -/
def P11785564039123030522.Spec : Prop :=
  ∀ n, (P11785564039123030522.a n : ℤ) = A373415 (n + 1)

end A373415

/-! ## A373415.P5481497932772109896

`∩[A069122(n+1), A167207(n+1)]`
-/

namespace A373415.P5481497932772109896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069122 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373415.P5481497932772109896

namespace A373415

/-- `∩[A069122(n+1), A167207(n+1)]` -/
def P5481497932772109896.Spec : Prop :=
  ∀ n, (P5481497932772109896.a n : ℤ) = A373415 (n + 1)

end A373415

/-!
# A373416: Fixed points of A323712: sizes k of card decks that return to original order after k pile shuffles (but not earlier).

The programs for A373416, there is no canonical definition to state claims against.
-/

/-! ## A373416.P13183109259131190566

`record[A323712(A061345(n))]`
-/

namespace A373416.P13183109259131190566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323712 (A061345 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373416.P13183109259131190566

/-! ## A373416.P2088430401006604791

`record[A323712(A000961(n+1))]`
-/

namespace A373416.P2088430401006604791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323712 (A000961 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373416.P2088430401006604791

/-! ## A373416.P4917758488209848356

`record[A323712(A246655(1+n))]`
-/

namespace A373416.P4917758488209848356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323712 (A246655 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373416.P4917758488209848356

/-! ## A373416.P13422321415544402645

`record[A323712(A323712(n+1))]`
-/

namespace A373416.P13422321415544402645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323712 (A323712 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373416.P13422321415544402645

/-! ## A373416.P13376438496043000111

`∪[A000244(n), A163776(n+1)]`
-/

namespace A373416.P13376438496043000111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163776 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A373416.P13376438496043000111

/-! ## A373416.P11649543153328624527

`∪[A163776(n+1), A354269(n+1)]`
-/

namespace A373416.P11649543153328624527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163776 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354269 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A373416.P11649543153328624527

/-!
# A373417: Triangle T(n,k) for the number of permutations in symmetric group S_n with (n-k) fixed points and an even number of non-fixed point cycles. Equivalent to the number of cycles of n items with cycle type defined by non-unity partitions of k<=n that contain an even number of parts.

The programs for A373417, the canonical program `A373417.P9673982607469384349` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373417 has offset 0).

The definition of A373417 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2624 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373417.P9673982607469384349

`A007318(n)*A216778(A002262(n))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A373417

/-- `A007318(n)*A216778(A002262(n))` -/
def P9673982607469384349.Spec : Prop :=
  ∀ n, P9673982607469384349.a n = A373417 n

theorem P9673982607469384349.correct : P9673982607469384349.Spec := by
  intro n
  simp only [A373417]

end A373417

/-! ## A373417.P14823066974522180200

`A098825(n)-A373418(n)`
-/

namespace A373417.P14823066974522180200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098825 n - A373418 n

end

end A373417.P14823066974522180200

namespace A373417

/-- `A098825(n)-A373418(n)` -/
def P14823066974522180200.Spec : Prop :=
  ∀ n, P14823066974522180200.a n = A373417 n

/-- Found by the tactic `unfold_references`. -/
theorem P14823066974522180200.correct : P14823066974522180200.Spec := by
  sequence_tactic Tactics.unfold_references [A373417] [A373417.P14823066974522180200.a, A373417.P9673982607469384349.a] [A002262, A002262.P17823619022233514403.a, A007318, A007318.P11755526479805562006.a, A098825, A098825.P11095785757268829905.a, A216778, A216778.P6950801143201304978.a, A373418, A373418.P6171815902702309054.a, A000166, A000166.P17301805902585999237.a] {features := ["choose"]}

end A373417

/-!
# A373418: Triangle read by rows: T(n,k) is the number of permutations in symmetric group S_n with (n-k) fixed points and an odd number of non-fixed point cycles. Equivalent to the number of cycles of n items with cycle type defined by non-unity partitions of k <= n that contain an odd number of parts.

The programs for A373418, the canonical program `A373418.P6171815902702309054` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373418 has offset 0).

The definition of A373418 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2623 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373418.P6171815902702309054

`A098825(n)-A373417(n)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A373418

/-- `A098825(n)-A373417(n)` -/
def P6171815902702309054.Spec : Prop :=
  ∀ n, P6171815902702309054.a n = A373418 n

theorem P6171815902702309054.correct : P6171815902702309054.Spec := by
  intro n
  simp only [A373418]

end A373418

/-! ## A373418.P5795650166677875337

`A000166(A002262(n))*A007318(n)-A373417(n)`
-/

namespace A373418.P5795650166677875337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000166 (A002262 n).toNat * A007318 n - A373417 n

end

end A373418.P5795650166677875337

namespace A373418

/-- `A000166(A002262(n))*A007318(n)-A373417(n)` -/
def P5795650166677875337.Spec : Prop :=
  ∀ n, P5795650166677875337.a n = A373418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5795650166677875337.correct : P5795650166677875337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373418] [A373418.P5795650166677875337.a, A373418.P6171815902702309054.a] [A000166, A000166.P17301805902585999237.a, A002262, A002262.P17823619022233514403.a, A007318, A007318.P11755526479805562006.a, A098825, A098825.P11095785757268829905.a, A373417, A373417.P9673982607469384349.a, A216778, A216778.P6950801143201304978.a]

end A373418

/-! ## A373418.P13042427745841949062

`A008290(A038722(1+n)-1)-A373417(n)`
-/

namespace A373418.P13042427745841949062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008290 (A038722 (1 + n) - 1).toNat - A373417 n

end

end A373418.P13042427745841949062

namespace A373418

/-- `A008290(A038722(1+n)-1)-A373417(n)` -/
def P13042427745841949062.Spec : Prop :=
  ∀ n, P13042427745841949062.a n = A373418 n

end A373418

/-! ## A373418.P3637870053555394911

`A008290(A093995(n+1)-(n+1))-A373417(n)`
-/

namespace A373418.P3637870053555394911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008290 (A093995 (n + 1) - (n + 1 : ℤ)).toNat - A373417 n

end

end A373418.P3637870053555394911

namespace A373418

/-- `A008290(A093995(n+1)-(n+1))-A373417(n)` -/
def P3637870053555394911.Spec : Prop :=
  ∀ n, P3637870053555394911.a n = A373418 n

end A373418

/-! ## A373418.P14123464800929102495

`A008290(A057944(n)+A025581(n))-A373417(n)`
-/

namespace A373418.P14123464800929102495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008290 (A057944 n + A025581 n).toNat - A373417 n

end

end A373418.P14123464800929102495

namespace A373418

/-- `A008290(A057944(n)+A025581(n))-A373417(n)` -/
def P14123464800929102495.Spec : Prop :=
  ∀ n, P14123464800929102495.a n = A373418 n

end A373418

/-!
# A373419: Expansion of B(x)^2, where B(x) is the g.f. of A108482.

The programs for A373419, there is no canonical definition to state claims against.
-/

/-! ## A373419.P1015215717727197471

`∑{#}[n, A108482(#)*A108482(n-#)]`
-/

namespace A373419.P1015215717727197471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A108482 k * A108482 (n - k)

end

end A373419.P1015215717727197471

/-!
# A373420: Number of Carlitz compositions of n (see A003242) such that the first and last parts are equal.

The programs for A373420, there is no canonical definition to state claims against.
-/

/-! ## A373420.P17247776663961400265

`A003242(n)+1-A212322(n)`
-/

namespace A373420.P17247776663961400265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003242 n + 1 - A212322 n

end

end A373420.P17247776663961400265

/-!
# A373421: Positive integers that cannot be written as a sum of a practical number and a pentagonal number.

The programs for A373421, there is no canonical definition to state claims against.
-/

/-! ## A373421.P16899812932914815792

`A099351(A082671(n+1))+2`
-/

namespace A373421.P16899812932914815792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099351 (A082671 (n + 1)).toNat + 2

end

end A373421.P16899812932914815792

/-!
# A373422: Triangle read by rows: T(n,k) = number of permutations of [n] starting from k that have zero (n-1)-th differences. (n>=1, 1<=k<=n).

The programs for A373422, there is no canonical definition to state claims against.
-/

/-! ## A373422.P12985264862692517817

`and(A018219(n), A033272(A183642(n+1)))`
-/

namespace A373422.P12985264862692517817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A018219 n) (A033272 (A183642 (n + 1)).toNat)

end

end A373422.P12985264862692517817

/-! ## A373422.P7249990395021810462

`A333750(A362077(2*(n+2))+A273169(3*(n+1)))`
-/

namespace A373422.P7249990395021810462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333750 (A362077 (2 * (n + 2)) + A273169 (3 * (n + 1))).toNat

end

end A373422.P7249990395021810462

/-!
# A373423: Array read by ascending antidiagonals: T(n, k) = [x^k] cf(n) where cf(0) = 1, cf(1) = -1/(x - 1), and for n > 1 is cf(n) = ~( ~x - 1/(~x - 1/(~x - 1/(~x - 1/(~x - ... 1/(~x + 1))))...) ) where '~' is '-' if n is even, and '+' if n is odd, and x appears n times in the expression.

The programs for A373423, there is no canonical definition to state claims against.
-/

/-! ## A373423.P16036527964927958298

`A322832(A025581(n)^round(ϕ*a(n-1)))%6` with `a(0)=1`
-/

namespace A373423.P16036527964927958298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (A322832 (SequenceMachineLib.roundAway ((A025581 n : ℚ) ^ (SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 1) : ℝ)) : ℤ))).toNat) 6

end

end A373423.P16036527964927958298

/-! ## A373423.P950524617695369579

`(row(n)-col(n))^A276974(A239145(n))`
-/

namespace A373423.P950524617695369579
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℚ) ^ (A276974 (A239145 n).toNat : ℤ)

end

end A373423.P950524617695369579

/-! ## A373423.P13283074345513416712

`A246106(n)%A275925(A077431(n+1))`
-/

namespace A373423.P13283074345513416712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A246106 n) (A275925 (A077431 (n + 1)).toNat)

end

end A373423.P13283074345513416712

/-! ## A373423.P7815961861409942787

`gcd(A001222(A361540(n)), A384692(n))`
-/

namespace A373423.P7815961861409942787
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001222 (A361540 n).toNat) (A384692 n)

end

end A373423.P7815961861409942787

/-! ## A373423.P7023778592865731663

`A174210(A366834(n))`
-/

namespace A373423.P7023778592865731663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174210 (A366834 n).toNat

end

end A373423.P7023778592865731663

/-!
# A373424: Array read by ascending antidiagonals: T(n, k) = [x^k] cf(n) where cf(n) is the continued fraction (-1)^n/(~x - 1/(~x - ... 1/(~x - 1)))...) and where '~' is '-' if n is even, and '+' if n is odd, and x appears n times in the expression.

The programs for A373424, there is no canonical definition to state claims against.
-/

/-! ## A373424.P14392569316214212947

`A163352(A106800(n))`
-/

namespace A373424.P14392569316214212947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163352 (A106800 n).toNat

end

end A373424.P14392569316214212947

/-! ## A373424.P17137948073119955027

`A307297(A151510(n))`
-/

namespace A373424.P17137948073119955027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307297 (A151510 n).toNat

end

end A373424.P17137948073119955027

/-! ## A373424.P15244823971405566508

`A277314(A323837(n))`
-/

namespace A373424.P15244823971405566508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277314 (A323837 n).toNat

end

end A373424.P15244823971405566508

/-!
# A373425: a(n) = A000111(n) * A000262(n). Row sums of A373426.

The programs for A373425, there is no canonical definition to state claims against.
-/

/-! ## A373425.P11124554114808135011

`A000111(n)*A000262(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A373425.P11124554114808135011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000111 n * A000262 n

end

end A373425.P11124554114808135011

/-! ## A373425.P2752478682757395171

`abs(A346838(n))*A000262(n)`
-/

namespace A373425.P2752478682757395171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A346838 n| * A000262 n

end

end A373425.P2752478682757395171

/-! ## A373425.P16876695456568002896

`A000111(n)*A059110(∑[n])`
-/

namespace A373425.P16876695456568002896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000111 n * A059110 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A373425.P16876695456568002896

/-! ## A373425.P13892721813756006799

`A109449(∑[n])*A000262(n)`
-/

namespace A373425.P13892721813756006799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109449 (∑ j ∈ Finset.range (n + 1), f1 j) * A000262 n

end

end A373425.P13892721813756006799

/-! ## A373425.P5054143226719919127

`A000111(n)*A253286(∑[n+1]+1)`
-/

namespace A373425.P5054143226719919127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000111 n * A253286 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A373425.P5054143226719919127

/-!
# A373427: Triangle read by rows: Coefficients of the polynomials SC(n, x) * EZ(n, x), where SC denote the Stirling cycle polynomials and EZ the Eulerian zig-zag polynomials A205497.

The programs for A373427, there is no canonical definition to state claims against.
-/

/-! ## A373427.P17480165131131293836

`A025581(C(A001678(n), A238016(n)))`
-/

namespace A373427.P17480165131131293836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (Nat.choose (A001678 n).toNat (A238016 n).toNat)

end

end A373427.P17480165131131293836

/-! ## A373427.P4976961765080433168

`A357638(n)+A353353(A322325(n+3))`
-/

namespace A373427.P4976961765080433168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357638 n + A353353 (A322325 (n + 3)).toNat

end

end A373427.P4976961765080433168

/-! ## A373427.P14879004256117392462

`A373428(n)+A353481(A384068(n+3))`
-/

namespace A373427.P14879004256117392462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373428 n + A353481 (A384068 (n + 3)).toNat

end

end A373427.P14879004256117392462

/-! ## A373427.P9702123794845070161

`A322611(A322611(n+1))%A249602(A001156(n+4))`
-/

namespace A373427.P9702123794845070161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A322611 (A322611 (n + 1)).toNat) (A249602 (A001156 (n + 4)).toNat)

end

end A373427.P9702123794845070161

/-!
# A373428: Triangle read by rows: Coefficients of the polynomials S2(n, x) * EZ(n, x), where S2 denote the Stirling set polynomials and EZ the Eulerian zig-zag polynomials A205497.

The programs for A373428, there is no canonical definition to state claims against.
-/

/-! ## A373428.P1072229652725695501

`A262495(∑[A228148(n+1)%A046523(n+1)])`
-/

namespace A373428.P1072229652725695501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A228148 (n + 1)) (A046523 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262495 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A373428.P1072229652725695501

/-! ## A373428.P2959276710865239042

`A193330(A373426(n)²)²`
-/

namespace A373428.P2959276710865239042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193330 (A373426 n ^ 2).toNat ^ 2

end

end A373428.P2959276710865239042

/-! ## A373428.P17478336840533580174

`A026611(A058842(n+1))²`
-/

namespace A373428.P17478336840533580174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026611 (A058842 (n + 1)).toNat ^ 2

end

end A373428.P17478336840533580174

/-! ## A373428.P18353116881217881037

`A170969(A176115(n+1))²`
-/

namespace A373428.P18353116881217881037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170969 (A176115 (n + 1)).toNat ^ 2

end

end A373428.P18353116881217881037

/-! ## A373428.P15536623623207492936

`(A355755(n+1)%A084438(2*(n+1)))²`
-/

namespace A373428.P15536623623207492936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A355755 (n + 1)) (A084438 (2 * (n + 1))) ^ 2

end

end A373428.P15536623623207492936

/-!
# A373430: Row sums of A373431.

The programs for A373430, there is no canonical definition to state claims against.
-/

/-! ## A373430.P6697488746177659862

`C(2*n, n)/(n+1)*A000111(n)`
-/

namespace A373430.P6697488746177659862
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ) * (A000111 n : ℚ)

end

end A373430.P6697488746177659862

/-! ## A373430.P15136723829341246489

`A000108(n)*A000111(n)`
-/

namespace A373430.P15136723829341246489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n * A000111 n

end

end A373430.P15136723829341246489

/-! ## A373430.P15788610910709182832

`A168491(n)*A346838(n)`
-/

namespace A373430.P15788610910709182832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168491 n * A346838 n

end

end A373430.P15788610910709182832

/-! ## A373430.P251053801546136353

`abs(A000111(n)*A168491(n))`
-/

namespace A373430.P251053801546136353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000111 n * A168491 n|

end

end A373430.P251053801546136353

/-! ## A373430.P1205799101714197821

`abs(A000108(n)*A346838(n))`
-/

namespace A373430.P1205799101714197821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000108 n * A346838 n|

end

end A373430.P1205799101714197821

/-!
# A373433: a(n) = A000111(n) * A000142(n). Row sums of A373434.

The programs for A373433, there is no canonical definition to state claims against.
-/

/-! ## A373433.P13356678347879247703

`A000111(n)*A000142(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A373433.P13356678347879247703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000111 n * A000142 n

end

end A373433.P13356678347879247703

/-! ## A373433.P349972974932979603

`n!*A000111(n)`
-/

namespace A373433.P349972974932979603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A000111 n

end

end A373433.P349972974932979603

/-! ## A373433.P10253882434377800211

`abs(n!*A346838(n))`
-/

namespace A373433.P10253882434377800211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.factorial n : ℤ) * A346838 n|

end

end A373433.P10253882434377800211

/-! ## A373433.P18423525721567845382

`n!*A104345(∑[n])`
-/

namespace A373433.P18423525721567845382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A104345 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A373433.P18423525721567845382

/-! ## A373433.P18121280893210370826

`n!*A109449(∑[n])`
-/

namespace A373433.P18121280893210370826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A109449 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A373433.P18121280893210370826

/-!
# A373435: Iterate the function x <- phi(sigma(x)). The sequence lists the smaller member of cycles of length 2.

The programs for A373435, there is no canonical definition to state claims against.
-/

/-! ## A373435.P9975497792713702314

`∩[A066694(n+1), A067883(n+1)]`
-/

namespace A373435.P9975497792713702314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067883 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373435.P9975497792713702314

/-! ## A373435.P12777540092824530982

`filter[A067883(n+1), A295308(#)]`
-/

namespace A373435.P12777540092824530982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A295308 (f1 j).toNat = 1) n)

end

end A373435.P12777540092824530982

/-!
# A373437: Integers k such that sigma(sigma(2*k))=2*sigma(sigma(k)); sigma=A000203.

The programs for A373437, there is no canonical definition to state claims against.
-/

/-! ## A373437.P12167820633035747389

`eq[A358771(n), A366573(n)]`
-/

namespace A373437.P12167820633035747389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358771 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366573 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373437.P12167820633035747389

/-! ## A373437.P10027354010553206742

`lt[A002620(n+4), A316524(A387355(2*(n+1)))]`
-/

namespace A373437.P10027354010553206742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316524 (A387355 (2 * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A373437.P10027354010553206742

/-!
# A373438: Expansion of Sum_{k>=1} k * x^(3^(k-1)) / (1 - x^(3^(k-1))).

The programs for A373438, the canonical program `A373438.P8083695009353122780` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373438 has offset 1).

The definition of A373438 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373438.P8083695009353122780

`A000217(A051064(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A373438

/-- `A000217(A051064(n+1))` -/
def P8083695009353122780.Spec : Prop :=
  ∀ n, P8083695009353122780.a n = A373438 (n + 1)

theorem P8083695009353122780.correct : P8083695009353122780.Spec := by
  intro n
  simp only [A373438, Nat.add_sub_cancel]

end A373438

/-! ## A373438.P17763862679455123744

`C(2+val(1+n, 3), 2)`
-/

namespace A373438.P17763862679455123744
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 + SequenceMachineLib.valuation (1 + n) 3) 2

end

end A373438.P17763862679455123744

namespace A373438

/-- `C(2+val(1+n, 3), 2)` -/
def P17763862679455123744.Spec : Prop :=
  ∀ n, (P17763862679455123744.a n : ℤ) = A373438 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P17763862679455123744.correct : P17763862679455123744.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A373438] [A373438.P17763862679455123744.a, A373438.P8083695009353122780.a] [A000217, A000217.P10269402890581615239.a, A051064, A051064.P9470330273706946210.a, A007949, A007949.P16509802526550351827.a]

end A373438

/-! ## A373438.P14558749948572190174

`∑{#}[1+val(n+1, 3), #]`
-/

namespace A373438.P14558749948572190174
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.valuation (n + 1) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), k

end

end A373438.P14558749948572190174

namespace A373438

/-- `∑{#}[1+val(n+1, 3), #]` -/
def P14558749948572190174.Spec : Prop :=
  ∀ n, (P14558749948572190174.a n : ℤ) = A373438 (n + 1)

end A373438

/-! ## A373438.P4414502775604227886

`C(Δ[n+a(floor(n/3))]+1, 2)` with `a(0)=0`
-/

namespace A373438.P4414502775604227886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  n + f1 ⌊(n : ℚ) / 3⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1).toNat 2

end

end A373438.P4414502775604227886

namespace A373438

/-- `C(Δ[n+a(floor(n/3))]+1, 2)` -/
def P4414502775604227886.Spec : Prop :=
  ∀ n, (P4414502775604227886.a n : ℤ) = A373438 (n + 1)

end A373438

/-! ## A373438.P12883878172173988408

`A025715(val(n+1, 3))`
-/

namespace A373438.P12883878172173988408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025715 (SequenceMachineLib.valuation (n + 1) 3)

end

end A373438.P12883878172173988408

namespace A373438

/-- `A025715(val(n+1, 3))` -/
def P12883878172173988408.Spec : Prop :=
  ∀ n, P12883878172173988408.a n = A373438 (n + 1)

end A373438

/-! ## A373438.P14377936397108377840

`A025724(val(n+1, 3))`
-/

namespace A373438.P14377936397108377840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025724 (SequenceMachineLib.valuation (n + 1) 3)

end

end A373438.P14377936397108377840

namespace A373438

/-- `A025724(val(n+1, 3))` -/
def P14377936397108377840.Spec : Prop :=
  ∀ n, P14377936397108377840.a n = A373438 (n + 1)

end A373438

/-! ## A373438.P3667825293812797264

`A025731(val(n+1, 3))`
-/

namespace A373438.P3667825293812797264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025731 (SequenceMachineLib.valuation (n + 1) 3)

end

end A373438.P3667825293812797264

namespace A373438

/-- `A025731(val(n+1, 3))` -/
def P3667825293812797264.Spec : Prop :=
  ∀ n, P3667825293812797264.a n = A373438 (n + 1)

end A373438

/-! ## A373438.P10855169021033773865

`A025738(val(n+1, 3))`
-/

namespace A373438.P10855169021033773865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025738 (SequenceMachineLib.valuation (n + 1) 3)

end

end A373438.P10855169021033773865

namespace A373438

/-- `A025738(val(n+1, 3))` -/
def P10855169021033773865.Spec : Prop :=
  ∀ n, P10855169021033773865.a n = A373438 (n + 1)

end A373438

/-! ## A373438.P7052630236136186226

`A025746(val(n+1, 3))`
-/

namespace A373438.P7052630236136186226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025746 (SequenceMachineLib.valuation (n + 1) 3)

end

end A373438.P7052630236136186226

namespace A373438

/-- `A025746(val(n+1, 3))` -/
def P7052630236136186226.Spec : Prop :=
  ∀ n, P7052630236136186226.a n = A373438 (n + 1)

end A373438

/-! ## A373438.P9481884241650251939

`A025747(val(n+1, 3))`
-/

namespace A373438.P9481884241650251939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025747 (SequenceMachineLib.valuation (n + 1) 3)

end

end A373438.P9481884241650251939

namespace A373438

/-- `A025747(val(n+1, 3))` -/
def P9481884241650251939.Spec : Prop :=
  ∀ n, P9481884241650251939.a n = A373438 (n + 1)

end A373438

/-! ## A373438.P6935518865801349549

`A046489(val(n+1, 3))`
-/

namespace A373438.P6935518865801349549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046489 (SequenceMachineLib.valuation (n + 1) 3)

end

end A373438.P6935518865801349549

namespace A373438

/-- `A046489(val(n+1, 3))` -/
def P6935518865801349549.Spec : Prop :=
  ∀ n, P6935518865801349549.a n = A373438 (n + 1)

end A373438

/-! ## A373438.P10767221299903458672

`C(A366922(n+1), 2)`
-/

namespace A373438.P10767221299903458672
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A366922 (n + 1)).toNat 2

end

end A373438.P10767221299903458672

namespace A373438

/-- `C(A366922(n+1), 2)` -/
def P10767221299903458672.Spec : Prop :=
  ∀ n, (P10767221299903458672.a n : ℤ) = A373438 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10767221299903458672.correct : P10767221299903458672.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373438] [A373438.P10767221299903458672.a, A373438.P8083695009353122780.a] [A000217, A000217.P10269402890581615239.a, A051064, A051064.P9470330273706946210.a, A366922, A366922.P8080897665247785144.a, A007949, A007949.P16509802526550351827.a]

end A373438

/-! ## A373438.P2973861931894387632

`C(A051064(n+1)+1, 2)`
-/

namespace A373438.P2973861931894387632
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A051064 (n + 1) + 1).toNat 2

end

end A373438.P2973861931894387632

namespace A373438

/-- `C(A051064(n+1)+1, 2)` -/
def P2973861931894387632.Spec : Prop :=
  ∀ n, (P2973861931894387632.a n : ℤ) = A373438 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2973861931894387632.correct : P2973861931894387632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373438] [A373438.P2973861931894387632.a, A373438.P8083695009353122780.a] [A000217, A000217.P10269402890581615239.a, A051064, A051064.P9470330273706946210.a, A007949, A007949.P16509802526550351827.a]

end A373438

/-! ## A373438.P7831569769639485094

`C(A007949(n+1)+2, 2)`
-/

namespace A373438.P7831569769639485094
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A007949 (n + 1) + 2).toNat 2

end

end A373438.P7831569769639485094

namespace A373438

/-- `C(A007949(n+1)+2, 2)` -/
def P7831569769639485094.Spec : Prop :=
  ∀ n, (P7831569769639485094.a n : ℤ) = A373438 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7831569769639485094.correct : P7831569769639485094.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373438] [A373438.P7831569769639485094.a, A373438.P8083695009353122780.a] [A000217, A000217.P10269402890581615239.a, A007949, A007949.P16509802526550351827.a, A051064, A051064.P9470330273706946210.a]

end A373438

/-! ## A373438.P14118119539715404164

`A007425(A038500(n+1))`
-/

namespace A373438.P14118119539715404164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007425 (A038500 (n + 1)).toNat

end

end A373438.P14118119539715404164

namespace A373438

/-- `A007425(A038500(n+1))` -/
def P14118119539715404164.Spec : Prop :=
  ∀ n, P14118119539715404164.a n = A373438 (n + 1)

end A373438

/-! ## A373438.P3209593424696682934

`A115364(A064989(n+1))`
-/

namespace A373438.P3209593424696682934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115364 (A064989 (n + 1)).toNat

end

end A373438.P3209593424696682934

namespace A373438

/-- `A115364(A064989(n+1))` -/
def P3209593424696682934.Spec : Prop :=
  ∀ n, P3209593424696682934.a n = A373438 (n + 1)

end A373438

/-! ## A373438.P1853091456945529274

`A335906(A065331(n+1))`
-/

namespace A373438.P1853091456945529274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335906 (A065331 (n + 1)).toNat

end

end A373438.P1853091456945529274

namespace A373438

/-- `A335906(A065331(n+1))` -/
def P1853091456945529274.Spec : Prop :=
  ∀ n, P1853091456945529274.a n = A373438 (n + 1)

end A373438

/-! ## A373438.P10299705913479756847

`A145511(A370180(n+1))`
-/

namespace A373438.P10299705913479756847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145511 (A370180 (n + 1)).toNat

end

end A373438.P10299705913479756847

namespace A373438

/-- `A145511(A370180(n+1))` -/
def P10299705913479756847.Spec : Prop :=
  ∀ n, P10299705913479756847.a n = A373438 (n + 1)

end A373438

/-! ## A373438.P15928578168116249641

`A328484(n+1)/A035191(n+1)`
-/

namespace A373438.P15928578168116249641
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328484 (n + 1) : ℚ) / (A035191 (n + 1) : ℚ)

end

end A373438.P15928578168116249641

namespace A373438

/-- `A328484(n+1)/A035191(n+1)` -/
def P15928578168116249641.Spec : Prop :=
  ∀ n, P15928578168116249641.a n = (A373438 (n + 1) : ℚ)

end A373438

/-! ## A373438.P16491805436827683387

`A337532((n+1)/A038502(n+1))`
-/

namespace A373438.P16491805436827683387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337532 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A038502 (n + 1) : ℚ))).toNat

end

end A373438.P16491805436827683387

namespace A373438

/-- `A337532((n+1)/A038502(n+1))` -/
def P16491805436827683387.Spec : Prop :=
  ∀ n, P16491805436827683387.a n = A373438 (n + 1)

end A373438

/-!
# A373439: Numerator of sum of reciprocals of square divisors of n.

The programs for A373439, the canonical program `A373439.P9430840496985675202` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373439 has offset 1).

The definition of A373439 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373439.P9430840496985675202

`A017667(A000188(1+n))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A373439

/-- `A017667(A000188(1+n))` -/
def P9430840496985675202.Spec : Prop :=
  ∀ n, P9430840496985675202.a n = A373439 (n + 1)

theorem P9430840496985675202.correct : P9430840496985675202.Spec := by
  intro n
  simp only [A373439, Nat.add_sub_cancel]

end A373439

/-! ## A373439.P9915458392480089230

`A344696(A356191(n+1))`
-/

namespace A373439.P9915458392480089230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344696 (A356191 (n + 1)).toNat

end

end A373439.P9915458392480089230

namespace A373439

/-- `A344696(A356191(n+1))` -/
def P9915458392480089230.Spec : Prop :=
  ∀ n, P9915458392480089230.a n = A373439 (n + 1)

end A373439

/-!
# A373440: Denominator of sum of reciprocals of square divisors of n.

The programs for A373440, the canonical program `A373440.P6703772280667380685` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373440 has offset 1).

The definition of A373440 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373440.P6703772280667380685

`A017668(∏{p}[n+1, #^val(n+1, #²)])`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A373440

/-- `A017668(∏{p}[n+1, #^val(n+1, #²)])` -/
def P6703772280667380685.Spec : Prop :=
  ∀ n, P6703772280667380685.a n = A373440 (n + 1)

theorem P6703772280667380685.correct : P6703772280667380685.Spec := by
  intro n
  simp only [A373440, Nat.add_sub_cancel]

end A373440

/-! ## A373440.P5587181283407762481

`A344697(A356191(1+n))`
-/

namespace A373440.P5587181283407762481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344697 (A356191 (1 + n)).toNat

end

end A373440.P5587181283407762481

namespace A373440

/-- `A344697(A356191(1+n))` -/
def P5587181283407762481.Spec : Prop :=
  ∀ n, P5587181283407762481.a n = A373440 (n + 1)

end A373440

/-! ## A373440.P10032740190032177480

`A229998(∏{p}[n+1, #^val(n+1, #²)]²)`
-/

namespace A373440.P10032740190032177480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229998 ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2)

end

end A373440.P10032740190032177480

namespace A373440

/-- `A229998(∏{p}[n+1, #^val(n+1, #²)]²)` -/
def P10032740190032177480.Spec : Prop :=
  ∀ n, P10032740190032177480.a n = A373440 (n + 1)

end A373440

/-! ## A373440.P1140085441831148071

`gcd(A008833(n+1), A389108(n+1))`
-/

namespace A373440.P1140085441831148071
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008833 (n + 1)) (A389108 (n + 1))

end

end A373440.P1140085441831148071

namespace A373440

/-- `gcd(A008833(n+1), A389108(n+1))` -/
def P1140085441831148071.Spec : Prop :=
  ∀ n, (P1140085441831148071.a n : ℤ) = A373440 (n + 1)

end A373440

/-!
# A373445: Triple convolution of the three tribonacci-like sequences A000073(n), A077947(n-2), and A103143(n).

The programs for A373445, the canonical program `A373445.P16392507257831332484` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373445 has offset 0).

The definition of A373445 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373445.P16392507257831332484

`(A000073(n+2)+A103143(n+2))/2-A077947(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A373445

/-- `(A000073(n+2)+A103143(n+2))/2-A077947(n)` -/
def P16392507257831332484.Spec : Prop :=
  ∀ n, P16392507257831332484.a n = (A373445 n : ℚ)

end A373445

/-! ## A373445.P15991302400964836994

`ogf(x^6/(1-3x-x^3+12x^4+3x^5-2x^6-17x^7-11x^8-6x^9))`
-/

namespace A373445.P15991302400964836994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 0, 1] [1, -3, 0, -1, 12, 3, -2, -17, -11, -6] n

end

end A373445.P15991302400964836994

namespace A373445

/-- `ogf(x^6/(1-3x-x^3+12x^4+3x^5-2x^6-17x^7-11x^8-6x^9))` -/
def P15991302400964836994.Spec : Prop :=
  ∀ n, P15991302400964836994.a n = A373445 n

end A373445

/-! ## A373445.P11510906757406359749

`floor(A368097(n)/A271269(n+4))`
-/

namespace A373445.P11510906757406359749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A368097 n : ℚ) / (A271269 (n + 4) : ℚ)⌋

end

end A373445.P11510906757406359749

namespace A373445

/-- `floor(A368097(n)/A271269(n+4))` -/
def P11510906757406359749.Spec : Prop :=
  ∀ n, P11510906757406359749.a n = A373445 n

end A373445

/-! ## A373445.P471392772453074120

`floor(A006948(n+1)/A022144(3*n+4))`
-/

namespace A373445.P471392772453074120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006948 (n + 1) : ℚ) / (A022144 (3 * n + 4) : ℚ)⌋

end

end A373445.P471392772453074120

namespace A373445

/-- `floor(A006948(n+1)/A022144(3*n+4))` -/
def P471392772453074120.Spec : Prop :=
  ∀ n, P471392772453074120.a n = A373445 n

end A373445

/-! ## A373445.P7476616251842092932

`A332727(n)+A083025(A074176(n+1))`
-/

namespace A373445.P7476616251842092932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332727 n + A083025 (A074176 (n + 1)).toNat

end

end A373445.P7476616251842092932

namespace A373445

/-- `A332727(n)+A083025(A074176(n+1))` -/
def P7476616251842092932.Spec : Prop :=
  ∀ n, P7476616251842092932.a n = A373445 n

end A373445

/-!
# A373447: Number of ternary strings of length n avoiding the substrings 00, 11, 22, 121, 212, 202.

The programs for A373447, the canonical program `A373447.P18091517115601199307` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373447 has offset 0).

The definition of A373447 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373447.P16829879129704158808

`ogf((1+3x+5x^2+4x^3+x^4-x^5-x^6)/(1-x^2-2x^3-x^4+x^6))`
-/

namespace A373447.P16829879129704158808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 5, 4, 1, -1, -1] [1, 0, -1, -2, -1, 0, 1] n

end

end A373447.P16829879129704158808

namespace A373447

/-- `ogf((1+3x+5x^2+4x^3+x^4-x^5-x^6)/(1-x^2-2x^3-x^4+x^6))` -/
def P16829879129704158808.Spec : Prop :=
  ∀ n, P16829879129704158808.a n = A373447 n

/-- Found by the tactic `generating_function`. -/
theorem P16829879129704158808.correct : P16829879129704158808.Spec := by
  sequence_tactic Tactics.generating_function [A373447] [A373447.P16829879129704158808.a, A373447.P18091517115601199307.a] [] {numerator := [1, 3, 5, 4, 1, -1, -1], denominator := [1, 0, -1, -2, -1, 0, 1], expansion := "program", seeds := 7, shifts := [2, 3, 4, 6], features := []}

end A373447

/-! ## A373447.P18091517115601199307

`a(n-2)+2*a(n-3)+a(n-4)-a(n-6)` with `a(0)=1, a(1)=3, a(2)=6, a(3)=9, a(4)=14, a(5)=23, a(6)=36`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373447

/-- `a(n-2)+2*a(n-3)+a(n-4)-a(n-6)` -/
def P18091517115601199307.Spec : Prop :=
  ∀ n, P18091517115601199307.a n = A373447 n

theorem P18091517115601199307.correct : P18091517115601199307.Spec := by
  intro n
  simp only [A373447]

end A373447

/-! ## A373447.P8905884257631835912

`A002024(A187004(n+1))`
-/

namespace A373447.P8905884257631835912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A187004 (n + 1)).toNat

end

end A373447.P8905884257631835912

namespace A373447

/-- `A002024(A187004(n+1))` -/
def P8905884257631835912.Spec : Prop :=
  ∀ n, P8905884257631835912.a n = A373447 n

end A373447

/-! ## A373447.P7688534926327034145

`A002865(2*(n+1))+A001221(A058409(n))`
-/

namespace A373447.P7688534926327034145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (2 * (n + 1)) + A001221 (A058409 n).toNat

end

end A373447.P7688534926327034145

namespace A373447

/-- `A002865(2*(n+1))+A001221(A058409(n))` -/
def P7688534926327034145.Spec : Prop :=
  ∀ n, P7688534926327034145.a n = A373447 n

end A373447

/-!
# A373448: 10^n-th binary palindrome.

The programs for A373448, the canonical program `A373448.P738136565750743419` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373448 has offset 0).

The definition of A373448 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A006995, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373448.P738136565750743419

`A006995(10^n)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A373448

/-- `A006995(10^n)` -/
def P738136565750743419.Spec : Prop :=
  ∀ n, P738136565750743419.a n = A373448 n

theorem P738136565750743419.correct : P738136565750743419.Spec := by
  intro n
  simp only [A373448]

end A373448

/-!
# A373449: Number A(n,k) of (binary) heaps of length n whose element set is a subset of [k]; square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A373449, there is no canonical definition to state claims against.
-/

/-! ## A373449.P17622954403130483827

`A290353(A253723(n+1))`
-/

namespace A373449.P17622954403130483827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290353 (A253723 (n + 1)).toNat

end

end A373449.P17622954403130483827

/-!
# A373450: Number of (binary) heaps of length n whose element set is a subset of [n].

The programs for A373450, there is no canonical definition to state claims against.
-/

/-! ## A373450.P10172356087134494539

`∑{#}[n, C(n, #)*A373451(C(n+1, 2)+#)]`
-/

namespace A373450.P10172356087134494539
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A373451 (Nat.choose (n + 1) 2 + k)

end

end A373450.P10172356087134494539

/-! ## A373450.P4787933618683163653

`A373449(C(n+n+1, 2)+n)`
-/

namespace A373450.P4787933618683163653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373449 (Nat.choose (n + n + 1) 2 + n)

end

end A373450.P4787933618683163653

/-! ## A373450.P2263854157774791825

`A373449(∑[4*n])`
-/

namespace A373450.P2263854157774791825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373449 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A373450.P2263854157774791825

/-!
# A373451: Number T(n,k) of (binary) heaps of length n whose element set equals [k]; triangle T(n,k), n>=0, 0<=k<=n, read by rows.

The programs for A373451, there is no canonical definition to state claims against.
-/

/-! ## A373451.P16020711188247425435

`A255270(A256117(n)²)`
-/

namespace A373451.P16020711188247425435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255270 (A256117 n ^ 2).toNat

end

end A373451.P16020711188247425435

/-! ## A373451.P8616890896305727395

`A000196(A256117(n)%A134930(3*n+5))`
-/

namespace A373451.P8616890896305727395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (Int.tmod (A256117 n) (A134930 (3 * n + 5))).toNat

end

end A373451.P8616890896305727395

/-! ## A373451.P8143133552349221863

`A324173(n)+A178780(A068047(n+1))`
-/

namespace A373451.P8143133552349221863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324173 n + A178780 (A068047 (n + 1)).toNat

end

end A373451.P8143133552349221863

/-! ## A373451.P4893345579207414872

`A092234(A256116(n))`
-/

namespace A373451.P4893345579207414872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092234 (A256116 n).toNat

end

end A373451.P4893345579207414872

/-! ## A373451.P2659107099163972188

`A216763(A135313(n))`
-/

namespace A373451.P2659107099163972188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216763 (A135313 n).toNat

end

end A373451.P2659107099163972188

/-!
# A373452: Number of (binary) heaps of length n whose element set equals [k] (for some k <= n).

The programs for A373452, there is no canonical definition to state claims against.
-/

/-! ## A373452.P12191857680415754399

`∑{#}[n, A373451(C(n+1, 2)+#)]`
-/

namespace A373452.P12191857680415754399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A373451 (Nat.choose (n + 1) 2 + k)

end

end A373452.P12191857680415754399

/-! ## A373452.P13116723578436098679

`A110277(A032158(n))`
-/

namespace A373452.P13116723578436098679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110277 (A032158 n).toNat

end

end A373452.P13116723578436098679

/-! ## A373452.P10066429514659480360

`A371286(A108071(n+1))`
-/

namespace A373452.P10066429514659480360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371286 (A108071 (n + 1)).toNat

end

end A373452.P10066429514659480360

/-!
# A373453: Iterate the function x <- phi(sigma(x)). The sequence has the smallest member of cycles of length 3.

The programs for A373453, there is no canonical definition to state claims against.
-/

/-! ## A373453.P17645584268343353992

`A067884(A000322(n)*A056911(2*n+3))`
-/

namespace A373453.P17645584268343353992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067884 (A000322 n * A056911 (2 * n + 3)).toNat

end

end A373453.P17645584268343353992

/-!
# A373455: Number of interval posets of permutations of size n, considered up to isomorphism.

The programs for A373455, there is no canonical definition to state claims against.
-/

/-! ## A373455.P5279912394528882281

`A023193(A119254(n))`
-/

namespace A373455.P5279912394528882281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023193 (A119254 n).toNat

end

end A373455.P5279912394528882281

/-! ## A373455.P11532347302516191961

`A046155(A125657(n))`
-/

namespace A373455.P11532347302516191961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046155 (A125657 n).toNat

end

end A373455.P11532347302516191961

/-! ## A373455.P5535240302745576724

`A225086(A320650(n))`
-/

namespace A373455.P5535240302745576724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225086 (A320650 n).toNat

end

end A373455.P5535240302745576724

/-!
# A373456: Number of tree interval posets of permutations of size n, considered up to isomorphism.

The programs for A373456, there is no canonical definition to state claims against.
-/

/-! ## A373456.P1228464466742869243

`A385991(A000110(n)-A287135(n))`
-/

namespace A373456.P1228464466742869243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385991 (A000110 n - A287135 n).toNat

end

end A373456.P1228464466742869243

/-!
# A373458: Expansion of Sum_{p prime} x^p/(1 - p*x^p).

The programs for A373458, the canonical program `A373458.P15035220634719010158` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373458 has offset 1).

The definition of A373458 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 632 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373458.P15035220634719010158

`∑{p}[n+1, #^floor(n/#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373458

/-- `∑{p}[n+1, #^floor(n/#)]` -/
def P15035220634719010158.Spec : Prop :=
  ∀ n, P15035220634719010158.a n = (A373458 (n + 1) : ℚ)

end A373458

/-! ## A373458.P8599024362478849400

`A171453(A374431(n+1))`
-/

namespace A373458.P8599024362478849400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171453 (A374431 (n + 1)).toNat

end

end A373458.P8599024362478849400

namespace A373458

/-- `A171453(A374431(n+1))` -/
def P8599024362478849400.Spec : Prop :=
  ∀ n, P8599024362478849400.a n = A373458 (n + 1)

end A373458

/-!
# A373459: Expansion of Sum_{p prime} x^p/(1 - (p*x)^p).

The programs for A373459, the canonical program `A373459.P1230800658281002445` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373459 has offset 1).

The definition of A373459 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373459.P1230800658281002445

`∑{p}[n+1, #^(n+1-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373459

/-- `∑{p}[n+1, #^(n+1-#)]` -/
def P1230800658281002445.Spec : Prop :=
  ∀ n, P1230800658281002445.a n = (A373459 (n + 1) : ℚ)

end A373459

/-!
# A373460: Numbers k such that k and k+1 both have an equal number of even and odd digits.

The programs for A373460, there is no canonical definition to state claims against.
-/

/-! ## A373460.P6804316205777139779

`∩[A227870(n+1)-1, A227870(n+1)]`
-/

namespace A373460.P6804316205777139779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227870 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227870 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373460.P6804316205777139779

/-! ## A373460.P18315737847173403460

`∩[A227870(n+1), A023443(A227870(n+1))]`
-/

namespace A373460.P18315737847173403460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227870 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A227870 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373460.P18315737847173403460

/-! ## A373460.P9383417721897965754

`A227870(∑[A077045(n)*A243830(2*n)+10])`
-/

namespace A373460.P9383417721897965754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077045 n * A243830 (2 * n) + 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227870 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A373460.P9383417721897965754

/-!
# A373463: Expansion of 1/((1 + x)^5 - 2*x^5).

The programs for A373463, the canonical program `A373463.P9880612305745563483` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373463 has offset 0).

The definition of A373463 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1+5x+10x^2+10x^3+5x^4-x^5))` (program `A373463.P9880612305745563483`, by `A373463.P9880612305745563483.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373463.P9880612305745563483

`ogf(1/(1+5x+10x^2+10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373463

/-- `ogf(1/(1+5x+10x^2+10x^3+5x^4-x^5))` -/
def P9880612305745563483.Spec : Prop :=
  ∀ n, P9880612305745563483.a n = A373463 n

theorem P9880612305745563483.correct : P9880612305745563483.Spec := by
  intro n
  simp only [A373463]

end A373463

/-! ## A373463.P4118355346009786808

`(-1)^n*∑{#}[floor(n/5), (-2)^#*C(n+4, 5*#+4)]`
-/

namespace A373463.P4118355346009786808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 5⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (∑ k ∈ Finset.range (f1 n + 1).toNat, (-2) ^ k * (Nat.choose (n + 4) (5 * k + 4) : ℤ))

end

end A373463.P4118355346009786808

namespace A373463

/-- `(-1)^n*∑{#}[floor(n/5), (-2)^#*C(n+4, 5*#+4)]` -/
def P4118355346009786808.Spec : Prop :=
  ∀ n, P4118355346009786808.a n = A373463 n

end A373463

/-!
# A373464: Largest of a quadruple of primes p[1..4] such that (p[k]+1, k=1..4) is in geometric progression.

The programs for A373464, there is no canonical definition to state claims against.
-/

/-! ## A373464.P2225896503832420756

`A055211(eq[2, A068348(n+1)])`
-/

namespace A373464.P2225896503832420756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068348 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055211 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A373464.P2225896503832420756

/-!
# A373470: First differences of A043555 = number of runs in base-3 representation of n.

The programs for A373470, the canonical program `A373470.P8197949945481650246` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373470 has offset 0).

The definition of A373470 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A043555, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373470.P8197949945481650246

`A043555(n+1)-A043555(n)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373470

/-- `A043555(n+1)-A043555(n)` -/
def P8197949945481650246.Spec : Prop :=
  ∀ n, P8197949945481650246.a n = A373470 n

theorem P8197949945481650246.correct : P8197949945481650246.Spec := by
  intro n
  simp only [A373470]

end A373470

/-! ## A373470.P5266100015004168647

`Δ[A043555(n)]`
-/

namespace A373470.P5266100015004168647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043555 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373470.P5266100015004168647

namespace A373470

/-- `Δ[A043555(n)]` -/
def P5266100015004168647.Spec : Prop :=
  ∀ n, P5266100015004168647.a n = A373470 n

/-- Found by the tactic `unfold`. -/
theorem P5266100015004168647.correct : P5266100015004168647.Spec := by
  sequence_tactic Tactics.unfold [A373470] [A373470.P5266100015004168647.f1, A373470.P5266100015004168647.a, A373470.P8197949945481650246.a] []

end A373470

/-! ## A373470.P13842301741756292002

`Δ[A043556(A023717(n))]`
-/

namespace A373470.P13842301741756292002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043556 (A023717 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373470.P13842301741756292002

namespace A373470

/-- `Δ[A043556(A023717(n))]` -/
def P13842301741756292002.Spec : Prop :=
  ∀ n, P13842301741756292002.a n = A373470 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13842301741756292002.correct : P13842301741756292002.Spec := by
  sequence_tactic Tactics.offset_window_closers [A373470] [A373470.P13842301741756292002.f1, A373470.P13842301741756292002.a, A373470.P8197949945481650246.a] []

end A373470

/-! ## A373470.P9677643190384998307

`Δ[A043556(A023713(1+n))]`
-/

namespace A373470.P9677643190384998307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043556 (A023713 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373470.P9677643190384998307

namespace A373470

/-- `Δ[A043556(A023713(1+n))]` -/
def P9677643190384998307.Spec : Prop :=
  ∀ n, P9677643190384998307.a n = A373470 n

end A373470

/-! ## A373470.P12253903713001783533

`A043556(A006288(n+1))-A043556(A006288(n))`
-/

namespace A373470.P12253903713001783533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043556 (A006288 (n + 1)).toNat - A043556 (A006288 n).toNat

end

end A373470.P12253903713001783533

namespace A373470

/-- `A043556(A006288(n+1))-A043556(A006288(n))` -/
def P12253903713001783533.Spec : Prop :=
  ∀ n, P12253903713001783533.a n = A373470 n

end A373470

/-! ## A373470.P8776289305772908927

`Δ[A043562(A007089(n))]`
-/

namespace A373470.P8776289305772908927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043562 (A007089 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373470.P8776289305772908927

namespace A373470

/-- `Δ[A043562(A007089(n))]` -/
def P8776289305772908927.Spec : Prop :=
  ∀ n, P8776289305772908927.a n = A373470 n

end A373470

/-! ## A373470.P8160191798406398922

`Δ[A043562(A046031(n))]`
-/

namespace A373470.P8160191798406398922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043562 (A046031 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373470.P8160191798406398922

namespace A373470

/-- `Δ[A043562(A046031(n))]` -/
def P8160191798406398922.Spec : Prop :=
  ∀ n, P8160191798406398922.a n = A373470 n

end A373470

/-!
# A373471: Primes indices of nonzero bits in Pi (A256108).

The programs for A373471, there is no canonical definition to state claims against.
-/

/-! ## A373471.P11213300055499407554

`p?[A256108(n+1)]`
-/

namespace A373471.P11213300055499407554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A373471.P11213300055499407554

/-! ## A373471.P12405927477372842587

`p?[∑[A320298(n+2)]]`
-/

namespace A373471.P12405927477372842587
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320298 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A373471.P12405927477372842587

/-! ## A373471.P18167300770543441026

`p?[A004711(n+1)-2]`
-/

namespace A373471.P18167300770543441026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004711 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A373471.P18167300770543441026

/-! ## A373471.P3483927695560353861

`filter[A256108(n+3), A010051(#)]`
-/

namespace A373471.P3483927695560353861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A373471.P3483927695560353861

/-! ## A373471.P15447082683988816720

`∩[A000040(n+1), A256108(n+1)]`
-/

namespace A373471.P15447082683988816720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373471.P15447082683988816720

/-! ## A373471.P8907747002380735569

`∩[A004139(n+1), A256108(n+1)]`
-/

namespace A373471.P8907747002380735569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373471.P8907747002380735569

/-! ## A373471.P2398314141158474227

`∩[A006005(n+1), A256108(n+1)]`
-/

namespace A373471.P2398314141158474227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373471.P2398314141158474227

/-! ## A373471.P5493892841334936731

`∩[A008578(n+1), A256108(n+1)]`
-/

namespace A373471.P5493892841334936731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373471.P5493892841334936731

/-! ## A373471.P8742044346510339446

`∩[A033946(n+1), A256108(n+1)]`
-/

namespace A373471.P8742044346510339446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373471.P8742044346510339446

/-! ## A373471.P9794441786560259284

`∩[A045319(n+1), A256108(n+1)]`
-/

namespace A373471.P9794441786560259284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373471.P9794441786560259284

/-! ## A373471.P9889149091967895133

`∩[A046022(n+1), A256108(n+1)]`
-/

namespace A373471.P9889149091967895133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373471.P9889149091967895133

/-! ## A373471.P14490305184855387518

`∩[A065091(n+1), A256108(n+1)]`
-/

namespace A373471.P14490305184855387518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373471.P14490305184855387518

/-! ## A373471.P58401411527021917

`∩[A066050(n+1), A256108(n+1)]`
-/

namespace A373471.P58401411527021917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373471.P58401411527021917

/-! ## A373471.P4567876021512640358

`∩[A067126(n+1), A256108(n+1)]`
-/

namespace A373471.P4567876021512640358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373471.P4567876021512640358

/-! ## A373471.P13509808082303726561

`∩[A175787(n+1), A256108(n+1)]`
-/

namespace A373471.P13509808082303726561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373471.P13509808082303726561

/-! ## A373471.P11098558911366678294

`∩[A193339(n+1), A256108(n+1)]`
-/

namespace A373471.P11098558911366678294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193339 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373471.P11098558911366678294

/-! ## A373471.P2961964508855939462

`p?[n*A004601(n+3)]`
-/

namespace A373471.P2961964508855939462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A004601 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A373471.P2961964508855939462

/-! ## A373471.P3067470410581330158

`filter[A256108(n+3), A080339(#)]`
-/

namespace A373471.P3067470410581330158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A373471.P3067470410581330158

/-! ## A373471.P6498514321783268184

`filter[A256108(n+3), A080545(#)]`
-/

namespace A373471.P6498514321783268184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256108 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080545 (f1 j).toNat = 1) n)

end

end A373471.P6498514321783268184

/-!
# A373472: a(n) = 1 if A001414(n) and A059975(n) are both multiples of 3, otherwise 0, where A001414 and A059975 are fully additive with a(p) = p and a(p) = p-1, respectively.

The programs for A373472, the canonical program `A373472.P9926559519349297162` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373472 has offset 1).

The definition of A373472 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373472.P6280774822501526909

`Δ[fp[A373473(n+1)]]`
-/

namespace A373472.P6280774822501526909
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373473 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373472.P6280774822501526909

namespace A373472

/-- `Δ[fp[A373473(n+1)]]` -/
def P6280774822501526909.Spec : Prop :=
  ∀ n, P6280774822501526909.a n = A373472 (n + 1)

end A373472

/-! ## A373472.P12824920170080699759

`char[A373473(1+n)-1]`
-/

namespace A373472.P12824920170080699759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373473 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373472.P12824920170080699759

namespace A373472

/-- `char[A373473(1+n)-1]` -/
def P12824920170080699759.Spec : Prop :=
  ∀ n, (P12824920170080699759.a n : ℤ) = A373472 (n + 1)

end A373472

/-! ## A373472.P14618344396758992609

`A373372(2^A373369(1+n))`
-/

namespace A373472.P14618344396758992609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373372 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A373369 (1 + n) : ℤ))).toNat

end

end A373472.P14618344396758992609

namespace A373472

/-- `A373372(2^A373369(1+n))` -/
def P14618344396758992609.Spec : Prop :=
  ∀ n, P14618344396758992609.a n = A373472 (n + 1)

end A373472

/-! ## A373472.P8060567468717258096

`A373371(1+n)*A373975(n+1)`
-/

namespace A373472.P8060567468717258096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373371 (1 + n) * A373975 (n + 1)

end

end A373472.P8060567468717258096

namespace A373472

/-- `A373371(1+n)*A373975(n+1)` -/
def P8060567468717258096.Spec : Prop :=
  ∀ n, P8060567468717258096.a n = A373472 (n + 1)

end A373472

/-! ## A373472.P9980214962111457330

`and(A373371(n+1), A373975(n+1))`
-/

namespace A373472.P9980214962111457330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A373371 (n + 1)) (A373975 (n + 1))

end

end A373472.P9980214962111457330

namespace A373472

/-- `and(A373371(n+1), A373975(n+1))` -/
def P9980214962111457330.Spec : Prop :=
  ∀ n, P9980214962111457330.a n = A373472 (n + 1)

end A373472

/-! ## A373472.P7162798884385605160

`A373371(n+1)*A373371(2^∑{e}[1+n, #])`
-/

namespace A373472.P7162798884385605160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373371 (n + 1) * A373371 (2 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p))

end

end A373472.P7162798884385605160

namespace A373472

/-- `A373371(n+1)*A373371(2^∑{e}[1+n, #])` -/
def P7162798884385605160.Spec : Prop :=
  ∀ n, P7162798884385605160.a n = A373472 (n + 1)

end A373472

/-! ## A373472.P9926559519349297162

`(1-∑{e}[n+1, #]²%3)*A369643(A038502(n+1))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A373472

/-- `(1-∑{e}[n+1, #]²%3)*A369643(A038502(n+1))` -/
def P9926559519349297162.Spec : Prop :=
  ∀ n, P9926559519349297162.a n = A373472 (n + 1)

theorem P9926559519349297162.correct : P9926559519349297162.Spec := by
  intro n
  simp only [A373472, Nat.add_sub_cancel]

end A373472

/-! ## A373472.P11817060710586269015

`A079978(A001222(n+1))*A373371(n+1)`
-/

namespace A373472.P11817060710586269015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A001222 (n + 1)).toNat * A373371 (n + 1)

end

end A373472.P11817060710586269015

namespace A373472

/-- `A079978(A001222(n+1))*A373371(n+1)` -/
def P11817060710586269015.Spec : Prop :=
  ∀ n, P11817060710586269015.a n = A373472 (n + 1)

end A373472

/-! ## A373472.P13251890349915029215

`A079978(gcd(A001222(n+1), A001414(n+1)))`
-/

namespace A373472.P13251890349915029215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (Int.gcd (A001222 (n + 1)) (A001414 (n + 1)))

end

end A373472.P13251890349915029215

namespace A373472

/-- `A079978(gcd(A001222(n+1), A001414(n+1)))` -/
def P13251890349915029215.Spec : Prop :=
  ∀ n, P13251890349915029215.a n = A373472 (n + 1)

end A373472

/-! ## A373472.P16599126469929033809

`(2-A130196(∑{e}[n+1, #]))*A369643(A038502(n+1))`
-/

namespace A373472.P16599126469929033809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A130196 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) * A369643 (A038502 (n + 1)).toNat

end

end A373472.P16599126469929033809

namespace A373472

/-- `(2-A130196(∑{e}[n+1, #]))*A369643(A038502(n+1))` -/
def P16599126469929033809.Spec : Prop :=
  ∀ n, P16599126469929033809.a n = A373472 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16599126469929033809.correct : P16599126469929033809.Spec := by
  sequence_tactic Tactics.unfold_references [A373472] [A373472.P16599126469929033809.f1, A373472.P16599126469929033809.a, A373472.P9926559519349297162.f1, A373472.P9926559519349297162.a] [A038502, A038502.P13149226578735079959.a, A130196, A130196.P7264130166430657238.a, A369643, A369643.P13743877449333020422.a, A079978, A079978.P10382542118278163374.a, A083345, A083345.P17056663291398447745.a, A342001, A342001.P4805983025243635594.a, A369008, A369008.P206606723966136315.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003557, A003557.P6364735403900941810.a, A085731, A085731.P17818604226734037125.a] {features := []}

end A373472

/-! ## A373472.P16837476093730763371

`A369658((2-A130196(∑{e}[n+1, #]))*A038502(n+1))`
-/

namespace A373472.P16837476093730763371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369658 ((2 - A130196 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) * A038502 (n + 1)).toNat

end

end A373472.P16837476093730763371

namespace A373472

/-- `A369658((2-A130196(∑{e}[n+1, #]))*A038502(n+1))` -/
def P16837476093730763371.Spec : Prop :=
  ∀ n, P16837476093730763371.a n = A373472 (n + 1)

end A373472

/-! ## A373472.P13071050870587209812

`A010057(A068794(n+1))*A369643(A038502(n+1))`
-/

namespace A373472.P13071050870587209812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010057 (A068794 (n + 1)).toNat * A369643 (A038502 (n + 1)).toNat

end

end A373472.P13071050870587209812

namespace A373472

/-- `A010057(A068794(n+1))*A369643(A038502(n+1))` -/
def P13071050870587209812.Spec : Prop :=
  ∀ n, P13071050870587209812.a n = A373472 (n + 1)

end A373472

/-!
# A373473: Numbers k such that A001414(k) and A059975(k) are both multiples of 3, where A001414 and A059975 are fully additive with a(p) = p and a(p) = p-1, respectively.

The programs for A373473, the canonical program `A373473.P12116904307053985547` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373473 has offset 1).

The definition of A373473 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5648 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373473.P1701448326364203155

`filter[A305800(n+1), A373472(#)]`
-/

namespace A373473.P1701448326364203155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305800 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P1701448326364203155

namespace A373473

/-- `filter[A305800(n+1), A373472(#)]` -/
def P1701448326364203155.Spec : Prop :=
  ∀ n, P1701448326364203155.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P512377263531602683

`filter[A305801(n+1), A373472(#)]`
-/

namespace A373473.P512377263531602683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P512377263531602683

namespace A373473

/-- `filter[A305801(n+1), A373472(#)]` -/
def P512377263531602683.Spec : Prop :=
  ∀ n, P512377263531602683.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P6621089389522383112

`filter[A305890(n+1), A373472(#)]`
-/

namespace A373473.P6621089389522383112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P6621089389522383112

namespace A373473

/-- `filter[A305890(n+1), A373472(#)]` -/
def P6621089389522383112.Spec : Prop :=
  ∀ n, P6621089389522383112.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P6280866344536433336

`filter[A305900(n+1), A373472(#)]`
-/

namespace A373473.P6280866344536433336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P6280866344536433336

namespace A373473

/-- `filter[A305900(n+1), A373472(#)]` -/
def P6280866344536433336.Spec : Prop :=
  ∀ n, P6280866344536433336.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P4548306267140975439

`filter[A305903(n+1), A373472(#)]`
-/

namespace A373473.P4548306267140975439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P4548306267140975439

namespace A373473

/-- `filter[A305903(n+1), A373472(#)]` -/
def P4548306267140975439.Spec : Prop :=
  ∀ n, P4548306267140975439.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P15537861026915769425

`filter[A305976(n+1), A373472(#)]`
-/

namespace A373473.P15537861026915769425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P15537861026915769425

namespace A373473

/-- `filter[A305976(n+1), A373472(#)]` -/
def P15537861026915769425.Spec : Prop :=
  ∀ n, P15537861026915769425.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P3471439675054315449

`filter[A305979(n+1), A373472(#)]`
-/

namespace A373473.P3471439675054315449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P3471439675054315449

namespace A373473

/-- `filter[A305979(n+1), A373472(#)]` -/
def P3471439675054315449.Spec : Prop :=
  ∀ n, P3471439675054315449.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P7548457702130153581

`filter[A319704(n+1), A373472(#)]`
-/

namespace A373473.P7548457702130153581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P7548457702130153581

namespace A373473

/-- `filter[A319704(n+1), A373472(#)]` -/
def P7548457702130153581.Spec : Prop :=
  ∀ n, P7548457702130153581.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P10290023538568786880

`filter[A319707(n+1), A373472(#)]`
-/

namespace A373473.P10290023538568786880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P10290023538568786880

namespace A373473

/-- `filter[A319707(n+1), A373472(#)]` -/
def P10290023538568786880.Spec : Prop :=
  ∀ n, P10290023538568786880.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P12177504411959069826

`filter[A331304(n+1), A373472(#)]`
-/

namespace A373473.P12177504411959069826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P12177504411959069826

namespace A373473

/-- `filter[A331304(n+1), A373472(#)]` -/
def P12177504411959069826.Spec : Prop :=
  ∀ n, P12177504411959069826.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P151205336664232668

`filter[A379000(n+1), A373472(#)]`
-/

namespace A373473.P151205336664232668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P151205336664232668

namespace A373473

/-- `filter[A379000(n+1), A373472(#)]` -/
def P151205336664232668.Spec : Prop :=
  ∀ n, P151205336664232668.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P15812372477153458485

`filter[A305901(n+1), A373472(#)]`
-/

namespace A373473.P15812372477153458485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P15812372477153458485

namespace A373473

/-- `filter[A305901(n+1), A373472(#)]` -/
def P15812372477153458485.Spec : Prop :=
  ∀ n, P15812372477153458485.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P11291774548763555191

`filter[A300827(n+1), A373472(#)]`
-/

namespace A373473.P11291774548763555191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300827 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P11291774548763555191

namespace A373473

/-- `filter[A300827(n+1), A373472(#)]` -/
def P11291774548763555191.Spec : Prop :=
  ∀ n, P11291774548763555191.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P18059995898591224683

`filter[A324401(n+1), A373472(#)]`
-/

namespace A373473.P18059995898591224683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P18059995898591224683

namespace A373473

/-- `filter[A324401(n+1), A373472(#)]` -/
def P18059995898591224683.Spec : Prop :=
  ∀ n, P18059995898591224683.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P1236419275218403357

`filter[A305902(n+1), A373472(#)]`
-/

namespace A373473.P1236419275218403357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305902 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P1236419275218403357

namespace A373473

/-- `filter[A305902(n+1), A373472(#)]` -/
def P1236419275218403357.Spec : Prop :=
  ∀ n, P1236419275218403357.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P5226699726890739816

`filter[A319701(n+1), A373472(#)]`
-/

namespace A373473.P5226699726890739816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319701 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P5226699726890739816

namespace A373473

/-- `filter[A319701(n+1), A373472(#)]` -/
def P5226699726890739816.Spec : Prop :=
  ∀ n, P5226699726890739816.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P18365789950531757522

`filter[A319702(n+1), A373472(#)]`
-/

namespace A373473.P18365789950531757522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319702 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P18365789950531757522

namespace A373473

/-- `filter[A319702(n+1), A373472(#)]` -/
def P18365789950531757522.Spec : Prop :=
  ∀ n, P18365789950531757522.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P12116904307053985547

`eq[1, A373472(n+1)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A373473

/-- `eq[1, A373472(n+1)]+1` -/
def P12116904307053985547.Spec : Prop :=
  ∀ n, (P12116904307053985547.a n : ℤ) = A373473 (n + 1)

theorem P12116904307053985547.correct : P12116904307053985547.Spec := by
  intro n
  simp only [A373473, Nat.add_sub_cancel]

end A373473

/-! ## A373473.P3096106993671891382

`filter[A326203(n+1), A373472(#)]`
-/

namespace A373473.P3096106993671891382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P3096106993671891382

namespace A373473

/-- `filter[A326203(n+1), A373472(#)]` -/
def P3096106993671891382.Spec : Prop :=
  ∀ n, P3096106993671891382.a n = A373473 (n + 1)

end A373473

/-! ## A373473.P8154759982423137100

`filter[A346488(n+1), A373472(#)]`
-/

namespace A373473.P8154759982423137100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346488 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373472 (f1 j).toNat = 1) n)

end

end A373473.P8154759982423137100

namespace A373473

/-- `filter[A346488(n+1), A373472(#)]` -/
def P8154759982423137100.Spec : Prop :=
  ∀ n, P8154759982423137100.a n = A373473 (n + 1)

end A373473

/-!
# A373474: a(n) = 1 if A001414(n) and A083345(n) are both multiples of 3, otherwise 0, where A001414 is fully additive with a(p) = p, and A083345 is the numerator of the fully additive function with a(p) = 1/p.

The programs for A373474, the canonical program `A373474.P16106440629480878009` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373474 has offset 1).

The definition of A373474 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373474.P16106440629480878009

`A369658(1+n)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373474

/-- `A369658(1+n)` -/
def P16106440629480878009.Spec : Prop :=
  ∀ n, P16106440629480878009.a n = A373474 (n + 1)

theorem P16106440629480878009.correct : P16106440629480878009.Spec := by
  intro n
  simp only [A373474, Nat.add_sub_cancel]

end A373474

/-! ## A373474.P9410046186901007453

`Δ[fp[A369659(n+1)]]`
-/

namespace A373474.P9410046186901007453
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369659 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373474.P9410046186901007453

namespace A373474

/-- `Δ[fp[A369659(n+1)]]` -/
def P9410046186901007453.Spec : Prop :=
  ∀ n, P9410046186901007453.a n = A373474 (n + 1)

end A373474

/-! ## A373474.P1326524910621970421

`Δ[fp[A373475(n+1)]]`
-/

namespace A373474.P1326524910621970421
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373475 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373474.P1326524910621970421

namespace A373474

/-- `Δ[fp[A373475(n+1)]]` -/
def P1326524910621970421.Spec : Prop :=
  ∀ n, P1326524910621970421.a n = A373474 (n + 1)

end A373474

/-! ## A373474.P13199990260117008278

`char[A369659(1+n)-1]`
-/

namespace A373474.P13199990260117008278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369659 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373474.P13199990260117008278

namespace A373474

/-- `char[A369659(1+n)-1]` -/
def P13199990260117008278.Spec : Prop :=
  ∀ n, (P13199990260117008278.a n : ℤ) = A373474 (n + 1)

end A373474

/-! ## A373474.P627673194744086019

`char[eq[1, A369658(n)]-1]`
-/

namespace A373474.P627673194744086019
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369658 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373474.P627673194744086019

namespace A373474

/-- `char[eq[1, A369658(n)]-1]` -/
def P627673194744086019.Spec : Prop :=
  ∀ n, (P627673194744086019.a n : ℤ) = A373474 (n + 1)

end A373474

/-! ## A373474.P17383268308600237591

`A079978(A373363(n+1))`
-/

namespace A373474.P17383268308600237591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A373363 (n + 1)).toNat

end

end A373474.P17383268308600237591

namespace A373474

/-- `A079978(A373363(n+1))` -/
def P17383268308600237591.Spec : Prop :=
  ∀ n, P17383268308600237591.a n = A373474 (n + 1)

end A373474

/-! ## A373474.P13930612565294643847

`Δ[A023449(∑[A369658(n)])]`
-/

namespace A373474.P13930612565294643847
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369658 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023449 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373474.P13930612565294643847

namespace A373474

/-- `Δ[A023449(∑[A369658(n)])]` -/
def P13930612565294643847.Spec : Prop :=
  ∀ n, P13930612565294643847.a n = A373474 (n + 1)

end A373474

/-! ## A373474.P4613470940185629531

`(A122434(n)*A373371(n+1))²`
-/

namespace A373474.P4613470940185629531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A122434 n * A373371 (n + 1)) ^ 2

end

end A373474.P4613470940185629531

namespace A373474

/-- `(A122434(n)*A373371(n+1))²` -/
def P4613470940185629531.Spec : Prop :=
  ∀ n, P4613470940185629531.a n = A373474 (n + 1)

end A373474

/-! ## A373474.P1567681493095071968

`(A122434(n)*A373477(n+1))²`
-/

namespace A373474.P1567681493095071968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A122434 n * A373477 (n + 1)) ^ 2

end

end A373474.P1567681493095071968

namespace A373474

/-- `(A122434(n)*A373477(n+1))²` -/
def P1567681493095071968.Spec : Prop :=
  ∀ n, P1567681493095071968.a n = A373474 (n + 1)

end A373474

/-! ## A373474.P2268096008649346813

`A011655((n+1)*A359430(n+1))`
-/

namespace A373474.P2268096008649346813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 ((n + 1 : ℤ) * A359430 (n + 1)).toNat

end

end A373474.P2268096008649346813

namespace A373474

/-- `A011655((n+1)*A359430(n+1))` -/
def P2268096008649346813.Spec : Prop :=
  ∀ n, P2268096008649346813.a n = A373474 (n + 1)

end A373474

/-! ## A373474.P15879834703945678106

`A168182((n+1)*A359430(n+1))`
-/

namespace A373474.P15879834703945678106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168182 ((n + 1 : ℤ) * A359430 (n + 1)).toNat

end

end A373474.P15879834703945678106

namespace A373474

/-- `A168182((n+1)*A359430(n+1))` -/
def P15879834703945678106.Spec : Prop :=
  ∀ n, P15879834703945678106.a n = A373474 (n + 1)

end A373474

/-! ## A373474.P14780673931307534120

`A359430(n+1)-A267142(n+1)`
-/

namespace A373474.P14780673931307534120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359430 (n + 1) - A267142 (n + 1)

end

end A373474.P14780673931307534120

namespace A373474

/-- `A359430(n+1)-A267142(n+1)` -/
def P14780673931307534120.Spec : Prop :=
  ∀ n, P14780673931307534120.a n = A373474 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14780673931307534120.correct : P14780673931307534120.Spec := by
  sequence_tactic Tactics.unfold_references [A373474] [A373474.P14780673931307534120.a, A373474.P16106440629480878009.a] [A267142, A267142.P11373621394525276514.a, A359430, A359430.P332625973379969903.a, A369658, A369658.P409423305445294084.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A011655, A011655.P15232422005463079339.a, A079978, A079978.P10382542118278163374.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a] {features := []}

end A373474

/-! ## A373474.P1824828274224134287

`A204418(n+2)*A359430(n+1)`
-/

namespace A373474.P1824828274224134287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204418 (n + 2) * A359430 (n + 1)

end

end A373474.P1824828274224134287

namespace A373474

/-- `A204418(n+2)*A359430(n+1)` -/
def P1824828274224134287.Spec : Prop :=
  ∀ n, P1824828274224134287.a n = A373474 (n + 1)

end A373474

/-! ## A373474.P8673661676860143606

`((A129283(2*(n+1))+C(n, 5)+1)%3)%2`
-/

namespace A373474.P8673661676860143606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A129283 (2 * (n + 1)) + (Nat.choose n 5 : ℤ) + 1) 3) 2

end

end A373474.P8673661676860143606

namespace A373474

/-- `((A129283(2*(n+1))+C(n, 5)+1)%3)%2` -/
def P8673661676860143606.Spec : Prop :=
  ∀ n, P8673661676860143606.a n = A373474 (n + 1)

end A373474

/-! ## A373474.P15273344310554938029

`and(∑[A024494(n+1)], A373371(n+1))`
-/

namespace A373474.P15273344310554938029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024494 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f1 j) (A373371 (n + 1))

end

end A373474.P15273344310554938029

namespace A373474

/-- `and(∑[A024494(n+1)], A373371(n+1))` -/
def P15273344310554938029.Spec : Prop :=
  ∀ n, P15273344310554938029.a n = A373474 (n + 1)

end A373474

/-! ## A373474.P12057402582662995284

`and(A052962(n), A373371(n+1))`
-/

namespace A373474.P12057402582662995284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A052962 n) (A373371 (n + 1))

end

end A373474.P12057402582662995284

namespace A373474

/-- `and(A052962(n), A373371(n+1))` -/
def P12057402582662995284.Spec : Prop :=
  ∀ n, P12057402582662995284.a n = A373474 (n + 1)

end A373474

/-! ## A373474.P18428115352468181502

`and(A052962(n), A373477(n+1))`
-/

namespace A373474.P18428115352468181502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A052962 n) (A373477 (n + 1))

end

end A373474.P18428115352468181502

namespace A373474

/-- `and(A052962(n), A373477(n+1))` -/
def P18428115352468181502.Spec : Prop :=
  ∀ n, P18428115352468181502.a n = A373474 (n + 1)

end A373474

/-! ## A373474.P502829405974377907

`and(A041033(n), A373371(n+1))`
-/

namespace A373474.P502829405974377907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A041033 n) (A373371 (n + 1))

end

end A373474.P502829405974377907

namespace A373474

/-- `and(A041033(n), A373371(n+1))` -/
def P502829405974377907.Spec : Prop :=
  ∀ n, P502829405974377907.a n = A373474 (n + 1)

end A373474

/-! ## A373474.P17185785935660051382

`and(A041033(n), A373477(n+1))`
-/

namespace A373474.P17185785935660051382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A041033 n) (A373477 (n + 1))

end

end A373474.P17185785935660051382

namespace A373474

/-- `and(A041033(n), A373477(n+1))` -/
def P17185785935660051382.Spec : Prop :=
  ∀ n, P17185785935660051382.a n = A373474 (n + 1)

end A373474

/-! ## A373474.P8030525063153857229

`and(A042069(n), A373371(n+1))`
-/

namespace A373474.P8030525063153857229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A042069 n) (A373371 (n + 1))

end

end A373474.P8030525063153857229

namespace A373474

/-- `and(A042069(n), A373371(n+1))` -/
def P8030525063153857229.Spec : Prop :=
  ∀ n, P8030525063153857229.a n = A373474 (n + 1)

end A373474

/-!
# A373475: Numbers k such that A001414(k) and A083345(k) are both multiples of 3, where A001414 is fully additive with a(p) = p, and A083345 is the numerator of the fully additive function with a(p) = 1/p.

The programs for A373475, the canonical program `A373475.P946616257811291269` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373475 has offset 1).

The definition of A373475 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373475.P946616257811291269

`eq[1, A373474(n+1)]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373475

/-- `eq[1, A373474(n+1)]+1` -/
def P946616257811291269.Spec : Prop :=
  ∀ n, (P946616257811291269.a n : ℤ) = A373475 (n + 1)

theorem P946616257811291269.correct : P946616257811291269.Spec := by
  intro n
  simp only [A373475, Nat.add_sub_cancel]

end A373475

/-! ## A373475.P588472209356000427

`filter[A319701(n+1), A373474(#)]`
-/

namespace A373475.P588472209356000427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319701 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373474 (f1 j).toNat = 1) n)

end

end A373475.P588472209356000427

namespace A373475

/-- `filter[A319701(n+1), A373474(#)]` -/
def P588472209356000427.Spec : Prop :=
  ∀ n, P588472209356000427.a n = A373475 (n + 1)

end A373475

/-! ## A373475.P15234525719381402852

`filter[A319702(n+1), A373474(#)]`
-/

namespace A373475.P15234525719381402852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319702 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373474 (f1 j).toNat = 1) n)

end

end A373475.P15234525719381402852

namespace A373475

/-- `filter[A319702(n+1), A373474(#)]` -/
def P15234525719381402852.Spec : Prop :=
  ∀ n, P15234525719381402852.a n = A373475 (n + 1)

end A373475

/-! ## A373475.P3916085537541409187

`filter[A373478(n+1), A369643(#)]`
-/

namespace A373475.P3916085537541409187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A373475.P3916085537541409187

namespace A373475

/-- `filter[A373478(n+1), A369643(#)]` -/
def P3916085537541409187.Spec : Prop :=
  ∀ n, P3916085537541409187.a n = A373475 (n + 1)

end A373475

/-! ## A373475.P675746652118651294

`filter[A373478(n+1), A373474(#)]`
-/

namespace A373475.P675746652118651294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373474 (f1 j).toNat = 1) n)

end

end A373475.P675746652118651294

namespace A373475

/-- `filter[A373478(n+1), A373474(#)]` -/
def P675746652118651294.Spec : Prop :=
  ∀ n, P675746652118651294.a n = A373475 (n + 1)

end A373475

/-! ## A373475.P1055685440858352316

`filter[A369644(n+1), A373371(#)]`
-/

namespace A373475.P1055685440858352316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369644 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373371 (f1 j).toNat = 1) n)

end

end A373475.P1055685440858352316

namespace A373475

/-- `filter[A369644(n+1), A373371(#)]` -/
def P1055685440858352316.Spec : Prop :=
  ∀ n, P1055685440858352316.a n = A373475 (n + 1)

end A373475

/-! ## A373475.P10295186590660762262

`filter[A369644(n+1), A373474(#)]`
-/

namespace A373475.P10295186590660762262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369644 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373474 (f1 j).toNat = 1) n)

end

end A373475.P10295186590660762262

namespace A373475

/-- `filter[A369644(n+1), A373474(#)]` -/
def P10295186590660762262.Spec : Prop :=
  ∀ n, P10295186590660762262.a n = A373475 (n + 1)

end A373475

/-! ## A373475.P4601994892277368353

`filter[A369644(n+1), A373477(#)]`
-/

namespace A373475.P4601994892277368353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369644 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373475.P4601994892277368353

namespace A373475

/-- `filter[A369644(n+1), A373477(#)]` -/
def P4601994892277368353.Spec : Prop :=
  ∀ n, P4601994892277368353.a n = A373475 (n + 1)

end A373475

/-! ## A373475.P4876083907498401456

`∩[A369644(n+1), A373478(n+1)]`
-/

namespace A373475.P4876083907498401456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369644 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373475.P4876083907498401456

namespace A373475

/-- `∩[A369644(n+1), A373478(n+1)]` -/
def P4876083907498401456.Spec : Prop :=
  ∀ n, (P4876083907498401456.a n : ℤ) = A373475 (n + 1)

end A373475

/-! ## A373475.P15520588096389558054

`filter[A305980(n+1), A373474(#)]`
-/

namespace A373475.P15520588096389558054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373474 (f1 j).toNat = 1) n)

end

end A373475.P15520588096389558054

namespace A373475

/-- `filter[A305980(n+1), A373474(#)]` -/
def P15520588096389558054.Spec : Prop :=
  ∀ n, P15520588096389558054.a n = A373475 (n + 1)

end A373475

/-! ## A373475.P15256568943084711157

`filter[A326201(n+1), A373474(#)]`
-/

namespace A373475.P15256568943084711157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326201 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373474 (f1 j).toNat = 1) n)

end

end A373475.P15256568943084711157

namespace A373475

/-- `filter[A326201(n+1), A373474(#)]` -/
def P15256568943084711157.Spec : Prop :=
  ∀ n, P15256568943084711157.a n = A373475 (n + 1)

end A373475

/-! ## A373475.P12635386130210255221

`filter[A289142(n+1), A369643(#)]`
-/

namespace A373475.P12635386130210255221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289142 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A373475.P12635386130210255221

namespace A373475

/-- `filter[A289142(n+1), A369643(#)]` -/
def P12635386130210255221.Spec : Prop :=
  ∀ n, P12635386130210255221.a n = A373475 (n + 1)

end A373475

/-! ## A373475.P10343631554493246878

`filter[A289142(n+1), A373474(#)]`
-/

namespace A373475.P10343631554493246878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289142 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373474 (f1 j).toNat = 1) n)

end

end A373475.P10343631554493246878

namespace A373475

/-- `filter[A289142(n+1), A373474(#)]` -/
def P10343631554493246878.Spec : Prop :=
  ∀ n, P10343631554493246878.a n = A373475 (n + 1)

end A373475

/-! ## A373475.P5501539468553714626

`∩[A289142(n+1), A369644(n+1)]`
-/

namespace A373475.P5501539468553714626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289142 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369644 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373475.P5501539468553714626

namespace A373475

/-- `∩[A289142(n+1), A369644(n+1)]` -/
def P5501539468553714626.Spec : Prop :=
  ∀ n, (P5501539468553714626.a n : ℤ) = A373475 (n + 1)

end A373475

/-! ## A373475.P11229336245134489361

`filter[A327863(n+2), A373474(#)]`
-/

namespace A373475.P11229336245134489361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327863 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373474 (f1 j).toNat = 1) n)

end

end A373475.P11229336245134489361

namespace A373475

/-- `filter[A327863(n+2), A373474(#)]` -/
def P11229336245134489361.Spec : Prop :=
  ∀ n, P11229336245134489361.a n = A373475 (n + 1)

end A373475

/-!
# A373477: a(n) = 1 if A001414(n) and A003415(n) are both multiples of 3, otherwise 0, where A001414 is the sum of prime factors with repetition, and A003415 is the arithmetic derivative.

The programs for A373477, the canonical program `A373477.P12510737956601807680` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373477 has offset 1).

The definition of A373477 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373477.P9361959814190046921

`Δ[fp[A373478(n+1)]]`
-/

namespace A373477.P9361959814190046921
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373478 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373477.P9361959814190046921

namespace A373477

/-- `Δ[fp[A373478(n+1)]]` -/
def P9361959814190046921.Spec : Prop :=
  ∀ n, P9361959814190046921.a n = A373477 (n + 1)

end A373477

/-! ## A373477.P13541256522610677854

`char[A373478(1+n)-1]`
-/

namespace A373477.P13541256522610677854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373478 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373477.P13541256522610677854

namespace A373477

/-- `char[A373478(1+n)-1]` -/
def P13541256522610677854.Spec : Prop :=
  ∀ n, (P13541256522610677854.a n : ℤ) = A373477 (n + 1)

end A373477

/-! ## A373477.P12510737956601807680

`4%gcd(3, A373364(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373477

/-- `4%gcd(3, A373364(n+1))` -/
def P12510737956601807680.Spec : Prop :=
  ∀ n, (P12510737956601807680.a n : ℤ) = A373477 (n + 1)

theorem P12510737956601807680.correct : P12510737956601807680.Spec := by
  intro n
  simp only [A373477, Nat.add_sub_cancel]

end A373477

/-! ## A373477.P13646400204967876603

`A079978(A373364(1+n))`
-/

namespace A373477.P13646400204967876603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A373364 (1 + n)).toNat

end

end A373477.P13646400204967876603

namespace A373477

/-- `A079978(A373364(1+n))` -/
def P13646400204967876603.Spec : Prop :=
  ∀ n, P13646400204967876603.a n = A373477 (n + 1)

end A373477

/-! ## A373477.P10988575797734389913

`A359430(n+1)*A373371(n+1)`
-/

namespace A373477.P10988575797734389913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359430 (n + 1) * A373371 (n + 1)

end

end A373477.P10988575797734389913

namespace A373477

/-- `A359430(n+1)*A373371(n+1)` -/
def P10988575797734389913.Spec : Prop :=
  ∀ n, P10988575797734389913.a n = A373477 (n + 1)

end A373477

/-! ## A373477.P17254519975946104089

`A373371(n+1)*A374039(n+1)`
-/

namespace A373477.P17254519975946104089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373371 (n + 1) * A374039 (n + 1)

end

end A373477.P17254519975946104089

namespace A373477

/-- `A373371(n+1)*A374039(n+1)` -/
def P17254519975946104089.Spec : Prop :=
  ∀ n, P17254519975946104089.a n = A373477 (n + 1)

end A373477

/-! ## A373477.P6559985588996027735

`and(A100601(n+1), A373371(n+1))`
-/

namespace A373477.P6559985588996027735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A100601 (n + 1)) (A373371 (n + 1))

end

end A373477.P6559985588996027735

namespace A373477

/-- `and(A100601(n+1), A373371(n+1))` -/
def P6559985588996027735.Spec : Prop :=
  ∀ n, P6559985588996027735.a n = A373477 (n + 1)

end A373477

/-! ## A373477.P3738625810400265899

`and(A042452(n), A373371(n+1))`
-/

namespace A373477.P3738625810400265899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A042452 n) (A373371 (n + 1))

end

end A373477.P3738625810400265899

namespace A373477

/-- `and(A042452(n), A373371(n+1))` -/
def P3738625810400265899.Spec : Prop :=
  ∀ n, P3738625810400265899.a n = A373477 (n + 1)

end A373477

/-!
# A373478: Numbers k such that A001414(k) and A003415(k) are both multiples of 3, where A001414 is the sum of prime factors with repetition, and A003415 is the arithmetic derivative.

The programs for A373478, the canonical program `A373478.P7130587212845501649` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373478 has offset 1).

The definition of A373478 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373478.P7130587212845501649

`lt[0, A373477(n+1)]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373478

/-- `lt[0, A373477(n+1)]+1` -/
def P7130587212845501649.Spec : Prop :=
  ∀ n, (P7130587212845501649.a n : ℤ) = A373478 (n + 1)

theorem P7130587212845501649.correct : P7130587212845501649.Spec := by
  intro n
  simp only [A373478, Nat.add_sub_cancel]

end A373478

/-! ## A373478.P3645729423469728338

`eq[3, gcd(3, A373364(n+1))]+1`
-/

namespace A373478.P3645729423469728338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 3 (A373364 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A373478.P3645729423469728338

namespace A373478

/-- `eq[3, gcd(3, A373364(n+1))]+1` -/
def P3645729423469728338.Spec : Prop :=
  ∀ n, (P3645729423469728338.a n : ℤ) = A373478 (n + 1)

end A373478

/-! ## A373478.P16038699897203038370

`∪[A373475(n+1), A373479(n+1)]`
-/

namespace A373478.P16038699897203038370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373475 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373479 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A373478.P16038699897203038370

namespace A373478

/-- `∪[A373475(n+1), A373479(n+1)]` -/
def P16038699897203038370.Spec : Prop :=
  ∀ n, (P16038699897203038370.a n : ℤ) = A373478 (n + 1)

end A373478

/-! ## A373478.P17757965736091275631

`filter[A305980(n+1), A373477(#)]`
-/

namespace A373478.P17757965736091275631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373478.P17757965736091275631

namespace A373478

/-- `filter[A305980(n+1), A373477(#)]` -/
def P17757965736091275631.Spec : Prop :=
  ∀ n, P17757965736091275631.a n = A373478 (n + 1)

end A373478

/-! ## A373478.P18243428376690853235

`filter[A289142(n+1), A359430(#)]`
-/

namespace A373478.P18243428376690853235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289142 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359430 (f1 j).toNat = 1) n)

end

end A373478.P18243428376690853235

namespace A373478

/-- `filter[A289142(n+1), A359430(#)]` -/
def P18243428376690853235.Spec : Prop :=
  ∀ n, P18243428376690853235.a n = A373478 (n + 1)

end A373478

/-! ## A373478.P11830968270121888274

`filter[A289142(n+1), A373477(#)]`
-/

namespace A373478.P11830968270121888274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289142 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373478.P11830968270121888274

namespace A373478

/-- `filter[A289142(n+1), A373477(#)]` -/
def P11830968270121888274.Spec : Prop :=
  ∀ n, P11830968270121888274.a n = A373478 (n + 1)

end A373478

/-! ## A373478.P12180687700866194638

`filter[A289142(n+1), A374039(#)]`
-/

namespace A373478.P12180687700866194638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289142 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374039 (f1 j).toNat = 1) n)

end

end A373478.P12180687700866194638

namespace A373478

/-- `filter[A289142(n+1), A374039(#)]` -/
def P12180687700866194638.Spec : Prop :=
  ∀ n, P12180687700866194638.a n = A373478 (n + 1)

end A373478

/-! ## A373478.P1682257887667603438

`filter[A327863(n+2), A373371(#)]`
-/

namespace A373478.P1682257887667603438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327863 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373371 (f1 j).toNat = 1) n)

end

end A373478.P1682257887667603438

namespace A373478

/-- `filter[A327863(n+2), A373371(#)]` -/
def P1682257887667603438.Spec : Prop :=
  ∀ n, P1682257887667603438.a n = A373478 (n + 1)

end A373478

/-! ## A373478.P10555187964084349157

`filter[A327863(n+2), A373477(#)]`
-/

namespace A373478.P10555187964084349157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327863 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373478.P10555187964084349157

namespace A373478

/-- `filter[A327863(n+2), A373477(#)]` -/
def P10555187964084349157.Spec : Prop :=
  ∀ n, P10555187964084349157.a n = A373478 (n + 1)

end A373478

/-! ## A373478.P736543983462136610

`∩[A289142(n+1), A327863(n+1)]`
-/

namespace A373478.P736543983462136610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289142 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327863 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373478.P736543983462136610

namespace A373478

/-- `∩[A289142(n+1), A327863(n+1)]` -/
def P736543983462136610.Spec : Prop :=
  ∀ n, (P736543983462136610.a n : ℤ) = A373478 (n + 1)

end A373478

/-! ## A373478.P1571768118584654627

`filter[A018252(n+1), A373477(#)]`
-/

namespace A373478.P1571768118584654627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373478.P1571768118584654627

namespace A373478

/-- `filter[A018252(n+1), A373477(#)]` -/
def P1571768118584654627.Spec : Prop :=
  ∀ n, P1571768118584654627.a n = A373478 (n + 1)

end A373478

/-! ## A373478.P2151519577531395001

`filter[A141468(n+2), A373477(#)]`
-/

namespace A373478.P2151519577531395001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373478.P2151519577531395001

namespace A373478

/-- `filter[A141468(n+2), A373477(#)]` -/
def P2151519577531395001.Spec : Prop :=
  ∀ n, P2151519577531395001.a n = A373478 (n + 1)

end A373478

/-! ## A373478.P7804248354176235315

`filter[A222307(2*n+1), A373477(#)]`
-/

namespace A373478.P7804248354176235315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373478.P7804248354176235315

namespace A373478

/-- `filter[A222307(2*n+1), A373477(#)]` -/
def P7804248354176235315.Spec : Prop :=
  ∀ n, P7804248354176235315.a n = A373478 (n + 1)

end A373478

/-! ## A373478.P12320965133525467376

`filter[A074232(n+1), A373371(#)]`
-/

namespace A373478.P12320965133525467376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074232 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373371 (f1 j).toNat = 1) n)

end

end A373478.P12320965133525467376

namespace A373478

/-- `filter[A074232(n+1), A373371(#)]` -/
def P12320965133525467376.Spec : Prop :=
  ∀ n, P12320965133525467376.a n = A373478 (n + 1)

end A373478

/-! ## A373478.P7650717031697460767

`filter[A074232(n+1), A373477(#)]`
-/

namespace A373478.P7650717031697460767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074232 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373478.P7650717031697460767

namespace A373478

/-- `filter[A074232(n+1), A373477(#)]` -/
def P7650717031697460767.Spec : Prop :=
  ∀ n, P7650717031697460767.a n = A373478 (n + 1)

end A373478

/-! ## A373478.P3661454226644735000

`∩[A074232(n+1), A289142(n+1)]`
-/

namespace A373478.P3661454226644735000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074232 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289142 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373478.P3661454226644735000

namespace A373478

/-- `∩[A074232(n+1), A289142(n+1)]` -/
def P3661454226644735000.Spec : Prop :=
  ∀ n, (P3661454226644735000.a n : ℤ) = A373478 (n + 1)

end A373478

/-! ## A373478.P146988314708083516

`filter[A134376(n+1), A373477(#)]`
-/

namespace A373478.P146988314708083516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134376 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373478.P146988314708083516

namespace A373478

/-- `filter[A134376(n+1), A373477(#)]` -/
def P146988314708083516.Spec : Prop :=
  ∀ n, P146988314708083516.a n = A373478 (n + 1)

end A373478

/-! ## A373478.P3972028452660186283

`filter[A056653(n+1), A373477(#)]`
-/

namespace A373478.P3972028452660186283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373478.P3972028452660186283

namespace A373478

/-- `filter[A056653(n+1), A373477(#)]` -/
def P3972028452660186283.Spec : Prop :=
  ∀ n, P3972028452660186283.a n = A373478 (n + 1)

end A373478

/-! ## A373478.P14373892997717291143

`filter[A065090(n+1), A373477(#)]`
-/

namespace A373478.P14373892997717291143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373478.P14373892997717291143

namespace A373478

/-- `filter[A065090(n+1), A373477(#)]` -/
def P14373892997717291143.Spec : Prop :=
  ∀ n, P14373892997717291143.a n = A373478 (n + 1)

end A373478

/-! ## A373478.P15068780373938479443

`filter[A171581(n+1), A373477(#)]`
-/

namespace A373478.P15068780373938479443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373478.P15068780373938479443

namespace A373478

/-- `filter[A171581(n+1), A373477(#)]` -/
def P15068780373938479443.Spec : Prop :=
  ∀ n, P15068780373938479443.a n = A373478 (n + 1)

end A373478

/-!
# A373479: Numbers k such that A001414(k) and A003415(k) are both multiples of 3, but A083345(k) is not, where A001414 is the sum of prime factors with repetition, A003415 is the arithmetic derivative, and A083345(n) = A003415(n)/gcd(n,A003415(n)).

The programs for A373479, the canonical program `A373479.P9399148835007369389` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373479 has offset 1).

The definition of A373479 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 513 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373479.P9399148835007369389

`∩[A074232(n+1), A102217(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A373479

/-- `∩[A074232(n+1), A102217(n+1)]` -/
def P9399148835007369389.Spec : Prop :=
  ∀ n, (P9399148835007369389.a n : ℤ) = A373479 (n + 1)

theorem P9399148835007369389.correct : P9399148835007369389.Spec := by
  intro n
  simp only [A373479, Nat.add_sub_cancel]

end A373479

/-! ## A373479.P1483568354379118976

`filter[A141619(n+1), A373477(#)]`
-/

namespace A373479.P1483568354379118976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141619 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373479.P1483568354379118976

namespace A373479

/-- `filter[A141619(n+1), A373477(#)]` -/
def P1483568354379118976.Spec : Prop :=
  ∀ n, P1483568354379118976.a n = A373479 (n + 1)

end A373479

/-! ## A373479.P10334683570990666550

`filter[A049636(2*n), A373477(#)]`
-/

namespace A373479.P10334683570990666550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049636 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373479.P10334683570990666550

namespace A373479

/-- `filter[A049636(2*n), A373477(#)]` -/
def P10334683570990666550.Spec : Prop :=
  ∀ n, P10334683570990666550.a n = A373479 (n + 1)

end A373479

/-! ## A373479.P2292154965767059166

`filter[A026137(2*(n+1)), A373477(#)]`
-/

namespace A373479.P2292154965767059166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026137 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373479.P2292154965767059166

namespace A373479

/-- `filter[A026137(2*(n+1)), A373477(#)]` -/
def P2292154965767059166.Spec : Prop :=
  ∀ n, P2292154965767059166.a n = A373479 (n + 1)

end A373479

/-! ## A373479.P1663600896212602789

`filter[A055562(2*n+1), A373477(#)]`
-/

namespace A373479.P1663600896212602789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055562 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373479.P1663600896212602789

namespace A373479

/-- `filter[A055562(2*n+1), A373477(#)]` -/
def P1663600896212602789.Spec : Prop :=
  ∀ n, P1663600896212602789.a n = A373479 (n + 1)

end A373479

/-! ## A373479.P16051204188506562512

`filter[A064455(2*(n+1)), A373477(#)]`
-/

namespace A373479.P16051204188506562512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064455 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373479.P16051204188506562512

namespace A373479

/-- `filter[A064455(2*(n+1)), A373477(#)]` -/
def P16051204188506562512.Spec : Prop :=
  ∀ n, P16051204188506562512.a n = A373479 (n + 1)

end A373479

/-! ## A373479.P16726717073492388200

`filter[A080512(2*(n+1)), A373477(#)]`
-/

namespace A373479.P16726717073492388200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080512 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373479.P16726717073492388200

namespace A373479

/-- `filter[A080512(2*(n+1)), A373477(#)]` -/
def P16726717073492388200.Spec : Prop :=
  ∀ n, P16726717073492388200.a n = A373479 (n + 1)

end A373479

/-! ## A373479.P16507353276155231373

`filter[A113497(2*(n+1)), A373477(#)]`
-/

namespace A373479.P16507353276155231373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113497 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373479.P16507353276155231373

namespace A373479

/-- `filter[A113497(2*(n+1)), A373477(#)]` -/
def P16507353276155231373.Spec : Prop :=
  ∀ n, P16507353276155231373.a n = A373479 (n + 1)

end A373479

/-! ## A373479.P10630673376338022804

`filter[A114119(2*n+1), A373477(#)]`
-/

namespace A373479.P10630673376338022804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114119 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373479.P10630673376338022804

namespace A373479

/-- `filter[A114119(2*n+1), A373477(#)]` -/
def P10630673376338022804.Spec : Prop :=
  ∀ n, P10630673376338022804.a n = A373479 (n + 1)

end A373479

/-! ## A373479.P11274245826450267299

`filter[A168198(2*(n+1)), A373477(#)]`
-/

namespace A373479.P11274245826450267299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168198 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373479.P11274245826450267299

namespace A373479

/-- `filter[A168198(2*(n+1)), A373477(#)]` -/
def P11274245826450267299.Spec : Prop :=
  ∀ n, P11274245826450267299.a n = A373479 (n + 1)

end A373479

/-! ## A373479.P15139703837190456252

`filter[A168200(2*(n+1)), A373477(#)]`
-/

namespace A373479.P15139703837190456252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168200 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373479.P15139703837190456252

namespace A373479

/-- `filter[A168200(2*(n+1)), A373477(#)]` -/
def P15139703837190456252.Spec : Prop :=
  ∀ n, P15139703837190456252.a n = A373479 (n + 1)

end A373479

/-! ## A373479.P13500637561812868455

`filter[A195019(2*n+1), A373477(#)]`
-/

namespace A373479.P13500637561812868455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195019 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373479.P13500637561812868455

namespace A373479

/-- `filter[A195019(2*n+1), A373477(#)]` -/
def P13500637561812868455.Spec : Prop :=
  ∀ n, P13500637561812868455.a n = A373479 (n + 1)

end A373479

/-! ## A373479.P12906492126176696637

`filter[A244953(2*n+1), A373477(#)]`
-/

namespace A373479.P12906492126176696637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244953 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373479.P12906492126176696637

namespace A373479

/-- `filter[A244953(2*n+1), A373477(#)]` -/
def P12906492126176696637.Spec : Prop :=
  ∀ n, P12906492126176696637.a n = A373479 (n + 1)

end A373479

/-! ## A373479.P6048697164773812504

`filter[A299417(2*n+1), A373477(#)]`
-/

namespace A373479.P6048697164773812504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299417 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373477 (f1 j).toNat = 1) n)

end

end A373479.P6048697164773812504

namespace A373479

/-- `filter[A299417(2*n+1), A373477(#)]` -/
def P6048697164773812504.Spec : Prop :=
  ∀ n, P6048697164773812504.a n = A373479 (n + 1)

end A373479

/-! ## A373479.P17468515799877653878

`∩[A102217(n+1), A314836(n)]`
-/

namespace A373479.P17468515799877653878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102217 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314836 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373479.P17468515799877653878

namespace A373479

/-- `∩[A102217(n+1), A314836(n)]` -/
def P17468515799877653878.Spec : Prop :=
  ∀ n, (P17468515799877653878.a n : ℤ) = A373479 (n + 1)

end A373479

/-! ## A373479.P3081305340522673246

`∩[A102217(n+1), A314829(n)]`
-/

namespace A373479.P3081305340522673246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102217 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314829 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373479.P3081305340522673246

namespace A373479

/-- `∩[A102217(n+1), A314829(n)]` -/
def P3081305340522673246.Spec : Prop :=
  ∀ n, (P3081305340522673246.a n : ℤ) = A373479 (n + 1)

end A373479

/-! ## A373479.P15154120551848976652

`∩[A102217(n+1), A314712(n)]`
-/

namespace A373479.P15154120551848976652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102217 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314712 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373479.P15154120551848976652

namespace A373479

/-- `∩[A102217(n+1), A314712(n)]` -/
def P15154120551848976652.Spec : Prop :=
  ∀ n, (P15154120551848976652.a n : ℤ) = A373479 (n + 1)

end A373479

/-! ## A373479.P14400618072217126940

`∩[A102217(n+1), A314830(n)]`
-/

namespace A373479.P14400618072217126940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102217 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314830 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373479.P14400618072217126940

namespace A373479

/-- `∩[A102217(n+1), A314830(n)]` -/
def P14400618072217126940.Spec : Prop :=
  ∀ n, (P14400618072217126940.a n : ℤ) = A373479 (n + 1)

end A373479

/-! ## A373479.P14284473109629728994

`filter[A102217(n+1), A267142(#)]`
-/

namespace A373479.P14284473109629728994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102217 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267142 (f1 j).toNat = 1) n)

end

end A373479.P14284473109629728994

namespace A373479

/-- `filter[A102217(n+1), A267142(#)]` -/
def P14284473109629728994.Spec : Prop :=
  ∀ n, P14284473109629728994.a n = A373479 (n + 1)

end A373479

/-! ## A373479.P13091634416751823919

`filter[A177927(n+1), A267142(#)]`
-/

namespace A373479.P13091634416751823919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177927 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267142 (f1 j).toNat = 1) n)

end

end A373479.P13091634416751823919

namespace A373479

/-- `filter[A177927(n+1), A267142(#)]` -/
def P13091634416751823919.Spec : Prop :=
  ∀ n, P13091634416751823919.a n = A373479 (n + 1)

end A373479

/-!
# A373480: a(n) = A003415(n) mod A001414(n), where A003415 is the arithmetic derivative, and A001414 is the sum of prime factors with multiplicity.

The programs for A373480, the canonical program `A373480.P17278960438644468592` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373480 has offset 2).

The definition of A373480 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A003415(n+2)%A001414(n+2)` (program `A373480.P17278960438644468592`, by `A373480.P17278960438644468592.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373480.P17278960438644468592

`A003415(n+2)%A001414(n+2)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373480

/-- `A003415(n+2)%A001414(n+2)` -/
def P17278960438644468592.Spec : Prop :=
  ∀ n, P17278960438644468592.a n = A373480 (n + 2)

theorem P17278960438644468592.correct : P17278960438644468592.Spec := by
  intro n
  simp only [A373480, Nat.add_sub_cancel]

end A373480

/-! ## A373480.P16587350993511946547

`C(A039953(A184720(3*n+2)), A086933(2*n+1))`
-/

namespace A373480.P16587350993511946547
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A039953 (A184720 (3 * n + 2)).toNat).toNat (A086933 (2 * n + 1)).toNat

end

end A373480.P16587350993511946547

namespace A373480

/-- `C(A039953(A184720(3*n+2)), A086933(2*n+1))` -/
def P16587350993511946547.Spec : Prop :=
  ∀ n, (P16587350993511946547.a n : ℤ) = A373480 (n + 2)

end A373480

/-! ## A373480.P13083534031453136436

`A143078(A036655(n+1))`
-/

namespace A373480.P13083534031453136436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143078 (A036655 (n + 1)).toNat

end

end A373480.P13083534031453136436

namespace A373480

/-- `A143078(A036655(n+1))` -/
def P13083534031453136436.Spec : Prop :=
  ∀ n, P13083534031453136436.a n = A373480 (n + 2)

end A373480

/-! ## A373480.P11508286030806063756

`A395304(A157922(n+1))`
-/

namespace A373480.P11508286030806063756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395304 (A157922 (n + 1)).toNat

end

end A373480.P11508286030806063756

namespace A373480

/-- `A395304(A157922(n+1))` -/
def P11508286030806063756.Spec : Prop :=
  ∀ n, P11508286030806063756.a n = A373480 (n + 2)

end A373480

/-! ## A373480.P1740235433746992576

`A018843(A079540(n+2))`
-/

namespace A373480.P1740235433746992576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018843 (A079540 (n + 2)).toNat

end

end A373480.P1740235433746992576

namespace A373480

/-- `A018843(A079540(n+2))` -/
def P1740235433746992576.Spec : Prop :=
  ∀ n, P1740235433746992576.a n = A373480 (n + 2)

end A373480

/-!
# A373481: a(n) = 1 if A003415(n) is a multiple of A001414(n), otherwise 0, where A003415 is the arithmetic derivative, and A001414 is the sum of prime factors with multiplicity.

The programs for A373481, the canonical program `A373481.P1918728620852161106` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373481 has offset 1).

The definition of A373481 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373481.P5565490309540755925

`Δ[fp[A373482(n+1)]]`
-/

namespace A373481.P5565490309540755925
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373482 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373481.P5565490309540755925

namespace A373481

/-- `Δ[fp[A373482(n+1)]]` -/
def P5565490309540755925.Spec : Prop :=
  ∀ n, P5565490309540755925.a n = A373481 (n + 1)

end A373481

/-! ## A373481.P12358174336184883482

`char[A373482(1+n)-1]`
-/

namespace A373481.P12358174336184883482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373482 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373481.P12358174336184883482

namespace A373481

/-- `char[A373482(1+n)-1]` -/
def P12358174336184883482.Spec : Prop :=
  ∀ n, (P12358174336184883482.a n : ℤ) = A373481 (n + 1)

end A373481

/-! ## A373481.P1918728620852161106

`C(A373364(n+1), A001414(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373481

/-- `C(A373364(n+1), A001414(n+1))` -/
def P1918728620852161106.Spec : Prop :=
  ∀ n, (P1918728620852161106.a n : ℤ) = A373481 (n + 1)

theorem P1918728620852161106.correct : P1918728620852161106.Spec := by
  intro n
  simp only [A373481, Nat.add_sub_cancel]

end A373481

/-! ## A373481.P8180695650158233447

`A000007(∑{p}[n+1, #*val(n+1, #)]-A373364(n+1))`
-/

namespace A373481.P8180695650158233447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (((∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ) - A373364 (n + 1)).toNat

end

end A373481.P8180695650158233447

namespace A373481

/-- `A000007(∑{p}[n+1, #*val(n+1, #)]-A373364(n+1))` -/
def P8180695650158233447.Spec : Prop :=
  ∀ n, P8180695650158233447.a n = A373481 (n + 1)

end A373481

/-! ## A373481.P14228425761555578494

`A174889(n+1)-A389905(n+1)`
-/

namespace A373481.P14228425761555578494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174889 (n + 1) - A389905 (n + 1)

end

end A373481.P14228425761555578494

namespace A373481

/-- `A174889(n+1)-A389905(n+1)` -/
def P14228425761555578494.Spec : Prop :=
  ∀ n, P14228425761555578494.a n = A373481 (n + 1)

end A373481

/-! ## A373481.P18292292936713336870

`A095190(A111220(n+1)+1)`
-/

namespace A373481.P18292292936713336870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095190 (A111220 (n + 1) + 1).toNat

end

end A373481.P18292292936713336870

namespace A373481

/-- `A095190(A111220(n+1)+1)` -/
def P18292292936713336870.Spec : Prop :=
  ∀ n, P18292292936713336870.a n = A373481 (n + 1)

end A373481

/-! ## A373481.P4330933005332218703

`A284530(A284476(n+1))%2`
-/

namespace A373481.P4330933005332218703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A284530 (A284476 (n + 1)).toNat) 2

end

end A373481.P4330933005332218703

namespace A373481

/-- `A284530(A284476(n+1))%2` -/
def P4330933005332218703.Spec : Prop :=
  ∀ n, P4330933005332218703.a n = A373481 (n + 1)

end A373481

/-! ## A373481.P2983892734953496541

`A054635(A366901(n+1)²²)`
-/

namespace A373481.P2983892734953496541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054635 ((A366901 (n + 1) ^ 2) ^ 2).toNat

end

end A373481.P2983892734953496541

namespace A373481

/-- `A054635(A366901(n+1)²²)` -/
def P2983892734953496541.Spec : Prop :=
  ∀ n, P2983892734953496541.a n = A373481 (n + 1)

end A373481

/-! ## A373481.P9857296849538892413

`and(A023394(n+1), A306312(n+1))`
-/

namespace A373481.P9857296849538892413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A023394 (n + 1)) (A306312 (n + 1))

end

end A373481.P9857296849538892413

namespace A373481

/-- `and(A023394(n+1), A306312(n+1))` -/
def P9857296849538892413.Spec : Prop :=
  ∀ n, P9857296849538892413.a n = A373481 (n + 1)

end A373481

/-!
# A373482: Numbers k for which A003415(k) is a multiple of A001414(k), where A003415 is the arithmetic derivative, and A001414 is the sum of prime factors with multiplicity.

The programs for A373482, the canonical program `A373482.P15624618598912592188` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373482 has offset 1).

The definition of A373482 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373482.P15624618598912592188

`lt[0, A373481(n+1)]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373482

/-- `lt[0, A373481(n+1)]+1` -/
def P15624618598912592188.Spec : Prop :=
  ∀ n, (P15624618598912592188.a n : ℤ) = A373482 (n + 1)

theorem P15624618598912592188.correct : P15624618598912592188.Spec := by
  intro n
  simp only [A373482, Nat.add_sub_cancel]

end A373482

/-! ## A373482.P16223033826250369479

`eq[1, A373481(1+n)]+1`
-/

namespace A373482.P16223033826250369479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373481 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373482.P16223033826250369479

namespace A373482

/-- `eq[1, A373481(1+n)]+1` -/
def P16223033826250369479.Spec : Prop :=
  ∀ n, (P16223033826250369479.a n : ℤ) = A373482 (n + 1)

end A373482

/-! ## A373482.P16975746348826806791

`filter[A376198(n+1), A373481(#)]`
-/

namespace A373482.P16975746348826806791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376198 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P16975746348826806791

namespace A373482

/-- `filter[A376198(n+1), A373481(#)]` -/
def P16975746348826806791.Spec : Prop :=
  ∀ n, P16975746348826806791.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P13943908661298925994

`filter[A379053(n+1), A373481(#)]`
-/

namespace A373482.P13943908661298925994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379053 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P13943908661298925994

namespace A373482

/-- `filter[A379053(n+1), A373481(#)]` -/
def P13943908661298925994.Spec : Prop :=
  ∀ n, P13943908661298925994.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P14366751753170033384

`filter[A018252(n+1), A373481(#)]`
-/

namespace A373482.P14366751753170033384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P14366751753170033384

namespace A373482

/-- `filter[A018252(n+1), A373481(#)]` -/
def P14366751753170033384.Spec : Prop :=
  ∀ n, P14366751753170033384.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P10846488973901613690

`filter[A141468(n+2), A373481(#)]`
-/

namespace A373482.P10846488973901613690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P10846488973901613690

namespace A373482

/-- `filter[A141468(n+2), A373481(#)]` -/
def P10846488973901613690.Spec : Prop :=
  ∀ n, P10846488973901613690.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P11548496988759230146

`filter[A222307(2*n+1), A373481(#)]`
-/

namespace A373482.P11548496988759230146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P11548496988759230146

namespace A373482

/-- `filter[A222307(2*n+1), A373481(#)]` -/
def P11548496988759230146.Spec : Prop :=
  ∀ n, P11548496988759230146.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P16836574761655115862

`filter[A101513(n+1), A373481(#)]`
-/

namespace A373482.P16836574761655115862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P16836574761655115862

namespace A373482

/-- `filter[A101513(n+1), A373481(#)]` -/
def P16836574761655115862.Spec : Prop :=
  ∀ n, P16836574761655115862.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P6324279764967737559

`filter[A065090(n+1), A373481(#)]`
-/

namespace A373482.P6324279764967737559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P6324279764967737559

namespace A373482

/-- `filter[A065090(n+1), A373481(#)]` -/
def P6324279764967737559.Spec : Prop :=
  ∀ n, P6324279764967737559.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P10715456475097401482

`filter[A171581(n+1), A373481(#)]`
-/

namespace A373482.P10715456475097401482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P10715456475097401482

namespace A373482

/-- `filter[A171581(n+1), A373481(#)]` -/
def P10715456475097401482.Spec : Prop :=
  ∀ n, P10715456475097401482.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P5259300724052028529

`filter[A338924(n+1), A373481(#)]`
-/

namespace A373482.P5259300724052028529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338924 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P5259300724052028529

namespace A373482

/-- `filter[A338924(n+1), A373481(#)]` -/
def P5259300724052028529.Spec : Prop :=
  ∀ n, P5259300724052028529.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P14043380833179047466

`filter[A173905(n+2), A373481(#)]`
-/

namespace A373482.P14043380833179047466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173905 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P14043380833179047466

namespace A373482

/-- `filter[A173905(n+2), A373481(#)]` -/
def P14043380833179047466.Spec : Prop :=
  ∀ n, P14043380833179047466.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P5599595095818858413

`filter[A073900(n+1), A373481(#)]`
-/

namespace A373482.P5599595095818858413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P5599595095818858413

namespace A373482

/-- `filter[A073900(n+1), A373481(#)]` -/
def P5599595095818858413.Spec : Prop :=
  ∀ n, P5599595095818858413.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P2455859354828134199

`filter[A073899(n+1), A373481(#)]`
-/

namespace A373482.P2455859354828134199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073899 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P2455859354828134199

namespace A373482

/-- `filter[A073899(n+1), A373481(#)]` -/
def P2455859354828134199.Spec : Prop :=
  ∀ n, P2455859354828134199.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P6380642705596394919

`filter[A171085(n+1), A373481(#)]`
-/

namespace A373482.P6380642705596394919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171085 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P6380642705596394919

namespace A373482

/-- `filter[A171085(n+1), A373481(#)]` -/
def P6380642705596394919.Spec : Prop :=
  ∀ n, P6380642705596394919.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P14182350043796348692

`filter[A121543(n+1), A373481(#)]`
-/

namespace A373482.P14182350043796348692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121543 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P14182350043796348692

namespace A373482

/-- `filter[A121543(n+1), A373481(#)]` -/
def P14182350043796348692.Spec : Prop :=
  ∀ n, P14182350043796348692.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P2922864307577468996

`filter[A089088(n), A373481(#)]`
-/

namespace A373482.P2922864307577468996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P2922864307577468996

namespace A373482

/-- `filter[A089088(n), A373481(#)]` -/
def P2922864307577468996.Spec : Prop :=
  ∀ n, P2922864307577468996.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P6898685847552465401

`filter[A137621(n+1), A373481(#)]`
-/

namespace A373482.P6898685847552465401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137621 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P6898685847552465401

namespace A373482

/-- `filter[A137621(n+1), A373481(#)]` -/
def P6898685847552465401.Spec : Prop :=
  ∀ n, P6898685847552465401.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P7797364633240579722

`filter[A156657(n+2), A373481(#)]`
-/

namespace A373482.P7797364633240579722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156657 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P7797364633240579722

namespace A373482

/-- `filter[A156657(n+2), A373481(#)]` -/
def P7797364633240579722.Spec : Prop :=
  ∀ n, P7797364633240579722.a n = A373482 (n + 1)

end A373482

/-! ## A373482.P1021861550648242993

`filter[A045762(n+2), A373481(#)]`
-/

namespace A373482.P1021861550648242993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045762 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373481 (f1 j).toNat = 1) n)

end

end A373482.P1021861550648242993

namespace A373482

/-- `filter[A045762(n+2), A373481(#)]` -/
def P1021861550648242993.Spec : Prop :=
  ∀ n, P1021861550648242993.a n = A373482 (n + 1)

end A373482

/-!
# A373483: a(n) = 1 if A083345(n) and A276085(n) are both multiples of 3, otherwise 0, where A276085 is fully additive with a(p) = p#/p, and A083345 is the numerator of the fully additive function with a(p) = 1/p.

The programs for A373483, the canonical program `A373483.P14575266036713427501` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373483 has offset 1).

The definition of A373483 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A372573, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373483.P14575266036713427501

`A369643(n+1)*A372573(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A373483

/-- `A369643(n+1)*A372573(n+1)` -/
def P14575266036713427501.Spec : Prop :=
  ∀ n, P14575266036713427501.a n = A373483 (n + 1)

theorem P14575266036713427501.correct : P14575266036713427501.Spec := by
  intro n
  simp only [A373483, Nat.add_sub_cancel]

end A373483

/-! ## A373483.P13822082404515863420

`char[A373484(1+n)-1]`
-/

namespace A373483.P13822082404515863420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373484 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373483.P13822082404515863420

namespace A373483

/-- `char[A373484(1+n)-1]` -/
def P13822082404515863420.Spec : Prop :=
  ∀ n, (P13822082404515863420.a n : ℤ) = A373483 (n + 1)

end A373483

/-! ## A373483.P15626455702582656669

`A079978(A373485(n+1))`
-/

namespace A373483.P15626455702582656669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A373485 (n + 1)).toNat

end

end A373483.P15626455702582656669

namespace A373483

/-- `A079978(A373485(n+1))` -/
def P15626455702582656669.Spec : Prop :=
  ∀ n, P15626455702582656669.a n = A373483 (n + 1)

end A373483

/-! ## A373483.P11306473271453522057

`A369643(n+1)*A373143(n+1)`
-/

namespace A373483.P11306473271453522057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369643 (n + 1) * A373143 (n + 1)

end

end A373483.P11306473271453522057

namespace A373483

/-- `A369643(n+1)*A373143(n+1)` -/
def P11306473271453522057.Spec : Prop :=
  ∀ n, P11306473271453522057.a n = A373483 (n + 1)

end A373483

/-! ## A373483.P7930524065032209639

`A369643(n+1)*A369643(2^val(n+1, 2))`
-/

namespace A373483.P7930524065032209639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369643 (n + 1) * A369643 (2 ^ SequenceMachineLib.valuation (n + 1) 2)

end

end A373483.P7930524065032209639

namespace A373483

/-- `A369643(n+1)*A369643(2^val(n+1, 2))` -/
def P7930524065032209639.Spec : Prop :=
  ∀ n, P7930524065032209639.a n = A373483 (n + 1)

end A373483

/-! ## A373483.P8878244875203620444

`A369643(A000265(n+1))*A369643(n+1)`
-/

namespace A373483.P8878244875203620444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369643 (A000265 (n + 1)).toNat * A369643 (n + 1)

end

end A373483.P8878244875203620444

namespace A373483

/-- `A369643(A000265(n+1))*A369643(n+1)` -/
def P8878244875203620444.Spec : Prop :=
  ∀ n, P8878244875203620444.a n = A373483 (n + 1)

end A373483

/-! ## A373483.P9392730023802064793

`A369643(A006519(n+1))*A369643(n+1)`
-/

namespace A373483.P9392730023802064793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369643 (A006519 (n + 1)).toNat * A369643 (n + 1)

end

end A373483.P9392730023802064793

namespace A373483

/-- `A369643(A006519(n+1))*A369643(n+1)` -/
def P9392730023802064793.Spec : Prop :=
  ∀ n, P9392730023802064793.a n = A373483 (n + 1)

end A373483

/-! ## A373483.P10154786590377457141

`A373485(gcd(A063534(n+1), A373485(n+1)))`
-/

namespace A373483.P10154786590377457141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373485 (Int.gcd (A063534 (n + 1)) (A373485 (n + 1)))

end

end A373483.P10154786590377457141

namespace A373483

/-- `A373485(gcd(A063534(n+1), A373485(n+1)))` -/
def P10154786590377457141.Spec : Prop :=
  ∀ n, P10154786590377457141.a n = A373483 (n + 1)

end A373483

/-! ## A373483.P8712174190834615433

`and(A248903(A002326(n)), A373143(n+1))`
-/

namespace A373483.P8712174190834615433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A248903 (A002326 n).toNat) (A373143 (n + 1))

end

end A373483.P8712174190834615433

namespace A373483

/-- `and(A248903(A002326(n)), A373143(n+1))` -/
def P8712174190834615433.Spec : Prop :=
  ∀ n, P8712174190834615433.a n = A373483 (n + 1)

end A373483

/-! ## A373483.P7097010157765563644

`A015934(A139250(n))`
-/

namespace A373483.P7097010157765563644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015934 (A139250 n).toNat

end

end A373483.P7097010157765563644

namespace A373483

/-- `A015934(A139250(n))` -/
def P7097010157765563644.Spec : Prop :=
  ∀ n, P7097010157765563644.a n = A373483 (n + 1)

end A373483

/-!
# A373484: Numbers k such that A083345(k) and A276085(k) are both multiples of 3, where A276085 is fully additive with a(p) = p#/p, and A083345 is the numerator of the fully additive function with a(p) = 1/p.

The programs for A373484, the canonical program `A373484.P4127833566770641398` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373484 has offset 1).

The definition of A373484 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8374 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373484.P5066340586921823094

`filter[A305800(n+1), A373483(#)]`
-/

namespace A373484.P5066340586921823094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305800 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P5066340586921823094

namespace A373484

/-- `filter[A305800(n+1), A373483(#)]` -/
def P5066340586921823094.Spec : Prop :=
  ∀ n, P5066340586921823094.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P2423288962935512581

`filter[A305801(n+1), A373483(#)]`
-/

namespace A373484.P2423288962935512581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P2423288962935512581

namespace A373484

/-- `filter[A305801(n+1), A373483(#)]` -/
def P2423288962935512581.Spec : Prop :=
  ∀ n, P2423288962935512581.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P4306616200128374046

`filter[A305810(n+1), A373483(#)]`
-/

namespace A373484.P4306616200128374046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P4306616200128374046

namespace A373484

/-- `filter[A305810(n+1), A373483(#)]` -/
def P4306616200128374046.Spec : Prop :=
  ∀ n, P4306616200128374046.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P10095438031593526143

`filter[A305811(n+1), A373483(#)]`
-/

namespace A373484.P10095438031593526143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305811 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P10095438031593526143

namespace A373484

/-- `filter[A305811(n+1), A373483(#)]` -/
def P10095438031593526143.Spec : Prop :=
  ∀ n, P10095438031593526143.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P12032818925473139288

`filter[A305890(n+1), A373483(#)]`
-/

namespace A373484.P12032818925473139288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P12032818925473139288

namespace A373484

/-- `filter[A305890(n+1), A373483(#)]` -/
def P12032818925473139288.Spec : Prop :=
  ∀ n, P12032818925473139288.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P10208508233528376825

`filter[A305894(n+1), A373483(#)]`
-/

namespace A373484.P10208508233528376825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305894 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P10208508233528376825

namespace A373484

/-- `filter[A305894(n+1), A373483(#)]` -/
def P10208508233528376825.Spec : Prop :=
  ∀ n, P10208508233528376825.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P10348348900462185838

`filter[A305900(n+1), A373483(#)]`
-/

namespace A373484.P10348348900462185838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P10348348900462185838

namespace A373484

/-- `filter[A305900(n+1), A373483(#)]` -/
def P10348348900462185838.Spec : Prop :=
  ∀ n, P10348348900462185838.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P13528796759841183518

`filter[A305903(n+1), A373483(#)]`
-/

namespace A373484.P13528796759841183518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P13528796759841183518

namespace A373484

/-- `filter[A305903(n+1), A373483(#)]` -/
def P13528796759841183518.Spec : Prop :=
  ∀ n, P13528796759841183518.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P299679289955650605

`filter[A305904(n+1), A373483(#)]`
-/

namespace A373484.P299679289955650605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P299679289955650605

namespace A373484

/-- `filter[A305904(n+1), A373483(#)]` -/
def P299679289955650605.Spec : Prop :=
  ∀ n, P299679289955650605.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P14020255379651115076

`filter[A305975(n+1), A373483(#)]`
-/

namespace A373484.P14020255379651115076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P14020255379651115076

namespace A373484

/-- `filter[A305975(n+1), A373483(#)]` -/
def P14020255379651115076.Spec : Prop :=
  ∀ n, P14020255379651115076.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P11560497653715456200

`filter[A305976(n+1), A373483(#)]`
-/

namespace A373484.P11560497653715456200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P11560497653715456200

namespace A373484

/-- `filter[A305976(n+1), A373483(#)]` -/
def P11560497653715456200.Spec : Prop :=
  ∀ n, P11560497653715456200.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P16721518593161153824

`filter[A305979(n+1), A373483(#)]`
-/

namespace A373484.P16721518593161153824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P16721518593161153824

namespace A373484

/-- `filter[A305979(n+1), A373483(#)]` -/
def P16721518593161153824.Spec : Prop :=
  ∀ n, P16721518593161153824.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P16212501413738810887

`filter[A319704(n+1), A373483(#)]`
-/

namespace A373484.P16212501413738810887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P16212501413738810887

namespace A373484

/-- `filter[A319704(n+1), A373483(#)]` -/
def P16212501413738810887.Spec : Prop :=
  ∀ n, P16212501413738810887.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P18067970931382248502

`filter[A319707(n+1), A373483(#)]`
-/

namespace A373484.P18067970931382248502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P18067970931382248502

namespace A373484

/-- `filter[A319707(n+1), A373483(#)]` -/
def P18067970931382248502.Spec : Prop :=
  ∀ n, P18067970931382248502.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P11562477214044494947

`filter[A331304(n+1), A373483(#)]`
-/

namespace A373484.P11562477214044494947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P11562477214044494947

namespace A373484

/-- `filter[A331304(n+1), A373483(#)]` -/
def P11562477214044494947.Spec : Prop :=
  ∀ n, P11562477214044494947.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P15852962711992216837

`filter[A376198(n+1), A373483(#)]`
-/

namespace A373484.P15852962711992216837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376198 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P15852962711992216837

namespace A373484

/-- `filter[A376198(n+1), A373483(#)]` -/
def P15852962711992216837.Spec : Prop :=
  ∀ n, P15852962711992216837.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P14085641924997309836

`filter[A379000(n+1), A373483(#)]`
-/

namespace A373484.P14085641924997309836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P14085641924997309836

namespace A373484

/-- `filter[A379000(n+1), A373483(#)]` -/
def P14085641924997309836.Spec : Prop :=
  ∀ n, P14085641924997309836.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P1360644861122363960

`filter[A305901(n+1), A373483(#)]`
-/

namespace A373484.P1360644861122363960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P1360644861122363960

namespace A373484

/-- `filter[A305901(n+1), A373483(#)]` -/
def P1360644861122363960.Spec : Prop :=
  ∀ n, P1360644861122363960.a n = A373484 (n + 1)

end A373484

/-! ## A373484.P4127833566770641398

`filter[A373144(n+1), A369643(#)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A373484

/-- `filter[A373144(n+1), A369643(#)]` -/
def P4127833566770641398.Spec : Prop :=
  ∀ n, P4127833566770641398.a n = A373484 (n + 1)

theorem P4127833566770641398.correct : P4127833566770641398.Spec := by
  intro n
  simp only [A373484, Nat.add_sub_cancel]

end A373484

/-! ## A373484.P10063662657126369804

`filter[A373144(n+1), A373483(#)]`
-/

namespace A373484.P10063662657126369804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373144 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373483 (f1 j).toNat = 1) n)

end

end A373484.P10063662657126369804

namespace A373484

/-- `filter[A373144(n+1), A373483(#)]` -/
def P10063662657126369804.Spec : Prop :=
  ∀ n, P10063662657126369804.a n = A373484 (n + 1)

end A373484

/-!
# A373485: a(n) = gcd(A083345(n), A276085(n)), where A276085 is fully additive with a(p) = p#/p, and A083345 is the numerator of the fully additive function with a(p) = 1/p.

The programs for A373485, the canonical program `A373485.P729201116521387286` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373485 has offset 1).

The definition of A373485 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276085, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373485.P729201116521387286

`gcd(A083345(n+1), A276085(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A373485

/-- `gcd(A083345(n+1), A276085(n+1))` -/
def P729201116521387286.Spec : Prop :=
  ∀ n, (P729201116521387286.a n : ℤ) = A373485 (n + 1)

theorem P729201116521387286.correct : P729201116521387286.Spec := by
  intro n
  simp only [A373485, Nat.add_sub_cancel]

end A373485

/-! ## A373485.P4582518869233682919

`gcd(A328769(n+1)/(n+1), ∑{d}[n+1, #*A369455((n+1)/#)])`
-/

namespace A373485.P4582518869233682919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((A328769 (n + 1) : ℚ) / (n + 1 : ℚ))) (∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A369455 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat)

end

end A373485.P4582518869233682919

namespace A373485

/-- `gcd(A328769(n+1)/(n+1), ∑{d}[n+1, #*A369455((n+1)/#)])` -/
def P4582518869233682919.Spec : Prop :=
  ∀ n, (P4582518869233682919.a n : ℤ) = A373485 (n + 1)

end A373485

/-! ## A373485.P860844900475727402

`gcd(A328769(n+1)/(n+1), A342001(n+1)/A369008(n+1))`
-/

namespace A373485.P860844900475727402
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((A328769 (n + 1) : ℚ) / (n + 1 : ℚ))) (SequenceMachineLib.roundAway ((A342001 (n + 1) : ℚ) / (A369008 (n + 1) : ℚ)))

end

end A373485.P860844900475727402

namespace A373485

/-- `gcd(A328769(n+1)/(n+1), A342001(n+1)/A369008(n+1))` -/
def P860844900475727402.Spec : Prop :=
  ∀ n, (P860844900475727402.a n : ℤ) = A373485 (n + 1)

end A373485

/-! ## A373485.P5757268228606243401

`gcd(A083345(n+1), A160812(A339512(n)))`
-/

namespace A373485.P5757268228606243401
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A083345 (n + 1)) (A160812 (A339512 n).toNat)

end

end A373485.P5757268228606243401

namespace A373485

/-- `gcd(A083345(n+1), A160812(A339512(n)))` -/
def P5757268228606243401.Spec : Prop :=
  ∀ n, (P5757268228606243401.a n : ℤ) = A373485 (n + 1)

end A373485

/-! ## A373485.P15785936310523303287

`A083345(n+1)%A059126(A299290(n))`
-/

namespace A373485.P15785936310523303287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083345 (n + 1)) (A059126 (A299290 n).toNat)

end

end A373485.P15785936310523303287

namespace A373485

/-- `A083345(n+1)%A059126(A299290(n))` -/
def P15785936310523303287.Spec : Prop :=
  ∀ n, P15785936310523303287.a n = A373485 (n + 1)

end A373485

/-!
# A373486: a(n) = 1 if A276085(n) is a multiple of A003415(n), otherwise 0, where A003415 is the arithmetic derivative and A276085 is fully additive with a(p) = p#/p.

The programs for A373486, the canonical program `A373486.P4560497335640009081` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373486 has offset 1).

The definition of A373486 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373486.P6036504759355724598

`Δ[fp[A373487(n+1)]]`
-/

namespace A373486.P6036504759355724598
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373487 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373486.P6036504759355724598

namespace A373486

/-- `Δ[fp[A373487(n+1)]]` -/
def P6036504759355724598.Spec : Prop :=
  ∀ n, P6036504759355724598.a n = A373486 (n + 1)

end A373486

/-! ## A373486.P4560497335640009081

`C(A373145(n+1), A003415(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373486

/-- `C(A373145(n+1), A003415(n+1))` -/
def P4560497335640009081.Spec : Prop :=
  ∀ n, (P4560497335640009081.a n : ℤ) = A373486 (n + 1)

theorem P4560497335640009081.correct : P4560497335640009081.Spec := by
  intro n
  simp only [A373486, Nat.add_sub_cancel]

end A373486

/-! ## A373486.P16742448536852376300

`and(A172120(1+n), A393067(n+1))`
-/

namespace A373486.P16742448536852376300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A172120 (1 + n)) (A393067 (n + 1))

end

end A373486.P16742448536852376300

namespace A373486

/-- `and(A172120(1+n), A393067(n+1))` -/
def P16742448536852376300.Spec : Prop :=
  ∀ n, P16742448536852376300.a n = A373486 (n + 1)

end A373486

/-! ## A373486.P14551264385520505888

`and(A113397(n+1), A393067(n+1))`
-/

namespace A373486.P14551264385520505888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A113397 (n + 1)) (A393067 (n + 1))

end

end A373486.P14551264385520505888

namespace A373486

/-- `and(A113397(n+1), A393067(n+1))` -/
def P14551264385520505888.Spec : Prop :=
  ∀ n, P14551264385520505888.a n = A373486 (n + 1)

end A373486

/-! ## A373486.P3798389183562051627

`A089801(A316354(2*(n+1))%A067538(n+1))`
-/

namespace A373486.P3798389183562051627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089801 (Int.tmod (A316354 (2 * (n + 1))) (A067538 (n + 1))).toNat

end

end A373486.P3798389183562051627

namespace A373486

/-- `A089801(A316354(2*(n+1))%A067538(n+1))` -/
def P3798389183562051627.Spec : Prop :=
  ∀ n, P3798389183562051627.a n = A373486 (n + 1)

end A373486

/-!
# A373487: Numbers k such that A276085(k) is a multiple of A003415(k), where A003415 is the arithmetic derivative and A276085 is fully additive with a(p) = p#/p.

The programs for A373487, the canonical program `A373487.P12079239083756637001` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373487 has offset 1).

The definition of A373487 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373487.P12079239083756637001

`record[(n+1)*A373486(n+1)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373487

/-- `record[(n+1)*A373486(n+1)]` -/
def P12079239083756637001.Spec : Prop :=
  ∀ n, P12079239083756637001.a n = A373487 (n + 1)

theorem P12079239083756637001.correct : P12079239083756637001.Spec := by
  intro n
  simp only [A373487, Nat.add_sub_cancel]

end A373487

/-! ## A373487.P12276944816495053193

`∪[A000040(n+1), A373488(n+1)]`
-/

namespace A373487.P12276944816495053193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373488 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A373487.P12276944816495053193

namespace A373487

/-- `∪[A000040(n+1), A373488(n+1)]` -/
def P12276944816495053193.Spec : Prop :=
  ∀ n, (P12276944816495053193.a n : ℤ) = A373487 (n + 1)

end A373487

/-! ## A373487.P7666972687717476809

`∪[A008578(n+1), A373488(n+1)]`
-/

namespace A373487.P7666972687717476809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373488 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A373487.P7666972687717476809

namespace A373487

/-- `∪[A008578(n+1), A373488(n+1)]` -/
def P7666972687717476809.Spec : Prop :=
  ∀ n, (P7666972687717476809.a n : ℤ) = A373487 (n + 1)

end A373487

/-! ## A373487.P17500467550519964748

`∪[A240960(n+1), A373488(n+1)]`
-/

namespace A373487.P17500467550519964748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240960 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373488 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A373487.P17500467550519964748

namespace A373487

/-- `∪[A240960(n+1), A373488(n+1)]` -/
def P17500467550519964748.Spec : Prop :=
  ∀ n, (P17500467550519964748.a n : ℤ) = A373487 (n + 1)

end A373487

/-! ## A373487.P17140268731207560078

`lt[0, A373486(n+1)]+1`
-/

namespace A373487.P17140268731207560078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373486 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A373487.P17140268731207560078

namespace A373487

/-- `lt[0, A373486(n+1)]+1` -/
def P17140268731207560078.Spec : Prop :=
  ∀ n, (P17140268731207560078.a n : ℤ) = A373487 (n + 1)

end A373487

/-! ## A373487.P10755994440496944328

`filter[A143719(n+1), A373486(#)]`
-/

namespace A373487.P10755994440496944328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143719 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373487.P10755994440496944328

namespace A373487

/-- `filter[A143719(n+1), A373486(#)]` -/
def P10755994440496944328.Spec : Prop :=
  ∀ n, P10755994440496944328.a n = A373487 (n + 1)

end A373487

/-! ## A373487.P9010732086023476266

`filter[A078779(n+1), A373486(#)]`
-/

namespace A373487.P9010732086023476266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078779 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373487.P9010732086023476266

namespace A373487

/-- `filter[A078779(n+1), A373486(#)]` -/
def P9010732086023476266.Spec : Prop :=
  ∀ n, P9010732086023476266.a n = A373487 (n + 1)

end A373487

/-! ## A373487.P14799370134639624023

`filter[A121684(n+1), A373486(#)]`
-/

namespace A373487.P14799370134639624023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121684 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373487.P14799370134639624023

namespace A373487

/-- `filter[A121684(n+1), A373486(#)]` -/
def P14799370134639624023.Spec : Prop :=
  ∀ n, P14799370134639624023.a n = A373487 (n + 1)

end A373487

/-! ## A373487.P5749328266851380314

`filter[A047504(n+1), A373486(#)]`
-/

namespace A373487.P5749328266851380314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047504 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373487.P5749328266851380314

namespace A373487

/-- `filter[A047504(n+1), A373486(#)]` -/
def P5749328266851380314.Spec : Prop :=
  ∀ n, P5749328266851380314.a n = A373487 (n + 1)

end A373487

/-! ## A373487.P12534562153002199992

`filter[A263837(n+1), A373486(#)]`
-/

namespace A373487.P12534562153002199992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263837 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373487.P12534562153002199992

namespace A373487

/-- `filter[A263837(n+1), A373486(#)]` -/
def P12534562153002199992.Spec : Prop :=
  ∀ n, P12534562153002199992.a n = A373487 (n + 1)

end A373487

/-! ## A373487.P5877319959264564429

`filter[A121176(n+1), A373486(#)]`
-/

namespace A373487.P5877319959264564429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121176 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373487.P5877319959264564429

namespace A373487

/-- `filter[A121176(n+1), A373486(#)]` -/
def P5877319959264564429.Spec : Prop :=
  ∀ n, P5877319959264564429.a n = A373487 (n + 1)

end A373487

/-! ## A373487.P9847028879158618710

`filter[A094520(n+1), A373486(#)]`
-/

namespace A373487.P9847028879158618710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094520 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373487.P9847028879158618710

namespace A373487

/-- `filter[A094520(n+1), A373486(#)]` -/
def P9847028879158618710.Spec : Prop :=
  ∀ n, P9847028879158618710.a n = A373487 (n + 1)

end A373487

/-! ## A373487.P13439003394208084128

`filter[A285100(n+1), A373486(#)]`
-/

namespace A373487.P13439003394208084128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285100 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373487.P13439003394208084128

namespace A373487

/-- `filter[A285100(n+1), A373486(#)]` -/
def P13439003394208084128.Spec : Prop :=
  ∀ n, P13439003394208084128.a n = A373487 (n + 1)

end A373487

/-! ## A373487.P6743030960967251668

`filter[A228869(n+1), A373486(#)]`
-/

namespace A373487.P6743030960967251668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228869 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373487.P6743030960967251668

namespace A373487

/-- `filter[A228869(n+1), A373486(#)]` -/
def P6743030960967251668.Spec : Prop :=
  ∀ n, P6743030960967251668.a n = A373487 (n + 1)

end A373487

/-! ## A373487.P10787854464430497176

`filter[A048107(n+1), A373486(#)]`
-/

namespace A373487.P10787854464430497176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048107 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373487.P10787854464430497176

namespace A373487

/-- `filter[A048107(n+1), A373486(#)]` -/
def P10787854464430497176.Spec : Prop :=
  ∀ n, P10787854464430497176.a n = A373487 (n + 1)

end A373487

/-! ## A373487.P6221026623576245206

`filter[A122132(n+1), A373486(#)]`
-/

namespace A373487.P6221026623576245206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122132 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373487.P6221026623576245206

namespace A373487

/-- `filter[A122132(n+1), A373486(#)]` -/
def P6221026623576245206.Spec : Prop :=
  ∀ n, P6221026623576245206.a n = A373487 (n + 1)

end A373487

/-! ## A373487.P12300112051078450000

`filter[A353511(n+1), A373486(#)]`
-/

namespace A373487.P12300112051078450000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353511 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373487.P12300112051078450000

namespace A373487

/-- `filter[A353511(n+1), A373486(#)]` -/
def P12300112051078450000.Spec : Prop :=
  ∀ n, P12300112051078450000.a n = A373487 (n + 1)

end A373487

/-! ## A373487.P9860580500237658036

`filter[A179983(n+1), A373486(#)]`
-/

namespace A373487.P9860580500237658036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179983 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373487.P9860580500237658036

namespace A373487

/-- `filter[A179983(n+1), A373486(#)]` -/
def P9860580500237658036.Spec : Prop :=
  ∀ n, P9860580500237658036.a n = A373487 (n + 1)

end A373487

/-! ## A373487.P14968316300551114269

`filter[A004709(n+1), A373486(#)]`
-/

namespace A373487.P14968316300551114269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373487.P14968316300551114269

namespace A373487

/-- `filter[A004709(n+1), A373486(#)]` -/
def P14968316300551114269.Spec : Prop :=
  ∀ n, P14968316300551114269.a n = A373487 (n + 1)

end A373487

/-! ## A373487.P16150804113894640701

`filter[A047253(n+1), A373486(#)]`
-/

namespace A373487.P16150804113894640701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047253 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373487.P16150804113894640701

namespace A373487

/-- `filter[A047253(n+1), A373486(#)]` -/
def P16150804113894640701.Spec : Prop :=
  ∀ n, P16150804113894640701.a n = A373487 (n + 1)

end A373487

/-!
# A373488: Nonprime natural numbers k such that A276085(k) is a multiple of A003415(k), where A003415 is the arithmetic derivative and A276085 is the primorial base log-function.

The programs for A373488, the canonical program `A373488.P4849159073643655447` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373488 has offset 1).

The definition of A373488 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1892 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373488.P4849159073643655447

`filter[A373487(n+1), A005171(#)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A373488

/-- `filter[A373487(n+1), A005171(#)]` -/
def P4849159073643655447.Spec : Prop :=
  ∀ n, P4849159073643655447.a n = A373488 (n + 1)

theorem P4849159073643655447.correct : P4849159073643655447.Spec := by
  intro n
  simp only [A373488, Nat.add_sub_cancel]

end A373488

/-! ## A373488.P2540170833372316752

`filter[A373487(n+1), A292438(#)]`
-/

namespace A373488.P2540170833372316752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373487 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A373488.P2540170833372316752

namespace A373488

/-- `filter[A373487(n+1), A292438(#)]` -/
def P2540170833372316752.Spec : Prop :=
  ∀ n, P2540170833372316752.a n = A373488 (n + 1)

end A373488

/-! ## A373488.P2488489043955178110

`filter[A018252(n+1), A373486(#)]`
-/

namespace A373488.P2488489043955178110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373488.P2488489043955178110

namespace A373488

/-- `filter[A018252(n+1), A373486(#)]` -/
def P2488489043955178110.Spec : Prop :=
  ∀ n, P2488489043955178110.a n = A373488 (n + 1)

end A373488

/-! ## A373488.P11375118869788767399

`filter[A141468(n+2), A373486(#)]`
-/

namespace A373488.P11375118869788767399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373488.P11375118869788767399

namespace A373488

/-- `filter[A141468(n+2), A373486(#)]` -/
def P11375118869788767399.Spec : Prop :=
  ∀ n, P11375118869788767399.a n = A373488 (n + 1)

end A373488

/-! ## A373488.P12669057390907329430

`∩[A018252(n+1), A373487(n+1)]`
-/

namespace A373488.P12669057390907329430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373487 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373488.P12669057390907329430

namespace A373488

/-- `∩[A018252(n+1), A373487(n+1)]` -/
def P12669057390907329430.Spec : Prop :=
  ∀ n, (P12669057390907329430.a n : ℤ) = A373488 (n + 1)

end A373488

/-! ## A373488.P6031206256838959335

`∩[A141468(n+1), A373487(n+1)]`
-/

namespace A373488.P6031206256838959335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373487 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373488.P6031206256838959335

namespace A373488

/-- `∩[A141468(n+1), A373487(n+1)]` -/
def P6031206256838959335.Spec : Prop :=
  ∀ n, (P6031206256838959335.a n : ℤ) = A373488 (n + 1)

end A373488

/-! ## A373488.P15366756679329188851

`filter[A222307(2*n+1), A373486(#)]`
-/

namespace A373488.P15366756679329188851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373488.P15366756679329188851

namespace A373488

/-- `filter[A222307(2*n+1), A373486(#)]` -/
def P15366756679329188851.Spec : Prop :=
  ∀ n, P15366756679329188851.a n = A373488 (n + 1)

end A373488

/-! ## A373488.P7909828561077760347

`filter[A069169(n+1), A373486(#)]`
-/

namespace A373488.P7909828561077760347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069169 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373488.P7909828561077760347

namespace A373488

/-- `filter[A069169(n+1), A373486(#)]` -/
def P7909828561077760347.Spec : Prop :=
  ∀ n, P7909828561077760347.a n = A373488 (n + 1)

end A373488

/-! ## A373488.P6811721722510177745

`∩[A069169(n+1), A373487(n+1)]`
-/

namespace A373488.P6811721722510177745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069169 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373487 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373488.P6811721722510177745

namespace A373488

/-- `∩[A069169(n+1), A373487(n+1)]` -/
def P6811721722510177745.Spec : Prop :=
  ∀ n, (P6811721722510177745.a n : ℤ) = A373488 (n + 1)

end A373488

/-! ## A373488.P5601246078724537576

`filter[A377880(n+1), A373486(#)]`
-/

namespace A373488.P5601246078724537576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377880 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373488.P5601246078724537576

namespace A373488

/-- `filter[A377880(n+1), A373486(#)]` -/
def P5601246078724537576.Spec : Prop :=
  ∀ n, P5601246078724537576.a n = A373488 (n + 1)

end A373488

/-! ## A373488.P8258879835350048023

`∩[A373487(n+1), A377880(n+1)]`
-/

namespace A373488.P8258879835350048023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377880 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373488.P8258879835350048023

namespace A373488

/-- `∩[A373487(n+1), A377880(n+1)]` -/
def P8258879835350048023.Spec : Prop :=
  ∀ n, (P8258879835350048023.a n : ℤ) = A373488 (n + 1)

end A373488

/-! ## A373488.P11014157428675151010

`filter[A231879(n+1), A373486(#)]`
-/

namespace A373488.P11014157428675151010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231879 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373488.P11014157428675151010

namespace A373488

/-- `filter[A231879(n+1), A373486(#)]` -/
def P11014157428675151010.Spec : Prop :=
  ∀ n, P11014157428675151010.a n = A373488 (n + 1)

end A373488

/-! ## A373488.P10336961688970689385

`∩[A231879(n+1), A373487(n+1)]`
-/

namespace A373488.P10336961688970689385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231879 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373487 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373488.P10336961688970689385

namespace A373488

/-- `∩[A231879(n+1), A373487(n+1)]` -/
def P10336961688970689385.Spec : Prop :=
  ∀ n, (P10336961688970689385.a n : ℤ) = A373488 (n + 1)

end A373488

/-! ## A373488.P17540594643146636250

`filter[A327476(n+1), A373486(#)]`
-/

namespace A373488.P17540594643146636250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327476 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373488.P17540594643146636250

namespace A373488

/-- `filter[A327476(n+1), A373486(#)]` -/
def P17540594643146636250.Spec : Prop :=
  ∀ n, P17540594643146636250.a n = A373488 (n + 1)

end A373488

/-! ## A373488.P4279762256839713874

`∩[A327476(n+1), A373487(n+1)]`
-/

namespace A373488.P4279762256839713874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327476 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373487 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373488.P4279762256839713874

namespace A373488

/-- `∩[A327476(n+1), A373487(n+1)]` -/
def P4279762256839713874.Spec : Prop :=
  ∀ n, (P4279762256839713874.a n : ℤ) = A373488 (n + 1)

end A373488

/-! ## A373488.P6523244083934083698

`filter[A359870(n+1), A373486(#)]`
-/

namespace A373488.P6523244083934083698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359870 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373488.P6523244083934083698

namespace A373488

/-- `filter[A359870(n+1), A373486(#)]` -/
def P6523244083934083698.Spec : Prop :=
  ∀ n, P6523244083934083698.a n = A373488 (n + 1)

end A373488

/-! ## A373488.P12554060533040697500

`filter[A164276(n+2), A373486(#)]`
-/

namespace A373488.P12554060533040697500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164276 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373488.P12554060533040697500

namespace A373488

/-- `filter[A164276(n+2), A373486(#)]` -/
def P12554060533040697500.Spec : Prop :=
  ∀ n, P12554060533040697500.a n = A373488 (n + 1)

end A373488

/-! ## A373488.P3062346284560640208

`∩[A164276(n+1), A373487(n+1)]`
-/

namespace A373488.P3062346284560640208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164276 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373487 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373488.P3062346284560640208

namespace A373488

/-- `∩[A164276(n+1), A373487(n+1)]` -/
def P3062346284560640208.Spec : Prop :=
  ∀ n, (P3062346284560640208.a n : ℤ) = A373488 (n + 1)

end A373488

/-! ## A373488.P17271295548164145757

`∩[A359870(n+1), A373487(n+1)]`
-/

namespace A373488.P17271295548164145757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359870 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373487 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373488.P17271295548164145757

namespace A373488

/-- `∩[A359870(n+1), A373487(n+1)]` -/
def P17271295548164145757.Spec : Prop :=
  ∀ n, (P17271295548164145757.a n : ℤ) = A373488 (n + 1)

end A373488

/-! ## A373488.P2301289794116439261

`filter[A361102(n+1), A373486(#)]`
-/

namespace A373488.P2301289794116439261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361102 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373486 (f1 j).toNat = 1) n)

end

end A373488.P2301289794116439261

namespace A373488

/-- `filter[A361102(n+1), A373486(#)]` -/
def P2301289794116439261.Spec : Prop :=
  ∀ n, P2301289794116439261.a n = A373488 (n + 1)

end A373488

/-!
# A373489: a(n) = 1 if A003415(n) is a multiple of A276085(n), otherwise 0, where A003415 is the arithmetic derivative and A276085 is the primorial base log-function.

The programs for A373489, there is no canonical definition to state claims against.
-/

/-! ## A373489.P18137538444075159125

`Δ[fp[A373490(n+1)]]`
-/

namespace A373489.P18137538444075159125
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373490 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373489.P18137538444075159125

/-! ## A373489.P13153328786067542051

`char[A373490(1+n)-1]`
-/

namespace A373489.P13153328786067542051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373490 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373489.P13153328786067542051

/-! ## A373489.P16915998071949112222

`C(A373145(n+1), A276085(n+1))`
-/

namespace A373489.P16915998071949112222
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A373145 (n + 1)).toNat (A276085 (n + 1)).toNat

end

end A373489.P16915998071949112222

/-! ## A373489.P16193496800645519990

`A353816(A181144(n)+A111501(n+1))`
-/

namespace A373489.P16193496800645519990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353816 (A181144 n + A111501 (n + 1)).toNat

end

end A373489.P16193496800645519990

/-! ## A373489.P7344187686732558695

`A127241(A127260(n+3)+A127256(2*n+1))`
-/

namespace A373489.P7344187686732558695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127241 (A127260 (n + 3) + A127256 (2 * n + 1)).toNat

end

end A373489.P7344187686732558695

/-!
# A373490: Numbers k for which A003415(k) is a multiple of A276085(k), where A003415 is the arithmetic derivative and A276085 is the primorial base log-function.

The programs for A373490, there is no canonical definition to state claims against.
-/

/-! ## A373490.P10550946883600459021

`record[(n+1)*A373489(n+1)]`
-/

namespace A373490.P10550946883600459021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A373489 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373490.P10550946883600459021

/-! ## A373490.P9464868828370744943

`filter[A080197(1+n), A373489(#)]`
-/

namespace A373490.P9464868828370744943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080197 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P9464868828370744943

/-! ## A373490.P14872539173269612616

`filter[A080681(n+1), A373489(#)]`
-/

namespace A373490.P14872539173269612616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P14872539173269612616

/-! ## A373490.P5649270750196094414

`filter[A080682(n+1), A373489(#)]`
-/

namespace A373490.P5649270750196094414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080682 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P5649270750196094414

/-! ## A373490.P14784862440221890304

`filter[A080683(n+1), A373489(#)]`
-/

namespace A373490.P14784862440221890304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080683 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P14784862440221890304

/-! ## A373490.P13541661486189472628

`filter[A094229(n+1), A373489(#)]`
-/

namespace A373490.P13541661486189472628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094229 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P13541661486189472628

/-! ## A373490.P18338431479892346084

`filter[A174670(n+1), A373489(#)]`
-/

namespace A373490.P18338431479892346084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174670 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P18338431479892346084

/-! ## A373490.P15553038474410500060

`filter[A212554(n+1), A373489(#)]`
-/

namespace A373490.P15553038474410500060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212554 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P15553038474410500060

/-! ## A373490.P7606858957549908050

`filter[A286608(n+1), A373489(#)]`
-/

namespace A373490.P7606858957549908050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286608 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P7606858957549908050

/-! ## A373490.P16935608525352378303

`filter[A379746(n+1), A373489(#)]`
-/

namespace A373490.P16935608525352378303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379746 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P16935608525352378303

/-! ## A373490.P6234783028450728172

`filter[A392869(n+1), A373489(#)]`
-/

namespace A373490.P6234783028450728172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392869 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P6234783028450728172

/-! ## A373490.P18199676560027184937

`filter[A174228(n+1), A373489(#)]`
-/

namespace A373490.P18199676560027184937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174228 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P18199676560027184937

/-! ## A373490.P29630054767285511

`filter[A305810(n+1), A373489(#)]`
-/

namespace A373490.P29630054767285511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P29630054767285511

/-! ## A373490.P1480042974290612913

`filter[A305904(n+1), A373489(#)]`
-/

namespace A373490.P1480042974290612913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P1480042974290612913

/-! ## A373490.P10512136132235417748

`filter[A305801(n+1), A373489(#)]`
-/

namespace A373490.P10512136132235417748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P10512136132235417748

/-! ## A373490.P456883168008314599

`filter[A305890(n+1), A373489(#)]`
-/

namespace A373490.P456883168008314599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P456883168008314599

/-! ## A373490.P10938890592850246762

`filter[A305900(n+1), A373489(#)]`
-/

namespace A373490.P10938890592850246762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P10938890592850246762

/-! ## A373490.P5320625375297678057

`filter[A305903(n+1), A373489(#)]`
-/

namespace A373490.P5320625375297678057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P5320625375297678057

/-! ## A373490.P12119394060214879045

`filter[A319350(n+1), A373489(#)]`
-/

namespace A373490.P12119394060214879045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319350 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P12119394060214879045

/-! ## A373490.P13298215860013631638

`filter[A319704(n+1), A373489(#)]`
-/

namespace A373490.P13298215860013631638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373489 (f1 j).toNat = 1) n)

end

end A373490.P13298215860013631638

/-!
# A373491: a(n) = 1 if A059975(n) and A083345(n) are both multiples of 3, otherwise 0, where A059975 is fully additive with a(p) = p-1, and A083345 is the numerator of the fully additive function with a(p) = 1/p.

The programs for A373491, the canonical program `A373491.P2501266430710898191` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373491 has offset 1).

The definition of A373491 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373491.P15478215432036440656

`Δ[fp[A373492(n+1)]]`
-/

namespace A373491.P15478215432036440656
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373492 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373491.P15478215432036440656

namespace A373491

/-- `Δ[fp[A373492(n+1)]]` -/
def P15478215432036440656.Spec : Prop :=
  ∀ n, P15478215432036440656.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P2501266430710898191

`A079978(A373377(n+1))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A373491

/-- `A079978(A373377(n+1))` -/
def P2501266430710898191.Spec : Prop :=
  ∀ n, P2501266430710898191.a n = A373491 (n + 1)

theorem P2501266430710898191.correct : P2501266430710898191.Spec := by
  intro n
  simp only [A373491, Nat.add_sub_cancel]

end A373491

/-! ## A373491.P15003230023189255700

`A369643(1+n)*A373493(n+1)`
-/

namespace A373491.P15003230023189255700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369643 (1 + n) * A373493 (n + 1)

end

end A373491.P15003230023189255700

namespace A373491

/-- `A369643(1+n)*A373493(n+1)` -/
def P15003230023189255700.Spec : Prop :=
  ∀ n, P15003230023189255700.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P8459381027653083512

`and(A027180(n), A373588(n+1))`
-/

namespace A373491.P8459381027653083512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A027180 n) (A373588 (n + 1))

end

end A373491.P8459381027653083512

namespace A373491

/-- `and(A027180(n), A373588(n+1))` -/
def P8459381027653083512.Spec : Prop :=
  ∀ n, P8459381027653083512.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P12070486365024341654

`and(A027180(n), A373596(n+1))`
-/

namespace A373491.P12070486365024341654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A027180 n) (A373596 (n + 1))

end

end A373491.P12070486365024341654

namespace A373491

/-- `and(A027180(n), A373596(n+1))` -/
def P12070486365024341654.Spec : Prop :=
  ∀ n, P12070486365024341654.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P3071087063819097416

`and(A026917(n), A373588(n+1))`
-/

namespace A373491.P3071087063819097416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A026917 n) (A373588 (n + 1))

end

end A373491.P3071087063819097416

namespace A373491

/-- `and(A026917(n), A373588(n+1))` -/
def P3071087063819097416.Spec : Prop :=
  ∀ n, P3071087063819097416.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P3892740213079151744

`and(A026917(n), A373596(n+1))`
-/

namespace A373491.P3892740213079151744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A026917 n) (A373596 (n + 1))

end

end A373491.P3892740213079151744

namespace A373491

/-- `and(A026917(n), A373596(n+1))` -/
def P3892740213079151744.Spec : Prop :=
  ∀ n, P3892740213079151744.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P16861203063048456468

`and(A005183(n), A373588(n+1))`
-/

namespace A373491.P16861203063048456468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005183 n) (A373588 (n + 1))

end

end A373491.P16861203063048456468

namespace A373491

/-- `and(A005183(n), A373588(n+1))` -/
def P16861203063048456468.Spec : Prop :=
  ∀ n, P16861203063048456468.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P11105958094704055699

`and(A005183(n), A373596(n+1))`
-/

namespace A373491.P11105958094704055699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005183 n) (A373596 (n + 1))

end

end A373491.P11105958094704055699

namespace A373491

/-- `and(A005183(n), A373596(n+1))` -/
def P11105958094704055699.Spec : Prop :=
  ∀ n, P11105958094704055699.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P4641542215989451044

`and(A047859(n), A373588(n+1))`
-/

namespace A373491.P4641542215989451044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A047859 n) (A373588 (n + 1))

end

end A373491.P4641542215989451044

namespace A373491

/-- `and(A047859(n), A373588(n+1))` -/
def P4641542215989451044.Spec : Prop :=
  ∀ n, P4641542215989451044.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P6100808779562118498

`and(A047861(n), A373588(n+1))`
-/

namespace A373491.P6100808779562118498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A047861 n) (A373588 (n + 1))

end

end A373491.P6100808779562118498

namespace A373491

/-- `and(A047861(n), A373588(n+1))` -/
def P6100808779562118498.Spec : Prop :=
  ∀ n, P6100808779562118498.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P12255079456262632592

`and(A047859(n), A373596(n+1))`
-/

namespace A373491.P12255079456262632592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A047859 n) (A373596 (n + 1))

end

end A373491.P12255079456262632592

namespace A373491

/-- `and(A047859(n), A373596(n+1))` -/
def P12255079456262632592.Spec : Prop :=
  ∀ n, P12255079456262632592.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P15967946486447412136

`and(A047861(n), A373596(n+1))`
-/

namespace A373491.P15967946486447412136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A047861 n) (A373596 (n + 1))

end

end A373491.P15967946486447412136

namespace A373491

/-- `and(A047861(n), A373596(n+1))` -/
def P15967946486447412136.Spec : Prop :=
  ∀ n, P15967946486447412136.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P9146212420003519539

`and(A048467(n), A373588(n+1))`
-/

namespace A373491.P9146212420003519539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A048467 n) (A373588 (n + 1))

end

end A373491.P9146212420003519539

namespace A373491

/-- `and(A048467(n), A373588(n+1))` -/
def P9146212420003519539.Spec : Prop :=
  ∀ n, P9146212420003519539.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P13597043224957130560

`and(A002064(n), A373588(n+1))`
-/

namespace A373491.P13597043224957130560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002064 n) (A373588 (n + 1))

end

end A373491.P13597043224957130560

namespace A373491

/-- `and(A002064(n), A373588(n+1))` -/
def P13597043224957130560.Spec : Prop :=
  ∀ n, P13597043224957130560.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P6950219795944496692

`and(A002064(n), A373596(n+1))`
-/

namespace A373491.P6950219795944496692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002064 n) (A373596 (n + 1))

end

end A373491.P6950219795944496692

namespace A373491

/-- `and(A002064(n), A373596(n+1))` -/
def P6950219795944496692.Spec : Prop :=
  ∀ n, P6950219795944496692.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P11290404584827351072

`and(A048482(n), A373588(n+1))`
-/

namespace A373491.P11290404584827351072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A048482 n) (A373588 (n + 1))

end

end A373491.P11290404584827351072

namespace A373491

/-- `and(A048482(n), A373588(n+1))` -/
def P11290404584827351072.Spec : Prop :=
  ∀ n, P11290404584827351072.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P1391520274422735558

`and(A026668(n), A373588(n+1))`
-/

namespace A373491.P1391520274422735558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A026668 n) (A373588 (n + 1))

end

end A373491.P1391520274422735558

namespace A373491

/-- `and(A026668(n), A373588(n+1))` -/
def P1391520274422735558.Spec : Prop :=
  ∀ n, P1391520274422735558.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P4750457247012705050

`and(A026668(n), A373596(n+1))`
-/

namespace A373491.P4750457247012705050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A026668 n) (A373596 (n + 1))

end

end A373491.P4750457247012705050

namespace A373491

/-- `and(A026668(n), A373596(n+1))` -/
def P4750457247012705050.Spec : Prop :=
  ∀ n, P4750457247012705050.a n = A373491 (n + 1)

end A373491

/-! ## A373491.P10817904137681025601

`and(A026701(n), A373588(n+1))`
-/

namespace A373491.P10817904137681025601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A026701 n) (A373588 (n + 1))

end

end A373491.P10817904137681025601

namespace A373491

/-- `and(A026701(n), A373588(n+1))` -/
def P10817904137681025601.Spec : Prop :=
  ∀ n, P10817904137681025601.a n = A373491 (n + 1)

end A373491

/-!
# A373492: Numbers k for which A059975(k) and A083345(k) are both multiples of 3, where A059975 is fully additive with a(p) = p-1, and A083345 is the numerator of the fully additive function with a(p) = 1/p.

The programs for A373492, the canonical program `A373492.P9911028418758767007` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373492 has offset 1).

The definition of A373492 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6612 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373492.P9911028418758767007

`filter[A373494(n+1), A369643(#)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A373492

/-- `filter[A373494(n+1), A369643(#)]` -/
def P9911028418758767007.Spec : Prop :=
  ∀ n, P9911028418758767007.a n = A373492 (n + 1)

theorem P9911028418758767007.correct : P9911028418758767007.Spec := by
  intro n
  simp only [A373492, Nat.add_sub_cancel]

end A373492

/-! ## A373492.P6401444892039587611

`filter[A373494(n+1), A373491(#)]`
-/

namespace A373492.P6401444892039587611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373494 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P6401444892039587611

namespace A373492

/-- `filter[A373494(n+1), A373491(#)]` -/
def P6401444892039587611.Spec : Prop :=
  ∀ n, P6401444892039587611.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P10067718135881411356

`filter[A305904(n+1), A373491(#)]`
-/

namespace A373492.P10067718135881411356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P10067718135881411356

namespace A373492

/-- `filter[A305904(n+1), A373491(#)]` -/
def P10067718135881411356.Spec : Prop :=
  ∀ n, P10067718135881411356.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P7580059540578176212

`filter[A305903(n+1), A373491(#)]`
-/

namespace A373492.P7580059540578176212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P7580059540578176212

namespace A373492

/-- `filter[A305903(n+1), A373491(#)]` -/
def P7580059540578176212.Spec : Prop :=
  ∀ n, P7580059540578176212.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P16784351507806391015

`filter[A305801(n+1), A373491(#)]`
-/

namespace A373492.P16784351507806391015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P16784351507806391015

namespace A373492

/-- `filter[A305801(n+1), A373491(#)]` -/
def P16784351507806391015.Spec : Prop :=
  ∀ n, P16784351507806391015.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P2268856185193470866

`filter[A305900(n+1), A373491(#)]`
-/

namespace A373492.P2268856185193470866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P2268856185193470866

namespace A373492

/-- `filter[A305900(n+1), A373491(#)]` -/
def P2268856185193470866.Spec : Prop :=
  ∀ n, P2268856185193470866.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P15508506121053654331

`filter[A319704(n+1), A373491(#)]`
-/

namespace A373492.P15508506121053654331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P15508506121053654331

namespace A373492

/-- `filter[A319704(n+1), A373491(#)]` -/
def P15508506121053654331.Spec : Prop :=
  ∀ n, P15508506121053654331.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P4788096754100590080

`filter[A319707(n+1), A373491(#)]`
-/

namespace A373492.P4788096754100590080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P4788096754100590080

namespace A373492

/-- `filter[A319707(n+1), A373491(#)]` -/
def P4788096754100590080.Spec : Prop :=
  ∀ n, P4788096754100590080.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P7522018388927113924

`filter[A331304(n+1), A373491(#)]`
-/

namespace A373492.P7522018388927113924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P7522018388927113924

namespace A373492

/-- `filter[A331304(n+1), A373491(#)]` -/
def P7522018388927113924.Spec : Prop :=
  ∀ n, P7522018388927113924.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P14814992429827027293

`filter[A305800(n+1), A373491(#)]`
-/

namespace A373492.P14814992429827027293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305800 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P14814992429827027293

namespace A373492

/-- `filter[A305800(n+1), A373491(#)]` -/
def P14814992429827027293.Spec : Prop :=
  ∀ n, P14814992429827027293.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P4276674340119471350

`filter[A305890(n+1), A373491(#)]`
-/

namespace A373492.P4276674340119471350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P4276674340119471350

namespace A373492

/-- `filter[A305890(n+1), A373491(#)]` -/
def P4276674340119471350.Spec : Prop :=
  ∀ n, P4276674340119471350.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P15800680689819973200

`filter[A305976(n+1), A373491(#)]`
-/

namespace A373492.P15800680689819973200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P15800680689819973200

namespace A373492

/-- `filter[A305976(n+1), A373491(#)]` -/
def P15800680689819973200.Spec : Prop :=
  ∀ n, P15800680689819973200.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P15420147579127273051

`filter[A305979(n+1), A373491(#)]`
-/

namespace A373492.P15420147579127273051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P15420147579127273051

namespace A373492

/-- `filter[A305979(n+1), A373491(#)]` -/
def P15420147579127273051.Spec : Prop :=
  ∀ n, P15420147579127273051.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P12700618743787441351

`filter[A305901(n+1), A373491(#)]`
-/

namespace A373492.P12700618743787441351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P12700618743787441351

namespace A373492

/-- `filter[A305901(n+1), A373491(#)]` -/
def P12700618743787441351.Spec : Prop :=
  ∀ n, P12700618743787441351.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P1742469478709811910

`filter[A332900(n+1), A373491(#)]`
-/

namespace A373492.P1742469478709811910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P1742469478709811910

namespace A373492

/-- `filter[A332900(n+1), A373491(#)]` -/
def P1742469478709811910.Spec : Prop :=
  ∀ n, P1742469478709811910.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P2177527442369562787

`filter[A300827(n+1), A373491(#)]`
-/

namespace A373492.P2177527442369562787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300827 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P2177527442369562787

namespace A373492

/-- `filter[A300827(n+1), A373491(#)]` -/
def P2177527442369562787.Spec : Prop :=
  ∀ n, P2177527442369562787.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P14972632468397077805

`filter[A324401(n+1), A373491(#)]`
-/

namespace A373492.P14972632468397077805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P14972632468397077805

namespace A373492

/-- `filter[A324401(n+1), A373491(#)]` -/
def P14972632468397077805.Spec : Prop :=
  ∀ n, P14972632468397077805.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P3373779982800689342

`filter[A305902(n+1), A373491(#)]`
-/

namespace A373492.P3373779982800689342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305902 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P3373779982800689342

namespace A373492

/-- `filter[A305902(n+1), A373491(#)]` -/
def P3373779982800689342.Spec : Prop :=
  ∀ n, P3373779982800689342.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P4924204612842177662

`filter[A283312(n+1), A373491(#)]`
-/

namespace A373492.P4924204612842177662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373491 (f1 j).toNat = 1) n)

end

end A373492.P4924204612842177662

namespace A373492

/-- `filter[A283312(n+1), A373491(#)]` -/
def P4924204612842177662.Spec : Prop :=
  ∀ n, P4924204612842177662.a n = A373492 (n + 1)

end A373492

/-! ## A373492.P8276796732125243978

`eq[1, A373491(n+1)]+1`
-/

namespace A373492.P8276796732125243978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373491 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373492.P8276796732125243978

namespace A373492

/-- `eq[1, A373491(n+1)]+1` -/
def P8276796732125243978.Spec : Prop :=
  ∀ n, (P8276796732125243978.a n : ℤ) = A373492 (n + 1)

end A373492

/-!
# A373493: a(n) = 1 if A059975(n) and A003415(n) are both multiples of 3, otherwise 0, where A059975 is fully additive with a(p) = p-1, and A003415 is the arithmetic derivative.

The programs for A373493, the canonical program `A373493.P8638053645044117825` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373493 has offset 1).

The definition of A373493 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373493.P12417487966601864445

`Δ[fp[A373494(n+1)]]`
-/

namespace A373493.P12417487966601864445
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373494 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373493.P12417487966601864445

namespace A373493

/-- `Δ[fp[A373494(n+1)]]` -/
def P12417487966601864445.Spec : Prop :=
  ∀ n, P12417487966601864445.a n = A373493 (n + 1)

end A373493

/-! ## A373493.P4331006073129460708

`char[A373494(1+n)-1]`
-/

namespace A373493.P4331006073129460708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373494 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373493.P4331006073129460708

namespace A373493

/-- `char[A373494(1+n)-1]` -/
def P4331006073129460708.Spec : Prop :=
  ∀ n, (P4331006073129460708.a n : ℤ) = A373493 (n + 1)

end A373493

/-! ## A373493.P8638053645044117825

`A079978(A373378(1+n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373493

/-- `A079978(A373378(1+n))` -/
def P8638053645044117825.Spec : Prop :=
  ∀ n, P8638053645044117825.a n = A373493 (n + 1)

theorem P8638053645044117825.correct : P8638053645044117825.Spec := by
  intro n
  simp only [A373493, Nat.add_sub_cancel]

end A373493

/-! ## A373493.P17168836125335377781

`A057078(A373378(n+1)*A373378(n+1))`
-/

namespace A373493.P17168836125335377781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057078 (A373378 (n + 1) * A373378 (n + 1)).toNat

end

end A373493.P17168836125335377781

namespace A373493

/-- `A057078(A373378(n+1)*A373378(n+1))` -/
def P17168836125335377781.Spec : Prop :=
  ∀ n, P17168836125335377781.a n = A373493 (n + 1)

end A373493

/-! ## A373493.P10003204562113012318

`A069246(3*n+4)%gcd(3, A373378(n+1))`
-/

namespace A373493.P10003204562113012318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069246 (3 * n + 4)) (Int.gcd 3 (A373378 (n + 1)) : ℤ)

end

end A373493.P10003204562113012318

namespace A373493

/-- `A069246(3*n+4)%gcd(3, A373378(n+1))` -/
def P10003204562113012318.Spec : Prop :=
  ∀ n, P10003204562113012318.a n = A373493 (n + 1)

end A373493

/-! ## A373493.P8025228506428947736

`A373372(2^A373378(n+1))`
-/

namespace A373493.P8025228506428947736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373372 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A373378 (n + 1) : ℤ))).toNat

end

end A373493.P8025228506428947736

namespace A373493

/-- `A373372(2^A373378(n+1))` -/
def P8025228506428947736.Spec : Prop :=
  ∀ n, P8025228506428947736.a n = A373493 (n + 1)

end A373493

/-! ## A373493.P3664953495944099491

`A373472(2^A373378(n+1))`
-/

namespace A373493.P3664953495944099491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373472 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A373378 (n + 1) : ℤ))).toNat

end

end A373493.P3664953495944099491

namespace A373493

/-- `A373472(2^A373378(n+1))` -/
def P3664953495944099491.Spec : Prop :=
  ∀ n, P3664953495944099491.a n = A373493 (n + 1)

end A373493

/-! ## A373493.P10931972325429779386

`A084122(∑{e}[n+1, #]!/∏{e}[n+1, #!])%A353445(n+1)`
-/

namespace A373493.P10931972325429779386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A084122 (SequenceMachineLib.roundAway ((Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ))).toNat) (A353445 (n + 1))

end

end A373493.P10931972325429779386

namespace A373493

/-- `A084122(∑{e}[n+1, #]!/∏{e}[n+1, #!])%A353445(n+1)` -/
def P10931972325429779386.Spec : Prop :=
  ∀ n, P10931972325429779386.a n = A373493 (n + 1)

end A373493

/-!
# A373494: Numbers k for which A059975(k) and A003415(k) are both multiples of 3, where A059975 is fully additive with a(p) = p-1, and A003415 is the arithmetic derivative.

The programs for A373494, the canonical program `A373494.P14928241058208554903` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373494 has offset 1).

The definition of A373494 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9891 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373494.P14928241058208554903

`record[(1+n)*A373493(n+1)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373494

/-- `record[(1+n)*A373493(n+1)]` -/
def P14928241058208554903.Spec : Prop :=
  ∀ n, P14928241058208554903.a n = A373494 (n + 1)

theorem P14928241058208554903.correct : P14928241058208554903.Spec := by
  intro n
  simp only [A373494, Nat.add_sub_cancel]

end A373494

/-! ## A373494.P3726497545872518201

`filter[A305810(n+1), A373493(#)]`
-/

namespace A373494.P3726497545872518201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P3726497545872518201

namespace A373494

/-- `filter[A305810(n+1), A373493(#)]` -/
def P3726497545872518201.Spec : Prop :=
  ∀ n, P3726497545872518201.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P8351272244796078531

`filter[A305894(n+1), A373493(#)]`
-/

namespace A373494.P8351272244796078531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305894 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P8351272244796078531

namespace A373494

/-- `filter[A305894(n+1), A373493(#)]` -/
def P8351272244796078531.Spec : Prop :=
  ∀ n, P8351272244796078531.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P13155178398607913912

`filter[A305904(n+1), A373493(#)]`
-/

namespace A373494.P13155178398607913912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P13155178398607913912

namespace A373494

/-- `filter[A305904(n+1), A373493(#)]` -/
def P13155178398607913912.Spec : Prop :=
  ∀ n, P13155178398607913912.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P5451410751077452627

`filter[A305903(n+1), A373493(#)]`
-/

namespace A373494.P5451410751077452627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P5451410751077452627

namespace A373494

/-- `filter[A305903(n+1), A373493(#)]` -/
def P5451410751077452627.Spec : Prop :=
  ∀ n, P5451410751077452627.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P16941566802170127790

`filter[A305801(n+1), A373493(#)]`
-/

namespace A373494.P16941566802170127790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P16941566802170127790

namespace A373494

/-- `filter[A305801(n+1), A373493(#)]` -/
def P16941566802170127790.Spec : Prop :=
  ∀ n, P16941566802170127790.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P7540309680203454392

`filter[A305900(n+1), A373493(#)]`
-/

namespace A373494.P7540309680203454392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P7540309680203454392

namespace A373494

/-- `filter[A305900(n+1), A373493(#)]` -/
def P7540309680203454392.Spec : Prop :=
  ∀ n, P7540309680203454392.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P3194112912556332466

`filter[A319704(n+1), A373493(#)]`
-/

namespace A373494.P3194112912556332466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P3194112912556332466

namespace A373494

/-- `filter[A319704(n+1), A373493(#)]` -/
def P3194112912556332466.Spec : Prop :=
  ∀ n, P3194112912556332466.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P13259385028119255691

`filter[A319707(n+1), A373493(#)]`
-/

namespace A373494.P13259385028119255691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P13259385028119255691

namespace A373494

/-- `filter[A319707(n+1), A373493(#)]` -/
def P13259385028119255691.Spec : Prop :=
  ∀ n, P13259385028119255691.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P6941849491250537259

`filter[A331304(n+1), A373493(#)]`
-/

namespace A373494.P6941849491250537259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P6941849491250537259

namespace A373494

/-- `filter[A331304(n+1), A373493(#)]` -/
def P6941849491250537259.Spec : Prop :=
  ∀ n, P6941849491250537259.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P987130674303052102

`filter[A379000(n+1), A373493(#)]`
-/

namespace A373494.P987130674303052102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P987130674303052102

namespace A373494

/-- `filter[A379000(n+1), A373493(#)]` -/
def P987130674303052102.Spec : Prop :=
  ∀ n, P987130674303052102.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P16261927223767726390

`filter[A305800(n+1), A373493(#)]`
-/

namespace A373494.P16261927223767726390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305800 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P16261927223767726390

namespace A373494

/-- `filter[A305800(n+1), A373493(#)]` -/
def P16261927223767726390.Spec : Prop :=
  ∀ n, P16261927223767726390.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P6693164402686713611

`filter[A305890(n+1), A373493(#)]`
-/

namespace A373494.P6693164402686713611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P6693164402686713611

namespace A373494

/-- `filter[A305890(n+1), A373493(#)]` -/
def P6693164402686713611.Spec : Prop :=
  ∀ n, P6693164402686713611.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P13348428613100227677

`filter[A305979(n+1), A373493(#)]`
-/

namespace A373494.P13348428613100227677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P13348428613100227677

namespace A373494

/-- `filter[A305979(n+1), A373493(#)]` -/
def P13348428613100227677.Spec : Prop :=
  ∀ n, P13348428613100227677.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P8533774895082633565

`filter[A305976(n+1), A373493(#)]`
-/

namespace A373494.P8533774895082633565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P8533774895082633565

namespace A373494

/-- `filter[A305976(n+1), A373493(#)]` -/
def P8533774895082633565.Spec : Prop :=
  ∀ n, P8533774895082633565.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P5144368226344526794

`filter[A305901(n+1), A373493(#)]`
-/

namespace A373494.P5144368226344526794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P5144368226344526794

namespace A373494

/-- `filter[A305901(n+1), A373493(#)]` -/
def P5144368226344526794.Spec : Prop :=
  ∀ n, P5144368226344526794.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P2495326443146974067

`filter[A324400(n+1), A373493(#)]`
-/

namespace A373494.P2495326443146974067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324400 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P2495326443146974067

namespace A373494

/-- `filter[A324400(n+1), A373493(#)]` -/
def P2495326443146974067.Spec : Prop :=
  ∀ n, P2495326443146974067.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P14578878503694082346

`filter[A332900(n+1), A373493(#)]`
-/

namespace A373494.P14578878503694082346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P14578878503694082346

namespace A373494

/-- `filter[A332900(n+1), A373493(#)]` -/
def P14578878503694082346.Spec : Prop :=
  ∀ n, P14578878503694082346.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P5520687387260333653

`filter[A300827(n+1), A373493(#)]`
-/

namespace A373494.P5520687387260333653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300827 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P5520687387260333653

namespace A373494

/-- `filter[A300827(n+1), A373493(#)]` -/
def P5520687387260333653.Spec : Prop :=
  ∀ n, P5520687387260333653.a n = A373494 (n + 1)

end A373494

/-! ## A373494.P3209901960284837725

`filter[A324401(n+1), A373493(#)]`
-/

namespace A373494.P3209901960284837725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373493 (f1 j).toNat = 1) n)

end

end A373494.P3209901960284837725

namespace A373494

/-- `filter[A324401(n+1), A373493(#)]` -/
def P3209901960284837725.Spec : Prop :=
  ∀ n, P3209901960284837725.a n = A373494 (n + 1)

end A373494

/-!
# A373496: Number of (binary) heaps with element set [n] and length n+1.

The programs for A373496, there is no canonical definition to state claims against.
-/

/-! ## A373496.P8384448534307073309

`A373451(∑[n+1]+n)`
-/

namespace A373496.P8384448534307073309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373451 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A373496.P8384448534307073309

/-! ## A373496.P12331932068438696266

`record[A373451(n)-A320253(n+1)]`
-/

namespace A373496.P12331932068438696266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373451 n - A320253 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373496.P12331932068438696266

/-!
# A373497: If n is prime, a(n) = 1 if the number of steps in its prime index chain is odd, a(n) = -1 if the number of steps is even, and a(n) = 0 is n is composite or 1.

The programs for A373497, there is no canonical definition to state claims against.
-/

/-! ## A373497.P6939418183386298235

`A062157(A078442(1+n)^A275297(n))`
-/

namespace A373497.P6939418183386298235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (SequenceMachineLib.roundAway ((A078442 (1 + n) : ℚ) ^ (A275297 n : ℤ))).toNat

end

end A373497.P6939418183386298235

/-! ## A373497.P15389767061510242219

`A286755(A211655(n+2))`
-/

namespace A373497.P15389767061510242219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286755 (A211655 (n + 2)).toNat

end

end A373497.P15389767061510242219

/-!
# A373498: a(a(a(n))) = A370655(n).

The programs for A373498, there is no canonical definition to state claims against.
-/

/-! ## A373498.P15356531590503263959

`fo[A374447(n+1)-1]+1`
-/

namespace A373498.P15356531590503263959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374447 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A373498.P15356531590503263959

/-! ## A373498.P7341162159465330302

`A374531(A370655(1+n))`
-/

namespace A373498.P7341162159465330302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374531 (A370655 (1 + n)).toNat

end

end A373498.P7341162159465330302

/-! ## A373498.P12597810102819452074

`A374494(A374447(1+n))`
-/

namespace A373498.P12597810102819452074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374494 (A374447 (1 + n)).toNat

end

end A373498.P12597810102819452074

/-! ## A373498.P12110488962229838362

`A370655(A374494(A374494(n+1)))`
-/

namespace A373498.P12110488962229838362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370655 (A374494 (A374494 (n + 1)).toNat).toNat

end

end A373498.P12110488962229838362

/-! ## A373498.P12524071431618961614

`A374447(A374531(A374531(n+1)))`
-/

namespace A373498.P12524071431618961614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374447 (A374531 (A374531 (n + 1)).toNat).toNat

end

end A373498.P12524071431618961614

/-!
# A373499: a(n) = Sum_{i=1..n-1} binomial(prime(n),prime(i)).

The programs for A373499, the canonical program `A373499.P6196490568011449657` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373499 has offset 1).

The definition of A373499 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n-1, C(A000040(n+1), A000040(#+1))]` (program `A373499.P6196490568011449657`, by `A373499.P6196490568011449657.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373499.P6196490568011449657

`∑{#}[n-1, C(A000040(n+1), A000040(#+1))]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A373499

/-- `∑{#}[n-1, C(A000040(n+1), A000040(#+1))]` -/
def P6196490568011449657.Spec : Prop :=
  ∀ n, (P6196490568011449657.a n : ℤ) = A373499 (n + 1)

theorem P6196490568011449657.correct : P6196490568011449657.Spec := by
  intro n
  simp only [A373499, Nat.add_sub_cancel]

end A373499

/-! ## A373499.P14791398462564591377

`A121497(A000040(n+1))-1`
-/

namespace A373499.P14791398462564591377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121497 (A000040 (n + 1)).toNat - 1

end

end A373499.P14791398462564591377

namespace A373499

/-- `A121497(A000040(n+1))-1` -/
def P14791398462564591377.Spec : Prop :=
  ∀ n, P14791398462564591377.a n = A373499 (n + 1)

end A373499

/-! ## A373499.P38765316880626417

`∑{p}[A002110(n), C(A000040(n+1), #)]`
-/

namespace A373499.P38765316880626417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.choose (A000040 (n + 1)).toNat p

end

end A373499.P38765316880626417

namespace A373499

/-- `∑{p}[A002110(n), C(A000040(n+1), #)]` -/
def P38765316880626417.Spec : Prop :=
  ∀ n, (P38765316880626417.a n : ℤ) = A373499 (n + 1)

end A373499

