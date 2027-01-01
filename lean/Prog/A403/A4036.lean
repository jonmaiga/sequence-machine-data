import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C042
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C053
import Seq.B001.C006
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C001
import Seq.B008.C000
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
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import Tactics.Generated.keepers_merged_references
import Tactics.common_recurrence
import Tactics.generating_function

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A403608: Number of zeros in the binary expansion of the n-th triangular number.

The programs for A403608, the canonical program `A403608.P7413246170011811321` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403608 has offset 0).

The definition of A403608 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403608.P7413246170011811321

`A023416(A000217(n))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A403608

/-- `A023416(A000217(n))` -/
def P7413246170011811321.Spec : Prop :=
  ∀ n, P7413246170011811321.a n = A403608 n

theorem P7413246170011811321.correct : P7413246170011811321.Spec := by
  intro n
  simp only [A403608]

end A403608

/-! ## A403608.P8752515421997399675

`A023416(∑[n])`
-/

namespace A403608.P8752515421997399675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A403608.P8752515421997399675

namespace A403608

/-- `A023416(∑[n])` -/
def P8752515421997399675.Spec : Prop :=
  ∀ n, P8752515421997399675.a n = A403608 n

end A403608

/-! ## A403608.P686515277515484597

`A080791(A000051(A080791(n²+n)))`
-/

namespace A403608.P686515277515484597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 (A000051 (A080791 (n ^ 2 + n)).toNat).toNat

end

end A403608.P686515277515484597

namespace A403608

/-- `A080791(A000051(A080791(n²+n)))` -/
def P686515277515484597.Spec : Prop :=
  ∀ n, P686515277515484597.a n = A403608 n

end A403608

/-!
# A403609: Minimum numbers k = p1^alpha_1*...*pr^alpha_r such that x has maximum order modulo p1^e1*...*pr^er, ei >= alpha_i if and only if x has maximum order modulo k.

The programs for A403609, there is no canonical definition to state claims against.
-/

/-! ## A403609.P16862178566083885575

`∑[A399088(3^n)]²`
-/

namespace A403609.P16862178566083885575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399088 (3 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A403609.P16862178566083885575

/-! ## A403609.P2778143423847661851

`A127398(A047963(n))`
-/

namespace A403609.P2778143423847661851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127398 (A047963 n).toNat

end

end A403609.P2778143423847661851

/-!
# A403613: a(n) is the sum of the cell labels of a hexagon with a side consisting of n cells in a zigzag numbering of a 120-degree sector of a hexagonal lattice.

The programs for A403613, the canonical program `A403613.P6677105121544938555` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403613 has offset 1).

The definition of A403613 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403613.P6677105121544938555

`ogf((1+26x+70x^2+26x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403613

/-- `ogf((1+26x+70x^2+26x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P6677105121544938555.Spec : Prop :=
  ∀ n, P6677105121544938555.a n = A403613 (n + 1)

theorem P6677105121544938555.correct : P6677105121544938555.Spec := by
  intro n
  simp only [A403613, Nat.add_sub_cancel]

end A403613

/-! ## A403613.P6406425286768270511

`1+(n+1)*n*(31*(n+1)*n+28)/6`
-/

namespace A403613.P6406425286768270511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + ((n + 1) * n * (31 * (n + 1) * n + 28) : ℚ) / 6

end

end A403613.P6406425286768270511

namespace A403613

/-- `1+(n+1)*n*(31*(n+1)*n+28)/6` -/
def P6406425286768270511.Spec : Prop :=
  ∀ n, P6406425286768270511.a n = (A403613 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6406425286768270511.correct : P6406425286768270511.Spec := by
  sequence_tactic Tactics.generating_function [A403613] [A403613.P6406425286768270511.a, A403613.P6677105121544938555.a] [] {numerator := [1, 26, 70, 26, 1], denominator := [1, -5, 10, -10, 5, -1], expansion := "canonical", features := []}

end A403613

/-! ## A403613.P14726336830179412210

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)+124` with `a(0)=1, a(1)=31, a(2)=215, a(3)=801`
-/

namespace A403613.P14726336830179412210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 31, 215, 801] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) + 124

end

end A403613.P14726336830179412210

namespace A403613

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)+124` -/
def P14726336830179412210.Spec : Prop :=
  ∀ n, P14726336830179412210.a n = A403613 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14726336830179412210.correct : P14726336830179412210.Spec := by
  sequence_tactic Tactics.generating_function [A403613] [A403613.P14726336830179412210.a, A403613.P6677105121544938555.a] [] {numerator := [1, 26, 70, 26, 1], denominator := [1, -5, 10, -10, 5, -1], expansion := "canonical", seeds := 4, shifts := [1, 2, 3, 4], features := []}

end A403613

/-!
# A403623: 3-smooth perfect powers: numbers of the form 2^i * 3^j with i,j >= 0 and gcd(i, j) != 1.

The programs for A403623, there is no canonical definition to state claims against.
-/

/-! ## A403623.P1797947714560374348

`∩[A003586(n+1), A403627(n+1)]`
-/

namespace A403623.P1797947714560374348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003586 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403623.P1797947714560374348

/-! ## A403623.P12197993466325965345

`∩[A355580(n+1), A403627(n+1)]`
-/

namespace A403623.P12197993466325965345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355580 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403623.P12197993466325965345

/-! ## A403623.P3569712908128550239

`∩[A108319(n+1), A403627(n+1)]`
-/

namespace A403623.P3569712908128550239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403623.P3569712908128550239

/-! ## A403623.P11680662585614391831

`∩[A308299(n+1), A403627(n+1)]`
-/

namespace A403623.P11680662585614391831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308299 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403623.P11680662585614391831

/-! ## A403623.P1520682053048175864

`∩[A219174(n+1), A403627(n+1)]`
-/

namespace A403623.P1520682053048175864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219174 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403623.P1520682053048175864

/-! ## A403623.P17329779348388088983

`∩[A318400(n+1), A403627(n+1)]`
-/

namespace A403623.P17329779348388088983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318400 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403623.P17329779348388088983

/-! ## A403623.P15212599978854688574

`∩[A001597(n+1), A003586(n+1)]`
-/

namespace A403623.P15212599978854688574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003586 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403623.P15212599978854688574

/-! ## A403623.P1429764016304620829

`∩[A001597(n+1), A355580(n+1)]`
-/

namespace A403623.P1429764016304620829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355580 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403623.P1429764016304620829

/-! ## A403623.P4820347656273772338

`∩[A356940(n+1), A403627(n+1)]`
-/

namespace A403623.P4820347656273772338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356940 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403623.P4820347656273772338

/-! ## A403623.P9587866505257373045

`∩[A331936(n+1), A403627(n+1)]`
-/

namespace A403623.P9587866505257373045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331936 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403623.P9587866505257373045

/-!
# A403624: Numbers k such that the greatest common divisor of the exponents of the highest powers of 2 and 3 dividing k is greater than 1.

The programs for A403624, there is no canonical definition to state claims against.
-/

/-! ## A403624.P10708440822788390672

`∩[A355200(n+1), A403625(n+1)]`
-/

namespace A403624.P10708440822788390672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355200 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403625 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403624.P10708440822788390672

/-! ## A403624.P5948652912035130119

`∩[A359376(n+1), A403625(n+1)]`
-/

namespace A403624.P5948652912035130119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359376 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403625 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403624.P5948652912035130119

/-! ## A403624.P5430620942667396242

`∩[A047229(n+1), A403625(n+1)]`
-/

namespace A403624.P5430620942667396242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403625 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403624.P5430620942667396242

/-! ## A403624.P18230548698322515058

`filter[A403625(n+1), A359379(#)]`
-/

namespace A403624.P18230548698322515058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403625 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359379 (f1 j).toNat = 1) n)

end

end A403624.P18230548698322515058

/-! ## A403624.P15575231753321596770

`eq[A096284(n+3), A275001(n)]`
-/

namespace A403624.P15575231753321596770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096284 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275001 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403624.P15575231753321596770

/-!
# A403625: Numbers k such that the exponents of the highest powers of 2 and 3 dividing k are not coprime.

The programs for A403625, there is no canonical definition to state claims against.
-/

/-! ## A403625.P18344655605219553023

`∪[A007310(n+1), A403624(n+1)]`
-/

namespace A403625.P18344655605219553023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007310 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403624 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A403625.P18344655605219553023

/-! ## A403625.P4499082138321645613

`∪[A084087(n+1), A403624(n+1)]`
-/

namespace A403625.P4499082138321645613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403624 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A403625.P4499082138321645613

/-! ## A403625.P16865675380003130433

`∪[A339690(n+1), A403624(n+1)]`
-/

namespace A403625.P16865675380003130433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339690 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403624 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A403625.P16865675380003130433

/-! ## A403625.P17708908833012034820

`∪[A359380(n+1), A403624(n+1)]`
-/

namespace A403625.P17708908833012034820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359380 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403624 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A403625.P17708908833012034820

/-! ## A403625.P9130611319865944037

`∪[A374044(n+1), A403624(n+1)]`
-/

namespace A403625.P9130611319865944037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374044 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403624 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A403625.P9130611319865944037

/-!
# A403626: Greatest common divisor of the exponents of the highest powers of 2 and 3 dividing k.

The programs for A403626, the canonical program `A403626.P1189883173233363096` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403626 has offset 1).

The definition of A403626 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403626.P1189883173233363096

`gcd(val(n+1, 2), val(n+1, 3))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403626

/-- `gcd(val(n+1, 2), val(n+1, 3))` -/
def P1189883173233363096.Spec : Prop :=
  ∀ n, (P1189883173233363096.a n : ℤ) = A403626 (n + 1)

theorem P1189883173233363096.correct : P1189883173233363096.Spec := by
  intro n
  simp only [A403626, Nat.add_sub_cancel]

end A403626

/-! ## A403626.P15461319706455921032

`gcd(A007814(n+1), A007949(n+1))`
-/

namespace A403626.P15461319706455921032
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007814 (n + 1)) (A007949 (n + 1))

end

end A403626.P15461319706455921032

namespace A403626

/-- `gcd(A007814(n+1), A007949(n+1))` -/
def P15461319706455921032.Spec : Prop :=
  ∀ n, (P15461319706455921032.a n : ℤ) = A403626 (n + 1)

end A403626

/-! ## A403626.P776167167181809453

`gcd(A122841(n+1), A244417(n+1))`
-/

namespace A403626.P776167167181809453
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A122841 (n + 1)) (A244417 (n + 1))

end

end A403626.P776167167181809453

namespace A403626

/-- `gcd(A122841(n+1), A244417(n+1))` -/
def P776167167181809453.Spec : Prop :=
  ∀ n, (P776167167181809453.a n : ℤ) = A403626 (n + 1)

end A403626

/-! ## A403626.P7392168535326091805

`A129308(A110538(n+1))`
-/

namespace A403626.P7392168535326091805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129308 (A110538 (n + 1)).toNat

end

end A403626.P7392168535326091805

namespace A403626

/-- `A129308(A110538(n+1))` -/
def P7392168535326091805.Spec : Prop :=
  ∀ n, P7392168535326091805.a n = A403626 (n + 1)

end A403626

/-!
# A403627: 5-smooth perfect powers: numbers of the form 2^i * 3^j * 5^k with i,j,k >= 0 and gcd(i, j, k) != 1.

The programs for A403627, there is no canonical definition to state claims against.
-/

/-! ## A403627.P1191937973956727173

`∩[A001597(n+1), A051037(n+1)]`
-/

namespace A403627.P1191937973956727173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051037 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403627.P1191937973956727173

/-! ## A403627.P17891703205318530003

`filter[A051037(n+1), A075802(#)]`
-/

namespace A403627.P17891703205318530003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051037 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A403627.P17891703205318530003

/-! ## A403627.P10073076283280478164

`filter[A124455(n+1), A075802(#)]`
-/

namespace A403627.P10073076283280478164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124455 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A403627.P10073076283280478164

/-! ## A403627.P11608245858366839916

`filter[A187041(n+1), A075802(#)]`
-/

namespace A403627.P11608245858366839916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187041 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A403627.P11608245858366839916

/-! ## A403627.P11737506166164812898

`filter[A305759(n+1), A075802(#)]`
-/

namespace A403627.P11737506166164812898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305759 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A403627.P11737506166164812898

/-!
# A403628: Perfect powers whose number of divisors is a power of 2.

The programs for A403628, there is no canonical definition to state claims against.
-/

/-! ## A403628.P6414939732395135349

`∩[A401482(n+1), A402673(n+1)]`
-/

namespace A403628.P6414939732395135349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401482 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402673 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403628.P6414939732395135349

/-! ## A403628.P11974337024464806852

`∩[A070265(n+1), A401482(n+1)]`
-/

namespace A403628.P11974337024464806852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070265 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401482 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403628.P11974337024464806852

/-! ## A403628.P3832817432649749549

`∩[A076467(n+1), A401482(n+1)]`
-/

namespace A403628.P3832817432649749549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076467 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401482 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403628.P3832817432649749549

/-! ## A403628.P5618202260300677246

`∩[A175050(n+1), A401482(n+1)]`
-/

namespace A403628.P5618202260300677246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401482 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403628.P5618202260300677246

/-! ## A403628.P9654507747046447371

`∩[A401482(n+1), A403629(n+1)]`
-/

namespace A403628.P9654507747046447371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401482 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403629 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403628.P9654507747046447371

/-! ## A403628.P10522993028355475797

`∩[A401482(n+1), A402672(n+1)]`
-/

namespace A403628.P10522993028355475797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401482 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402672 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403628.P10522993028355475797

/-! ## A403628.P15821265435956507787

`∩[A001597(n+1), A401482(n+1)]`
-/

namespace A403628.P15821265435956507787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401482 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403628.P15821265435956507787

/-!
# A403629: Perfect powers that are exponentially squarefree numbers.

The programs for A403629, there is no canonical definition to state claims against.
-/

/-! ## A403629.P7757179762645976383

`∩[A001597(n+1), A384418(n+1)]`
-/

namespace A403629.P7757179762645976383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384418 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403629.P7757179762645976383

/-! ## A403629.P7429426969889386712

`∩[A384418(n+1), A396856(n+1)]`
-/

namespace A403629.P7429426969889386712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384418 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403629.P7429426969889386712

/-! ## A403629.P2765407047183043790

`∩[A304449(n+1), A384418(n+1)]`
-/

namespace A403629.P2765407047183043790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304449 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384418 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403629.P2765407047183043790

/-! ## A403629.P9624873307386955842

`∩[A001597(n+1), A209061(n+1)]`
-/

namespace A403629.P9624873307386955842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209061 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403629.P9624873307386955842

/-! ## A403629.P13530907424975534766

`filter[A209061(n+1), A075802(#)]`
-/

namespace A403629.P13530907424975534766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209061 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A403629.P13530907424975534766

/-! ## A403629.P6249274945315395625

`filter[A001597(n+1), A370598(#)]`
-/

namespace A403629.P6249274945315395625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370598 (f1 j).toNat = 1) n)

end

end A403629.P6249274945315395625

/-! ## A403629.P5313593878138082692

`filter[A384418(n+1), A075802(#)]`
-/

namespace A403629.P5313593878138082692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384418 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A403629.P5313593878138082692

/-!
# A403632: Numbers k such that psi(k) = phi(sigma(k)), where psi is the Dedekind psi function A001615.

The programs for A403632, there is no canonical definition to state claims against.
-/

/-! ## A403632.P8024334828355898388

`∩[A062503(n+1), A379112(n+1)]`
-/

namespace A403632.P8024334828355898388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062503 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403632.P8024334828355898388

/-! ## A403632.P8442884492516739518

`∩[A182120(n+1), A379112(n+1)]`
-/

namespace A403632.P8442884492516739518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182120 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403632.P8442884492516739518

/-! ## A403632.P2565343534239639610

`∩[A338325(n+1), A379112(n+1)]`
-/

namespace A403632.P2565343534239639610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338325 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403632.P2565343534239639610

/-! ## A403632.P15036690124023433616

`∩[A056166(n+1), A379112(n+1)]`
-/

namespace A403632.P15036690124023433616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056166 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403632.P15036690124023433616

/-! ## A403632.P1054848007873193130

`∩[A365003(n+1), A379112(n+1)]`
-/

namespace A403632.P1054848007873193130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365003 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403632.P1054848007873193130

/-!
# A403639: Maximum size of a subset S of {1,...,n} such that y - x does not divide y whenever x, y are in S and y - x >= 2.

The programs for A403639, the canonical program `A403639.P7214076305818488106` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403639 has offset 1).

The definition of A403639 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A403639.P7214076305818488106

`ceil((n+1)/2)+ceil(A000523(n+1)/2)`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A403639

/-- `ceil((n+1)/2)+ceil(A000523(n+1)/2)` -/
def P7214076305818488106.Spec : Prop :=
  ∀ n, P7214076305818488106.a n = A403639 (n + 1)

theorem P7214076305818488106.correct : P7214076305818488106.Spec := by
  intro n
  simp only [A403639, Nat.add_sub_cancel]

end A403639

/-! ## A403639.P16207983389852387886

`fp[∪[2^(2*n+1)-1, 2*n]]`
-/

namespace A403639.P16207983389852387886
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (2 * n + 1) : ℤ) - 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A403639.P16207983389852387886

namespace A403639

/-- `fp[∪[2^(2*n+1)-1, 2*n]]` -/
def P16207983389852387886.Spec : Prop :=
  ∀ n, (P16207983389852387886.a n : ℤ) = A403639 (n + 1)

end A403639

/-! ## A403639.P16374392529784236856

`A110654(A000523(n+1))+A110654(n+1)`
-/

namespace A403639.P16374392529784236856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A000523 (n + 1)).toNat + A110654 (n + 1)

end

end A403639.P16374392529784236856

namespace A403639

/-- `A110654(A000523(n+1))+A110654(n+1)` -/
def P16374392529784236856.Spec : Prop :=
  ∀ n, P16374392529784236856.a n = A403639 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16374392529784236856.correct : P16374392529784236856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A403639] [A403639.P16374392529784236856.a, A403639.P7214076305818488106.a] [A000523, A000523.P3314682526375882520.a, A110654, A110654.P360289776162656549.a]

end A403639

/-! ## A403639.P6189651102282326384

`A108956(A277095(n+1))`
-/

namespace A403639.P6189651102282326384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108956 (A277095 (n + 1)).toNat

end

end A403639.P6189651102282326384

namespace A403639

/-- `A108956(A277095(n+1))` -/
def P6189651102282326384.Spec : Prop :=
  ∀ n, P6189651102282326384.a n = A403639 (n + 1)

end A403639

/-! ## A403639.P9310256022617056606

`A255121(A198383(n+1))`
-/

namespace A403639.P9310256022617056606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255121 (A198383 (n + 1)).toNat

end

end A403639.P9310256022617056606

namespace A403639

/-- `A255121(A198383(n+1))` -/
def P9310256022617056606.Spec : Prop :=
  ∀ n, P9310256022617056606.a n = A403639 (n + 1)

end A403639

/-!
# A403641: Square roots of the central entries in primitive 3 X 3 magic squares of nine distinct positive integers with exactly six square entries and two complete lines of squares through the center.

The programs for A403641, there is no canonical definition to state claims against.
-/

/-! ## A403641.P14135667117951379214

`A061442(A250127(n+1))`
-/

namespace A403641.P14135667117951379214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061442 (A250127 (n + 1)).toNat

end

end A403641.P14135667117951379214

/-!
# A403649: a(n) is the smallest superabundant number (A004394) which is divisible by prime(n).

The programs for A403649, there is no canonical definition to state claims against.
-/

/-! ## A403649.P6783905715540593888

`A355286(A035952(n+2))`
-/

namespace A403649.P6783905715540593888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355286 (A035952 (n + 2)).toNat

end

end A403649.P6783905715540593888

/-!
# A403655: Number of terms in the algebraic normal form over GF(2) of the center cell of elementary cellular automaton Rule 27 after n steps, starting from independent cells.

The programs for A403655, the canonical program `A403655.P3267198064596669485` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403655 has offset 0).

The definition of A403655 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403655.P3267198064596669485

`ogf((1+4x+6x^2)/(1-3x^2+2x^4))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403655

/-- `ogf((1+4x+6x^2)/(1-3x^2+2x^4))` -/
def P3267198064596669485.Spec : Prop :=
  ∀ n, P3267198064596669485.a n = A403655 n

theorem P3267198064596669485.correct : P3267198064596669485.Spec := by
  intro n
  simp only [A403655]

end A403655

/-! ## A403655.P1769139302197472351

`gcd(4, a(n-1))+2*a(n-2)+3` with `a(0)=1, a(1)=4`
-/

namespace A403655.P1769139302197472351
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  Nat.gcd 4 (a (n - 1)) + 2 * a (n - 2) + 3

end

end A403655.P1769139302197472351

namespace A403655

/-- `gcd(4, a(n-1))+2*a(n-2)+3` -/
def P1769139302197472351.Spec : Prop :=
  ∀ n, (P1769139302197472351.a n : ℤ) = A403655 n

end A403655

/-! ## A403655.P7976947126475246252

`a(n-1)+gcd(a(n-1)-1, n%2)+2` with `a(0)=1`
-/

namespace A403655.P7976947126475246252
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.gcd ((a (n - 1) : ℤ) - 1) ((n % 2 : ℕ) : ℤ) + 2

end

end A403655.P7976947126475246252

namespace A403655

/-- `a(n-1)+gcd(a(n-1)-1, n%2)+2` -/
def P7976947126475246252.Spec : Prop :=
  ∀ n, (P7976947126475246252.a n : ℤ) = A403655 n

end A403655

/-! ## A403655.P1259098927095704208

`A185647(n+1)-1`
-/

namespace A403655.P1259098927095704208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185647 (n + 1) - 1

end

end A403655.P1259098927095704208

namespace A403655

/-- `A185647(n+1)-1` -/
def P1259098927095704208.Spec : Prop :=
  ∀ n, P1259098927095704208.a n = A403655 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1259098927095704208.correct : P1259098927095704208.Spec := by
  sequence_tactic Tactics.common_recurrence [A403655] [A403655.P1259098927095704208.a, A403655.P3267198064596669485.a] [A185647, A185647.P13761977297937491829.a] {expansion := "canonical", numerator := [1, 4, 6], denominator := [1, 0, -3, 0, 2], common := [1, 0, -3, 0, 2], part := [1, 0, -3, 0, 2], cofactor := [1], base := 4, partial_sum := 0, terms := [[[1, 2, 2, 4], [1, 0, -3, 0, 2], [1], 1, 0, []]]}

end A403655

/-! ## A403655.P11472699871445776740

`∪[A048490(n), A173033(n)]`
-/

namespace A403655.P11472699871445776740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048490 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173033 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A403655.P11472699871445776740

namespace A403655

/-- `∪[A048490(n), A173033(n)]` -/
def P11472699871445776740.Spec : Prop :=
  ∀ n, (P11472699871445776740.a n : ℤ) = A403655 n

end A403655

/-!
# A403660: Least fundamental discriminants D > 0 of real quadratic fields such that both the class number h(D) and the narrow class number h+(D) are equal to n; or 0 if no such D exists.

The programs for A403660, there is no canonical definition to state claims against.
-/

/-! ## A403660.P2826676125205807998

`A403663(A077741(n+1))`
-/

namespace A403660.P2826676125205807998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403663 (A077741 (n + 1)).toNat

end

end A403660.P2826676125205807998

/-! ## A403660.P7010930078023891246

`A403663(A062399(n+1))`
-/

namespace A403660.P7010930078023891246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403663 (A062399 (n + 1)).toNat

end

end A403660.P7010930078023891246

/-!
# A403664: Average theta series of odd unimodular lattices in dimension 12.

The programs for A403664, there is no canonical definition to state claims against.
-/

/-! ## A403664.P3240722469790164687

`∑{#}[floor(n/2), A004009(#)*A000118(n-2*#)]`
-/

namespace A403664.P3240722469790164687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A004009 k * A000118 (n - 2 * k)

end

end A403664.P3240722469790164687

/-! ## A403664.P18333921231706684124

`A022065(n)/A010684(n)`
-/

namespace A403664.P18333921231706684124
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022065 n : ℚ) / (A010684 n : ℚ)

end

end A403664.P18333921231706684124

/-!
# A403673: Number of nonisomorphic rectangular ideal extensions of order n of left zero (trivial) 3-tuple semigroups by null quotients.

The programs for A403673, there is no canonical definition to state claims against.
-/

/-! ## A403673.P15600733591883238975

`A098929(A150161(n))`
-/

namespace A403673.P15600733591883238975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098929 (A150161 n).toNat

end

end A403673.P15600733591883238975

/-! ## A403673.P9844757956967570758

`A209253(A395617(A267124(n+1))+n+1)`
-/

namespace A403673.P9844757956967570758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209253 (A395617 (A267124 (n + 1)).toNat + (n + 1 : ℤ)).toNat

end

end A403673.P9844757956967570758

/-!
# A403675: Number of nonisomorphic rectangular ideal extensions of order n of left zero (trivial) 5-tuple semigroups by null quotients.

The programs for A403675, there is no canonical definition to state claims against.
-/

/-! ## A403675.P16398843904019879524

`A191015(A028377(n))`
-/

namespace A403675.P16398843904019879524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191015 (A028377 n).toNat

end

end A403675.P16398843904019879524

/-!
# A403678: Largest k such that every set of n real numbers contains a k-element subset in which no sum of two distinct elements lies in the original set.

The programs for A403678, there is no canonical definition to state claims against.
-/

/-! ## A403678.P1454107698256035329

`A114955(round(sqrt(n)))`
-/

namespace A403678.P1454107698256035329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114955 (SequenceMachineLib.roundAway (Real.sqrt (n : ℝ))).toNat

end

end A403678.P1454107698256035329

/-! ## A403678.P4158941407572410844

`A263846(A347517(n+1)+1)`
-/

namespace A403678.P4158941407572410844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263846 (A347517 (n + 1) + 1).toNat

end

end A403678.P4158941407572410844

/-! ## A403678.P11879408313089326613

`A110591(A227368(n))`
-/

namespace A403678.P11879408313089326613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110591 (A227368 n).toNat

end

end A403678.P11879408313089326613

/-! ## A403678.P12908547371410118795

`A180447(A180447((2*n+1)²))`
-/

namespace A403678.P12908547371410118795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180447 (A180447 ((2 * n + 1) ^ 2)).toNat

end

end A403678.P12908547371410118795

/-! ## A403678.P5884557381835810029

`A084558(A375134(n))`
-/

namespace A403678.P5884557381835810029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084558 (A375134 n).toNat

end

end A403678.P5884557381835810029

/-!
# A403679: Number of n-tuples (p_1, p_2, ..., p_n) of Dyck paths of semilength n touching the x-axis at the same points.

The programs for A403679, there is no canonical definition to state claims against.
-/

/-! ## A403679.P7439650382435959111

`A402331(C(n+n+1, 2)+n)`
-/

namespace A403679.P7439650382435959111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402331 (Nat.choose (n + n + 1) 2 + n)

end

end A403679.P7439650382435959111

/-! ## A403679.P18243039678315205039

`A402331(4*∑[n])`
-/

namespace A403679.P18243039678315205039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402331 (4 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A403679.P18243039678315205039

/-!
# A403682: Numbers k such that 5^k - 4^k is squarefree.

The programs for A403682, there is no canonical definition to state claims against.
-/

/-! ## A403682.P13875153751766452234

`eq[A167156(n+2), A296213(n+1)]`
-/

namespace A403682.P13875153751766452234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167156 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296213 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403682.P13875153751766452234

/-! ## A403682.P3974838894600866551

`∩[2*n+1, A375417(2*n+1)]`
-/

namespace A403682.P3974838894600866551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375417 (2 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403682.P3974838894600866551

/-! ## A403682.P10511495167973687305

`filter[A375417(2*n+1), A000035(#)]`
-/

namespace A403682.P10511495167973687305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375417 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A403682.P10511495167973687305

/-! ## A403682.P7032389652125971517

`filter[A375417(2*n+1), A039982(#)]`
-/

namespace A403682.P7032389652125971517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375417 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A039982 (f1 j).toNat = 1) n)

end

end A403682.P7032389652125971517

/-! ## A403682.P11995205999765403214

`filter[A375417(2*n+1), A098725(#)]`
-/

namespace A403682.P11995205999765403214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375417 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A098725 (f1 j).toNat = 1) n)

end

end A403682.P11995205999765403214

/-!
# A403684: Greatest prime factor of 5^n - 4^n.

The programs for A403684, the canonical program `A403684.P3711105851466671717` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403684 has offset 2).

The definition of A403684 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403684.P3711105851466671717

`A006530(A005060(n+2))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A403684

/-- `A006530(A005060(n+2))` -/
def P3711105851466671717.Spec : Prop :=
  ∀ n, P3711105851466671717.a n = A403684 (n + 2)

theorem P3711105851466671717.correct : P3711105851466671717.Spec := by
  intro n
  simp only [A403684, Nat.add_sub_cancel]

end A403684

