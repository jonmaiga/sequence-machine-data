import SequenceMachineLib.Basic
import Seq.B000.C017
import Seq.B000.C028
import Seq.B000.C043
import Seq.B000.C044
import Seq.B001.C005
import Seq.B001.C006
import Seq.B004.C001
import Seq.B005.C003
import Seq.B006.C000
import Seq.Opaque.C003
import Seq.Opaque.C008
import Seq.Opaque.C019
import Seq.Opaque.C022

/-!
# A404005: Number of compositions of n such that every part of both the composition and its complement is either 1 or a prime.

The programs for A404005, there is no canonical definition to state claims against.
-/

/-! ## A404005.P288789831283202125

`A161205(A151409(n))`
-/

namespace A404005.P288789831283202125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161205 (A151409 n).toNat

end

end A404005.P288789831283202125

/-! ## A404005.P12173561071864303984

`A284359(A093043(n))`
-/

namespace A404005.P12173561071864303984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284359 (A093043 n).toNat

end

end A404005.P12173561071864303984

/-! ## A404005.P6161849171854596603

`A324387(A161634(n))`
-/

namespace A404005.P6161849171854596603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324387 (A161634 n).toNat

end

end A404005.P6161849171854596603

/-! ## A404005.P13396659465218984652

`A361825(A124642(n))`
-/

namespace A404005.P13396659465218984652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361825 (A124642 n).toNat

end

end A404005.P13396659465218984652

/-! ## A404005.P5203882009052827052

`A111651(A060089(n+1))`
-/

namespace A404005.P5203882009052827052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111651 (A060089 (n + 1)).toNat

end

end A404005.P5203882009052827052

/-!
# A404044: Triangle read by rows: T(n, k) is the number of permutations of n copies each of 1,2,3,4 with all adjacent differences <= 1 in absolute value and n - k occurrences of the consecutive subword 23.

The programs for A404044, the canonical program `A404044.P5332097436602330445` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A404044 has offset 0).

The definition of A404044 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A123160, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A404044.P5332097436602330445

`A123160(C(row(n)+1, 2)+col(n))²`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A404044

/-- `A123160(C(row(n)+1, 2)+col(n))²` -/
def P5332097436602330445.Spec : Prop :=
  ∀ n, P5332097436602330445.a n = A404044 n

theorem P5332097436602330445.correct : P5332097436602330445.Spec := by
  intro n
  simp only [A404044]

end A404044

/-! ## A404044.P6792796993057001057

`A123160(n)²`
-/

namespace A404044.P6792796993057001057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123160 n ^ 2

end

end A404044.P6792796993057001057

namespace A404044

/-- `A123160(n)²` -/
def P6792796993057001057.Spec : Prop :=
  ∀ n, P6792796993057001057.a n = A404044 n

end A404044

/-!
# A404076: Number of 3-dimensional plasma partitions of 2*n+7.

The programs for A404076, there is no canonical definition to state claims against.
-/

/-! ## A404076.P9091547584803696005

`A072292(A290616(n+1))`
-/

namespace A404076.P9091547584803696005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072292 (A290616 (n + 1)).toNat

end

end A404076.P9091547584803696005

