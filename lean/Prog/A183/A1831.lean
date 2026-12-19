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
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C043
import Seq.B000.C047
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B008.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A183100: a(n) is the sum of divisors d of n which are either 1 or of the form Product_{i} (p_i^e_i) where at least one e_i = 1.

The programs for A183100, the canonical program `A183100.P18299511243728987249` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183100 has offset 1).

The definition of A183100 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A183098, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A183100.P18299511243728987249

`A183098(n+1)+1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A183100

/-- `A183098(n+1)+1` -/
def P18299511243728987249.Spec : Prop :=
  ∀ n, P18299511243728987249.a n = A183100 (n + 1)

theorem P18299511243728987249.correct : P18299511243728987249.Spec := by
  intro n
  simp only [A183100, Nat.add_sub_cancel]

end A183100

/-! ## A183100.P14416266127950785818

`A000203(n+1)-A183099(n+1)`
-/

namespace A183100.P14416266127950785818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A183099 (n + 1)

end

end A183100.P14416266127950785818

namespace A183100

/-- `A000203(n+1)-A183099(n+1)` -/
def P14416266127950785818.Spec : Prop :=
  ∀ n, P14416266127950785818.a n = A183100 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14416266127950785818.correct : P14416266127950785818.Spec := by
  intro n
  simp only [A183100, Nat.add_sub_cancel, A183100.P14416266127950785818.a, A183100.P18299511243728987249.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A183098, A183098.P9579120176052522226.a, A183099, A183099.P16071666692602553090.a, A183097, A183097.P1372186591988101476.f1, A183097.P1372186591988101476.a, A112526, A112526.P14971334434262120700.f1, A112526.P14971334434262120700.a, A005361, A005361.P7238185687981551187.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A183100

/-! ## A183100.P12936544440123017472

`∑{d}[1+n, lcm(#, A080367(#))]+1`
-/

namespace A183100.P12936544440123017472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Int.lcm (d : ℤ) (A080367 d) + 1

end

end A183100.P12936544440123017472

namespace A183100

/-- `∑{d}[1+n, lcm(#, A080367(#))]+1` -/
def P12936544440123017472.Spec : Prop :=
  ∀ n, (P12936544440123017472.a n : ℤ) = A183100 (n + 1)

end A183100

/-! ## A183100.P6089125655973568341

`A088580(n+1)-A183097(n+1)`
-/

namespace A183100.P6089125655973568341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - A183097 (n + 1)

end

end A183100.P6089125655973568341

namespace A183100

/-- `A088580(n+1)-A183097(n+1)` -/
def P6089125655973568341.Spec : Prop :=
  ∀ n, P6089125655973568341.a n = A183100 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6089125655973568341.correct : P6089125655973568341.Spec := by
  intro n
  simp only [A183100, Nat.add_sub_cancel, A183100.P6089125655973568341.a, A183100.P18299511243728987249.a, A088580, A088580.P3089093194242277422.a, A183097, A183097.P1372186591988101476.f1, A183097.P1372186591988101476.a, A183098, A183098.P9579120176052522226.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A112526, A112526.P14971334434262120700.f1, A112526.P14971334434262120700.a, A005361, A005361.P7238185687981551187.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A000005, A000005.P16091521709108585461.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A183100

/-! ## A183100.P4058592478809833151

`∑[A340793(n+1)]-A183099(n+1)`
-/

namespace A183100.P4058592478809833151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340793 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A183099 (n + 1)

end

end A183100.P4058592478809833151

namespace A183100

/-- `∑[A340793(n+1)]-A183099(n+1)` -/
def P4058592478809833151.Spec : Prop :=
  ∀ n, P4058592478809833151.a n = A183100 (n + 1)

end A183100

/-! ## A183100.P9560453002422957769

`A000203(n+1)+1-A183097(n+1)`
-/

namespace A183100.P9560453002422957769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (1 - A183097 (n + 1))

end

end A183100.P9560453002422957769

namespace A183100

/-- `A000203(n+1)+1-A183097(n+1)` -/
def P9560453002422957769.Spec : Prop :=
  ∀ n, P9560453002422957769.a n = A183100 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9560453002422957769.correct : P9560453002422957769.Spec := by
  intro n
  simp only [A183100, Nat.add_sub_cancel, A183100.P9560453002422957769.a, A183100.P18299511243728987249.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A183097, A183097.P1372186591988101476.f1, A183097.P1372186591988101476.a, A183098, A183098.P9579120176052522226.a, A112526, A112526.P14971334434262120700.f1, A112526.P14971334434262120700.a, A005361, A005361.P7238185687981551187.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A000005, A000005.P16091521709108585461.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A183100

/-! ## A183100.P12417551465882919025

`A155085(n+1)-(A183097(n+1)+n)`
-/

namespace A183100.P12417551465882919025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155085 (n + 1) - (A183097 (n + 1) + (n : ℤ))

end

end A183100.P12417551465882919025

namespace A183100

/-- `A155085(n+1)-(A183097(n+1)+n)` -/
def P12417551465882919025.Spec : Prop :=
  ∀ n, P12417551465882919025.a n = A183100 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12417551465882919025.correct : P12417551465882919025.Spec := by
  intro n
  simp only [A183100, Nat.add_sub_cancel, A183100.P12417551465882919025.a, A183100.P18299511243728987249.a, A155085, A155085.P2440965829929837208.a, A183097, A183097.P1372186591988101476.f1, A183097.P1372186591988101476.a, A183098, A183098.P9579120176052522226.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A112526, A112526.P14971334434262120700.f1, A112526.P14971334434262120700.a, A005361, A005361.P7238185687981551187.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A000005, A000005.P16091521709108585461.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A183100

/-! ## A183100.P13995441292446881599

`A091051(n+1)+A183101(n+1)-A183099(n+1)`
-/

namespace A183100.P13995441292446881599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091051 (n + 1) + (A183101 (n + 1) - A183099 (n + 1))

end

end A183100.P13995441292446881599

namespace A183100

/-- `A091051(n+1)+A183101(n+1)-A183099(n+1)` -/
def P13995441292446881599.Spec : Prop :=
  ∀ n, P13995441292446881599.a n = A183100 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13995441292446881599.correct : P13995441292446881599.Spec := by
  intro n
  simp only [A183100, Nat.add_sub_cancel, A183100.P13995441292446881599.a, A183100.P18299511243728987249.a, A091051, A091051.P7222712780563793315.f1, A091051.P7222712780563793315.a, A183098, A183098.P9579120176052522226.a, A183099, A183099.P16071666692602553090.a, A183101, A183101.P16697134400805324664.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A075802, A075802.P15418155707765850726.a, A183097, A183097.P1372186591988101476.f1, A183097.P1372186591988101476.a, A069623, A069623.P8726476016285291526.f3, A069623.P8726476016285291526.f4, A069623.P8726476016285291526.f2, A069623.P8726476016285291526.f1, A069623.P8726476016285291526.a, A076411, A076411.P17634982879801196163.f2, A076411.P17634982879801196163.f1, A076411.P17634982879801196163.a, A112526, A112526.P14971334434262120700.f1, A112526.P14971334434262120700.a, A005361, A005361.P7238185687981551187.a, A007916, A007916.P1021710988916154839.f1, A007916.P1021710988916154839.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A295931, A295931.P15567185849400187992.f1, A295931.P15567185849400187992.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A183100

/-!
# A183101: a(n) = sum of divisors of n that are not perfect powers.

The programs for A183101, the canonical program `A183101.P16697134400805324664` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183101 has offset 1).

The definition of A183101 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A091051, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A183101.P16697134400805324664

`A000203(n+1)-A091051(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A183101

/-- `A000203(n+1)-A091051(n+1)` -/
def P16697134400805324664.Spec : Prop :=
  ∀ n, P16697134400805324664.a n = A183101 (n + 1)

theorem P16697134400805324664.correct : P16697134400805324664.Spec := by
  intro n
  simp only [A183101, Nat.add_sub_cancel]

end A183101

/-! ## A183101.P15420687202051647991

`∑{d}[n+1, #%A175781(#)²]`
-/

namespace A183101.P15420687202051647991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Int.tmod (d : ℤ) (A175781 d ^ 2)

end

end A183101.P15420687202051647991

namespace A183101

/-- `∑{d}[n+1, #%A175781(#)²]` -/
def P15420687202051647991.Spec : Prop :=
  ∀ n, P15420687202051647991.a n = A183101 (n + 1)

end A183101

/-! ## A183101.P4165900739336519004

`∑{d}[n+1, #*A132350(#)]-1`
-/

namespace A183101.P4165900739336519004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A132350 d - 1

end

end A183101.P4165900739336519004

namespace A183101

/-- `∑{d}[n+1, #*A132350(#)]-1` -/
def P4165900739336519004.Spec : Prop :=
  ∀ n, P4165900739336519004.a n = A183101 (n + 1)

end A183101

/-! ## A183101.P7378484968606288857

`Δ[A160664(n)]-A091051(n+1)`
-/

namespace A183101.P7378484968606288857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A091051 (n + 1)

end

end A183101.P7378484968606288857

namespace A183101

/-- `Δ[A160664(n)]-A091051(n+1)` -/
def P7378484968606288857.Spec : Prop :=
  ∀ n, P7378484968606288857.a n = A183101 (n + 1)

end A183101

/-! ## A183101.P5584496774535014119

`A245092(Δ[n²])-A091051(n+1)`
-/

namespace A183101.P5584496774535014119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - A091051 (n + 1)

end

end A183101.P5584496774535014119

namespace A183101

/-- `A245092(Δ[n²])-A091051(n+1)` -/
def P5584496774535014119.Spec : Prop :=
  ∀ n, P5584496774535014119.a n = A183101 (n + 1)

end A183101

/-! ## A183101.P3280543978873759673

`A088580(n+1)-(A091051(n+1)+1)`
-/

namespace A183101.P3280543978873759673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - (A091051 (n + 1) + 1)

end

end A183101.P3280543978873759673

namespace A183101

/-- `A088580(n+1)-(A091051(n+1)+1)` -/
def P3280543978873759673.Spec : Prop :=
  ∀ n, P3280543978873759673.a n = A183101 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3280543978873759673.correct : P3280543978873759673.Spec := by
  intro n
  simp only [A183101, Nat.add_sub_cancel, A183101.P3280543978873759673.a, A183101.P16697134400805324664.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A088580, A088580.P3089093194242277422.a, A091051, A091051.P7222712780563793315.f1, A091051.P7222712780563793315.a, A075802, A075802.P15418155707765850726.a, A069623, A069623.P8726476016285291526.f3, A069623.P8726476016285291526.f4, A069623.P8726476016285291526.f2, A069623.P8726476016285291526.f1, A069623.P8726476016285291526.a, A076411, A076411.P17634982879801196163.f2, A076411.P17634982879801196163.f1, A076411.P17634982879801196163.a, A007916, A007916.P1021710988916154839.f1, A007916.P1021710988916154839.a, A295931, A295931.P15567185849400187992.f1, A295931.P15567185849400187992.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A183101

/-! ## A183101.P16096205208489177624

`A183097(n+1)+A183098(n+1)-A091051(n+1)`
-/

namespace A183101.P16096205208489177624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183097 (n + 1) + (A183098 (n + 1) - A091051 (n + 1))

end

end A183101.P16096205208489177624

namespace A183101

/-- `A183097(n+1)+A183098(n+1)-A091051(n+1)` -/
def P16096205208489177624.Spec : Prop :=
  ∀ n, P16096205208489177624.a n = A183101 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16096205208489177624.correct : P16096205208489177624.Spec := by
  intro n
  simp only [A183101, Nat.add_sub_cancel, A183101.P16096205208489177624.a, A183101.P16697134400805324664.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A091051, A091051.P7222712780563793315.f1, A091051.P7222712780563793315.a, A183097, A183097.P1372186591988101476.f1, A183097.P1372186591988101476.a, A183098, A183098.P9579120176052522226.a, A075802, A075802.P15418155707765850726.a, A112526, A112526.P14971334434262120700.f1, A112526.P14971334434262120700.a, A005361, A005361.P7238185687981551187.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A069623, A069623.P8726476016285291526.f3, A069623.P8726476016285291526.f4, A069623.P8726476016285291526.f2, A069623.P8726476016285291526.f1, A069623.P8726476016285291526.a, A076411, A076411.P17634982879801196163.f2, A076411.P17634982879801196163.f1, A076411.P17634982879801196163.a, A000005, A000005.P16091521709108585461.a, A007916, A007916.P1021710988916154839.f1, A007916.P1021710988916154839.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A295931, A295931.P15567185849400187992.f1, A295931.P15567185849400187992.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A183101

/-! ## A183101.P13579480349527240442

`A183099(n+1)+A183100(n+1)-A091051(n+1)`
-/

namespace A183101.P13579480349527240442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183099 (n + 1) + (A183100 (n + 1) - A091051 (n + 1))

end

end A183101.P13579480349527240442

namespace A183101

/-- `A183099(n+1)+A183100(n+1)-A091051(n+1)` -/
def P13579480349527240442.Spec : Prop :=
  ∀ n, P13579480349527240442.a n = A183101 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13579480349527240442.correct : P13579480349527240442.Spec := by
  intro n
  simp only [A183101, Nat.add_sub_cancel, A183101.P13579480349527240442.a, A183101.P16697134400805324664.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A091051, A091051.P7222712780563793315.f1, A091051.P7222712780563793315.a, A183099, A183099.P16071666692602553090.a, A183100, A183100.P18299511243728987249.a, A075802, A075802.P15418155707765850726.a, A183097, A183097.P1372186591988101476.f1, A183097.P1372186591988101476.a, A183098, A183098.P9579120176052522226.a, A069623, A069623.P8726476016285291526.f3, A069623.P8726476016285291526.f4, A069623.P8726476016285291526.f2, A069623.P8726476016285291526.f1, A069623.P8726476016285291526.a, A076411, A076411.P17634982879801196163.f2, A076411.P17634982879801196163.f1, A076411.P17634982879801196163.a, A112526, A112526.P14971334434262120700.f1, A112526.P14971334434262120700.a, A005361, A005361.P7238185687981551187.a, A007916, A007916.P1021710988916154839.f1, A007916.P1021710988916154839.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A295931, A295931.P15567185849400187992.f1, A295931.P15567185849400187992.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A183101

/-!
# A183102: a(n) = product of powerful divisors d of n.

The programs for A183102, the canonical program `A183102.P5997989869354397297` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183102 has offset 1).

The definition of A183102 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183102.P2315571443159527043

`A007955(n+1)/A183103(n+1)`
-/

namespace A183102.P2315571443159527043
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) : ℚ) / (A183103 (n + 1) : ℚ)

end

end A183102.P2315571443159527043

namespace A183102

/-- `A007955(n+1)/A183103(n+1)` -/
def P2315571443159527043.Spec : Prop :=
  ∀ n, P2315571443159527043.a n = (A183102 (n + 1) : ℚ)

end A183102

/-! ## A183102.P10431140043204036074

`∏{d}[(n+1)/∏{p}[n+1, #], A064549(#)]`
-/

namespace A183102.P10431140043204036074
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, A064549 d

end

end A183102.P10431140043204036074

namespace A183102

/-- `∏{d}[(n+1)/∏{p}[n+1, #], A064549(#)]` -/
def P10431140043204036074.Spec : Prop :=
  ∀ n, P10431140043204036074.a n = A183102 (n + 1)

end A183102

/-! ## A183102.P7986360848002662263

`∏{d}[A003557(1+n), A064549(#)]`
-/

namespace A183102.P7986360848002662263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A064549 d

end

end A183102.P7986360848002662263

namespace A183102

/-- `∏{d}[A003557(1+n), A064549(#)]` -/
def P7986360848002662263.Spec : Prop :=
  ∀ n, P7986360848002662263.a n = A183102 (n + 1)

end A183102

/-! ## A183102.P226862916404900200

`∏{d}[∑{d}[1+n, A300717(#)], A064549(#)]`
-/

namespace A183102.P226862916404900200
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A300717 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A064549 d

end

end A183102.P226862916404900200

namespace A183102

/-- `∏{d}[∑{d}[1+n, A300717(#)], A064549(#)]` -/
def P226862916404900200.Spec : Prop :=
  ∀ n, P226862916404900200.a n = A183102 (n + 1)

end A183102

/-! ## A183102.P8528182086925692593

`∏{d}[1-A010848(n+1)+n, A064549(#)]`
-/

namespace A183102.P8528182086925692593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A010848 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A064549 d

end

end A183102.P8528182086925692593

namespace A183102

/-- `∏{d}[1-A010848(n+1)+n, A064549(#)]` -/
def P8528182086925692593.Spec : Prop :=
  ∀ n, P8528182086925692593.a n = A183102 (n + 1)

end A183102

/-! ## A183102.P10558031196099765979

`∏{d}[A102631(n+1)/(n+1), A064549(#)]`
-/

namespace A183102.P10558031196099765979
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102631 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, A064549 d

end

end A183102.P10558031196099765979

namespace A183102

/-- `∏{d}[A102631(n+1)/(n+1), A064549(#)]` -/
def P10558031196099765979.Spec : Prop :=
  ∀ n, P10558031196099765979.a n = A183102 (n + 1)

end A183102

/-! ## A183102.P496592208385194372

`∏{d}[(n+1)/A007947(n+1), #*A007947(#)]`
-/

namespace A183102.P496592208385194372
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A007947 (n + 1) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, (d : ℤ) * A007947 d

end

end A183102.P496592208385194372

namespace A183102

/-- `∏{d}[(n+1)/A007947(n+1), #*A007947(#)]` -/
def P496592208385194372.Spec : Prop :=
  ∀ n, P496592208385194372.a n = A183102 (n + 1)

end A183102

/-! ## A183102.P5997989869354397297

`∏{d}[A003557(n+1), A003557(n+1)/A003557(#)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A183102

/-- `∏{d}[A003557(n+1), A003557(n+1)/A003557(#)]` -/
def P5997989869354397297.Spec : Prop :=
  ∀ n, P5997989869354397297.a n = (A183102 (n + 1) : ℚ)

end A183102

/-! ## A183102.P4200434629511534983

`A056925(n+1)*A056926(n+1)/A183103(n+1)`
-/

namespace A183102.P4200434629511534983
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056925 (n + 1) * A056926 (n + 1) : ℚ) / (A183103 (n + 1) : ℚ)

end

end A183102.P4200434629511534983

namespace A183102

/-- `A056925(n+1)*A056926(n+1)/A183103(n+1)` -/
def P4200434629511534983.Spec : Prop :=
  ∀ n, P4200434629511534983.a n = (A183102 (n + 1) : ℚ)

end A183102

/-!
# A183103: a(n) = product of non-powerful divisors d of n.

The programs for A183103, the canonical program `A183103.P15947555032237724278` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183103 has offset 1).

The definition of A183103 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A183102, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A183103.P15947555032237724278

`A007955(n+1)/A183102(n+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A183103

/-- `A007955(n+1)/A183102(n+1)` -/
def P15947555032237724278.Spec : Prop :=
  ∀ n, P15947555032237724278.a n = (A183103 (n + 1) : ℚ)

end A183103

/-! ## A183103.P18172230113158970771

`(n+1)/A183102(n+1)*A007956(n+1)`
-/

namespace A183103.P18172230113158970771
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A183102 (n + 1) : ℚ) * (A007956 (n + 1) : ℚ)

end

end A183103.P18172230113158970771

namespace A183103

/-- `(n+1)/A183102(n+1)*A007956(n+1)` -/
def P18172230113158970771.Spec : Prop :=
  ∀ n, P18172230113158970771.a n = (A183103 (n + 1) : ℚ)

end A183103

/-! ## A183103.P7082521672595317275

`A179937(n+1)/A183102(n+1)*A184392(n+1)`
-/

namespace A183103.P7082521672595317275
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179937 (n + 1) : ℚ) / (A183102 (n + 1) : ℚ) * (A184392 (n + 1) : ℚ)

end

end A183103.P7082521672595317275

namespace A183103

/-- `A179937(n+1)/A183102(n+1)*A184392(n+1)` -/
def P7082521672595317275.Spec : Prop :=
  ∀ n, P7082521672595317275.a n = (A183103 (n + 1) : ℚ)

end A183103

/-! ## A183103.P14700886176363232503

`A183091(n+1)*A183092(n+1)/A183102(n+1)`
-/

namespace A183103.P14700886176363232503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183091 (n + 1) * A183092 (n + 1) : ℚ) / (A183102 (n + 1) : ℚ)

end

end A183103.P14700886176363232503

namespace A183103

/-- `A183091(n+1)*A183092(n+1)/A183102(n+1)` -/
def P14700886176363232503.Spec : Prop :=
  ∀ n, P14700886176363232503.a n = (A183103 (n + 1) : ℚ)

end A183103

/-! ## A183103.P16348342741955975045

`A183104(n+1)/A183102(n+1)*A183105(n+1)`
-/

namespace A183103.P16348342741955975045
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183104 (n + 1) : ℚ) / (A183102 (n + 1) : ℚ) * (A183105 (n + 1) : ℚ)

end

end A183103.P16348342741955975045

namespace A183103

/-- `A183104(n+1)/A183102(n+1)*A183105(n+1)` -/
def P16348342741955975045.Spec : Prop :=
  ∀ n, P16348342741955975045.a n = (A183103 (n + 1) : ℚ)

end A183103

/-! ## A183103.P14495905731048183756

`sqrt(A062758(n+1))/A183102(n+1)`
-/

namespace A183103.P14495905731048183756
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A062758 (n + 1) : ℝ) / (A183102 (n + 1) : ℝ)

end

end A183103.P14495905731048183756

namespace A183103

/-- `sqrt(A062758(n+1))/A183102(n+1)` -/
def P14495905731048183756.Spec : Prop :=
  ∀ n, P14495905731048183756.a n = (A183103 (n + 1) : ℝ)

end A183103

/-! ## A183103.P17023393753933254479

`A183105(A064505(n+1))`
-/

namespace A183103.P17023393753933254479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183105 (A064505 (n + 1)).toNat

end

end A183103.P17023393753933254479

namespace A183103

/-- `A183105(A064505(n+1))` -/
def P17023393753933254479.Spec : Prop :=
  ∀ n, P17023393753933254479.a n = A183103 (n + 1)

end A183103

/-!
# A183104: a(n) = product of divisors of n that are perfect powers.

The programs for A183104, there is no canonical definition to state claims against.
-/

/-! ## A183104.P6913521824234318169

`A007955(n+1)/A183105(n+1)`
-/

namespace A183104.P6913521824234318169
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) : ℚ) / (A183105 (n + 1) : ℚ)

end

end A183104.P6913521824234318169

/-! ## A183104.P17547235706828968527

`∏{d}[n+1, gcd(#, A316789(#)%2)]`
-/

namespace A183104.P17547235706828968527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), Int.gcd (d : ℤ) (Int.tmod (A316789 d) 2)

end

end A183104.P17547235706828968527

/-! ## A183104.P10138518307023074076

`(n+1)/A183105(n+1)*A007956(n+1)`
-/

namespace A183104.P10138518307023074076
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A183105 (n + 1) : ℚ) * (A007956 (n + 1) : ℚ)

end

end A183104.P10138518307023074076

/-! ## A183104.P2573070324911200299

`A183091(n+1)*A183092(n+1)/A183105(n+1)`
-/

namespace A183104.P2573070324911200299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183091 (n + 1) * A183092 (n + 1) : ℚ) / (A183105 (n + 1) : ℚ)

end

end A183104.P2573070324911200299

/-! ## A183104.P11784389471619862759

`A183102(n+1)/A183105(n+1)*A183103(n+1)`
-/

namespace A183104.P11784389471619862759
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183102 (n + 1) : ℚ) / (A183105 (n + 1) : ℚ) * (A183103 (n + 1) : ℚ)

end

end A183104.P11784389471619862759

/-! ## A183104.P8141317154043900615

`sqrt(A062758(n+1))/A183105(n+1)`
-/

namespace A183104.P8141317154043900615
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A062758 (n + 1) : ℝ) / (A183105 (n + 1) : ℝ)

end

end A183104.P8141317154043900615

/-! ## A183104.P12133866396376137064

`A240694(A006218(n+1))/A183105(n+1)`
-/

namespace A183104.P12133866396376137064
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A240694 (A006218 (n + 1)).toNat : ℚ) / (A183105 (n + 1) : ℚ)

end

end A183104.P12133866396376137064

/-!
# A183105: a(n) = product of divisors of n that are not perfect powers.

The programs for A183105, there is no canonical definition to state claims against.
-/

/-! ## A183105.P7702340515066706049

`A007955(n+1)/A183104(n+1)`
-/

namespace A183105.P7702340515066706049
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) : ℚ) / (A183104 (n + 1) : ℚ)

end

end A183105.P7702340515066706049

/-! ## A183105.P8348457755030883733

`(n+1)/A183104(n+1)*A007956(n+1)`
-/

namespace A183105.P8348457755030883733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A183104 (n + 1) : ℚ) * (A007956 (n + 1) : ℚ)

end

end A183105.P8348457755030883733

/-! ## A183105.P9593872132914288285

`sqrt(n+1)^Δ[A006218(n)]/A183104(n+1)`
-/

namespace A183105.P9593872132914288285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ) ^ (f1 (n + 1) - f1 n : ℤ) / (A183104 (n + 1) : ℝ)

end

end A183105.P9593872132914288285

/-! ## A183105.P10364606297608136748

`(n+1)^(A000005(n+1)/2)/A183104(n+1)`
-/

namespace A183105.P10364606297608136748
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ ((A000005 (n + 1) : ℚ) / 2 : ℝ) / (A183104 (n + 1) : ℝ)

end

end A183105.P10364606297608136748

/-! ## A183105.P11099626897918163733

`A007947(n+1)*A087652(n+1)/A183104(n+1)`
-/

namespace A183105.P11099626897918163733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007947 (n + 1) * A087652 (n + 1) : ℚ) / (A183104 (n + 1) : ℚ)

end

end A183105.P11099626897918163733

/-! ## A183105.P10507961947487726656

`A061537(n+1)*A061538(n+1)/A183104(n+1)`
-/

namespace A183105.P10507961947487726656
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061537 (n + 1) * A061538 (n + 1) : ℚ) / (A183104 (n + 1) : ℚ)

end

end A183105.P10507961947487726656

/-! ## A183105.P2940389527100941365

`A179937(n+1)/A183104(n+1)*A184392(n+1)`
-/

namespace A183105.P2940389527100941365
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179937 (n + 1) : ℚ) / (A183104 (n + 1) : ℚ) * (A184392 (n + 1) : ℚ)

end

end A183105.P2940389527100941365

/-! ## A183105.P6227516456230387335

`A183091(n+1)*A183092(n+1)/A183104(n+1)`
-/

namespace A183105.P6227516456230387335
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183091 (n + 1) * A183092 (n + 1) : ℚ) / (A183104 (n + 1) : ℚ)

end

end A183105.P6227516456230387335

/-! ## A183105.P11395248162033488969

`A183102(n+1)*A183103(n+1)/A183104(n+1)`
-/

namespace A183105.P11395248162033488969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183102 (n + 1) * A183103 (n + 1) : ℚ) / (A183104 (n + 1) : ℚ)

end

end A183105.P11395248162033488969

/-! ## A183105.P14176111324837775570

`A291186(n+1)/A183104(n+1)*A306671(n+1)`
-/

namespace A183105.P14176111324837775570
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A291186 (n + 1) : ℚ) / (A183104 (n + 1) : ℚ) * (A306671 (n + 1) : ℚ)

end

end A183105.P14176111324837775570

/-! ## A183105.P7189360580674863624

`sqrt(A062758(n+1))/A183104(n+1)`
-/

namespace A183105.P7189360580674863624
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A062758 (n + 1) : ℝ) / (A183104 (n + 1) : ℝ)

end

end A183105.P7189360580674863624

/-! ## A183105.P4940799722606723424

`A240694(A006218(n+1))/A183104(n+1)`
-/

namespace A183105.P4940799722606723424
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A240694 (A006218 (n + 1)).toNat : ℚ) / (A183104 (n + 1) : ℚ)

end

end A183105.P4940799722606723424

/-!
# A183106: Numbers k such that sum of palindromic divisors of k (A088000(k)) is palindromic.

The programs for A183106, there is no canonical definition to state claims against.
-/

/-! ## A183106.P6290257607105426109

`lt[0, A136522(A088000(1+n))]+1`
-/

namespace A183106.P6290257607105426109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136522 (A088000 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A183106.P6290257607105426109

/-! ## A183106.P8558705129434485090

`eq[1, A136522(A088000(n+1))]+1`
-/

namespace A183106.P8558705129434485090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136522 (A088000 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A183106.P8558705129434485090

/-!
# A183107: Sum of palindromic divisors of numbers k such that the sum of the palindromic divisors of k is palindromic.

The programs for A183107, there is no canonical definition to state claims against.
-/

/-! ## A183107.P8657250591677601153

`A088000(A183106(n+1))`
-/

namespace A183107.P8657250591677601153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088000 (A183106 (n + 1)).toNat

end

end A183107.P8657250591677601153

/-! ## A183107.P7963658973149934169

`filter[A088000(1+n), A136522(#)]`
-/

namespace A183107.P7963658973149934169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088000 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A183107.P7963658973149934169

/-! ## A183107.P2986455665875686486

`filter[A088000(1+n), A202022(#)]`
-/

namespace A183107.P2986455665875686486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088000 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202022 (f1 j).toNat = 1) n)

end

end A183107.P2986455665875686486

/-!
# A183108: Numbers m such that sum of divisors of m and sum of palindromic divisors of m are both palindromic.

The programs for A183108, there is no canonical definition to state claims against.
-/

/-! ## A183108.P14231568864297432293

`∩[A028980(n+1), A334273(n+1)]`
-/

namespace A183108.P14231568864297432293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028980 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334273 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A183108.P14231568864297432293

/-! ## A183108.P2704969964883256736

`∩[A028980(n+1), A107062(n)]`
-/

namespace A183108.P2704969964883256736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028980 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107062 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A183108.P2704969964883256736

/-! ## A183108.P3106236525387988294

`∩[A028980(n+1), A325266(n+1)]`
-/

namespace A183108.P3106236525387988294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028980 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325266 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A183108.P3106236525387988294

/-! ## A183108.P18062709033484914023

`∩[A028980(n+1), A374744(n+1)]`
-/

namespace A183108.P18062709033484914023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028980 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A183108.P18062709033484914023

/-!
# A183109: Triangle read by rows: T(n,m) = number of n X m binary matrices with no zero rows or columns (n >= 1, 1 <= m <= n).

The programs for A183109, there is no canonical definition to state claims against.
-/

/-! ## A183109.P17957807387429119709

`A218695(A245300(n)+1)`
-/

namespace A183109.P17957807387429119709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218695 (A245300 n + 1).toNat

end

end A183109.P17957807387429119709

/-! ## A183109.P6561117680593844145

`A081580(∏{e}[10^n, #])`
-/

namespace A183109.P6561117680593844145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081580 (∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A183109.P6561117680593844145

/-!
# A183110: Period-length of the ultimate periodic behavior of the orbit of a list [1,1,1,...,1] of n 1's under the mapping defined in the comments.

The programs for A183110, the canonical program `A183110.P7542839997305071354` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183110 has offset 1).

The definition of A183110 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183110.P7542839997305071354

`C(∑[abs(T(n-1,k))], T(n-1,k))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183110

/-- `C(∑[abs(T(n-1,k))], T(n-1,k))` -/
def P7542839997305071354.Spec : Prop :=
  ∀ n, (P7542839997305071354.a n : ℤ) = A183110 (n + 1)

theorem P7542839997305071354.correct : P7542839997305071354.Spec := by
  intro n
  simp only [A183110, Nat.add_sub_cancel]

end A183110

/-! ## A183110.P15831466868229873348

`C(∑[T(n-1,k)²], T(n-1,k))` with `a(0)=1`
-/

namespace A183110.P15831466868229873348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp f1 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) (SequenceMachineLib.triUp a n)

end

end A183110.P15831466868229873348

namespace A183110

/-- `C(∑[T(n-1,k)²], T(n-1,k))` -/
def P15831466868229873348.Spec : Prop :=
  ∀ n, (P15831466868229873348.a n : ℤ) = A183110 (n + 1)

end A183110

/-! ## A183110.P6785592695590661183

`C(∑[sqrt(T(n-1,k))], T(n-1,k))` with `a(0)=1`
-/

namespace A183110.P6785592695590661183
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1] fun n f1 =>
  Real.sqrt (SequenceMachineLib.triUp f1 n)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat (SequenceMachineLib.triUp a n)

end

end A183110.P6785592695590661183

namespace A183110

/-- `C(∑[sqrt(T(n-1,k))], T(n-1,k))` -/
def P6785592695590661183.Spec : Prop :=
  ∀ n, (P6785592695590661183.a n : ℤ) = A183110 (n + 1)

end A183110

/-! ## A183110.P14064826210778542622

`C(∑[ceil(T(n-1,k))], T(n-1,k))` with `a(0)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A183110.P14064826210778542622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) (SequenceMachineLib.triUp a n)

end

end A183110.P14064826210778542622

namespace A183110

/-- `C(∑[ceil(T(n-1,k))], T(n-1,k))` -/
def P14064826210778542622.Spec : Prop :=
  ∀ n, (P14064826210778542622.a n : ℤ) = A183110 (n + 1)

/-- Found by the tactic `unfold`. -/
theorem P14064826210778542622.correct : P14064826210778542622.Spec := by
  intro n
  simp only [A183110, Nat.add_sub_cancel, A183110.P14064826210778542622.f1, A183110.P14064826210778542622.a, A183110.P7542839997305071354.f1, A183110.P7542839997305071354.a, SequenceMachineLib.memo_apply]

end A183110

/-! ## A183110.P8105519994998602885

`C(∑[char[∑[n]]], T(n-1,k))` with `a(0)=1`
-/

namespace A183110.P8105519994998602885
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) (SequenceMachineLib.triUp a n)

end

end A183110.P8105519994998602885

namespace A183110

/-- `C(∑[char[∑[n]]], T(n-1,k))` -/
def P8105519994998602885.Spec : Prop :=
  ∀ n, (P8105519994998602885.a n : ℤ) = A183110 (n + 1)

end A183110

/-! ## A183110.P2179358882265212687

`lcm(row(n), T(n-1,k))+1` with `a(0)=1`
-/

namespace A183110.P2179358882265212687
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm (SequenceMachineLib.triRow n) (SequenceMachineLib.triUp a n) + 1

end

end A183110.P2179358882265212687

namespace A183110

/-- `lcm(row(n), T(n-1,k))+1` -/
def P2179358882265212687.Spec : Prop :=
  ∀ n, (P2179358882265212687.a n : ℤ) = A183110 (n + 1)

end A183110

/-! ## A183110.P462591903432830516

`Δ[col(n)+∑[row(n)]]`
-/

namespace A183110.P462591903432830516
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A183110.P462591903432830516

namespace A183110

/-- `Δ[col(n)+∑[row(n)]]` -/
def P462591903432830516.Spec : Prop :=
  ∀ n, P462591903432830516.a n = A183110 (n + 1)

end A183110

/-! ## A183110.P7024332042671650891

`C(row(n)+1, abs(T(n-1,k)))` with `a(0)=1`
-/

namespace A183110.P7024332042671650891
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (SequenceMachineLib.triRow n + 1) (SequenceMachineLib.triUp a n)

end

end A183110.P7024332042671650891

namespace A183110

/-- `C(row(n)+1, abs(T(n-1,k)))` -/
def P7024332042671650891.Spec : Prop :=
  ∀ n, (P7024332042671650891.a n : ℤ) = A183110 (n + 1)

end A183110

/-! ## A183110.P10744495274083340912

`C(row(n)+1, ceil(T(n-1,k)))` with `a(0)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A183110.P10744495274083340912
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (SequenceMachineLib.triRow n + 1) (SequenceMachineLib.triUp a n)

end

end A183110.P10744495274083340912

namespace A183110

/-- `C(row(n)+1, ceil(T(n-1,k)))` -/
def P10744495274083340912.Spec : Prop :=
  ∀ n, (P10744495274083340912.a n : ℤ) = A183110 (n + 1)

end A183110

/-! ## A183110.P2972456609158068764

`row(1+n)+Δ[col(n)]`
-/

namespace A183110.P2972456609158068764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow (1 + n) : ℤ) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A183110.P2972456609158068764

namespace A183110

/-- `row(1+n)+Δ[col(n)]` -/
def P2972456609158068764.Spec : Prop :=
  ∀ n, P2972456609158068764.a n = A183110 (n + 1)

end A183110

/-! ## A183110.P15417971340019292311

`gcd(row(n)+1, Δ[row(n)])`
-/

namespace A183110.P15417971340019292311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.triRow n + 1 : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A183110.P15417971340019292311

namespace A183110

/-- `gcd(row(n)+1, Δ[row(n)])` -/
def P15417971340019292311.Spec : Prop :=
  ∀ n, (P15417971340019292311.a n : ℤ) = A183110 (n + 1)

end A183110

/-! ## A183110.P2790064163092492226

`T(n-1,k)+(T(n-1,k-1)-T(n-1,k))*T(n-2,k-1)+1` with `a(0)=1`
-/

namespace A183110.P2790064163092492226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n) * SequenceMachineLib.triUp2Left a n + 1

end

end A183110.P2790064163092492226

namespace A183110

/-- `T(n-1,k)+(T(n-1,k-1)-T(n-1,k))*T(n-2,k-1)+1` -/
def P2790064163092492226.Spec : Prop :=
  ∀ n, P2790064163092492226.a n = A183110 (n + 1)

end A183110

/-! ## A183110.P5133356186180894882

`(row(n)+1-T(n-1,k))*T(n-1,k)+1` with `a(0)=1`
-/

namespace A183110.P5133356186180894882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((SequenceMachineLib.triRow n + 1 : ℤ) - SequenceMachineLib.triUp a n) * SequenceMachineLib.triUp a n + 1

end

end A183110.P5133356186180894882

namespace A183110

/-- `(row(n)+1-T(n-1,k))*T(n-1,k)+1` -/
def P5133356186180894882.Spec : Prop :=
  ∀ n, P5133356186180894882.a n = A183110 (n + 1)

end A183110

/-! ## A183110.P222405499364934120

`(1-C(col(n), row(n)))*row(n)+1`
-/

namespace A183110.P222405499364934120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (Nat.choose (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n) : ℤ)) * (SequenceMachineLib.triRow n : ℤ) + 1

end

end A183110.P222405499364934120

namespace A183110

/-- `(1-C(col(n), row(n)))*row(n)+1` -/
def P222405499364934120.Spec : Prop :=
  ∀ n, P222405499364934120.a n = A183110 (n + 1)

end A183110

/-! ## A183110.P9939613046646449129

`1-(C(col(n), row(n))-1)*row(n)`
-/

namespace A183110.P9939613046646449129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((Nat.choose (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n) : ℤ) - 1) * (SequenceMachineLib.triRow n : ℤ)

end

end A183110.P9939613046646449129

namespace A183110

/-- `1-(C(col(n), row(n))-1)*row(n)` -/
def P9939613046646449129.Spec : Prop :=
  ∀ n, P9939613046646449129.a n = A183110 (n + 1)

end A183110

/-! ## A183110.P15177854712333429837

`(row(n)+1)^(1-C(col(n), row(n)))`
-/

namespace A183110.P15177854712333429837
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 1 : ℚ) ^ (1 - (Nat.choose (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n) : ℤ) : ℤ)

end

end A183110.P15177854712333429837

namespace A183110

/-- `(row(n)+1)^(1-C(col(n), row(n)))` -/
def P15177854712333429837.Spec : Prop :=
  ∀ n, P15177854712333429837.a n = (A183110 (n + 1) : ℚ)

end A183110

/-! ## A183110.P5155007075416715412

`C(row(n)+1, 1-C(col(n), row(n)))`
-/

namespace A183110.P5155007075416715412
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n + 1) (1 - (Nat.choose (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n) : ℤ)).toNat

end

end A183110.P5155007075416715412

namespace A183110

/-- `C(row(n)+1, 1-C(col(n), row(n)))` -/
def P5155007075416715412.Spec : Prop :=
  ∀ n, (P5155007075416715412.a n : ℤ) = A183110 (n + 1)

end A183110

/-! ## A183110.P397169458403453710

`T(n-1,k)+(T(n,k-1)-(T(n-1,k)+1))*T(n-2,k-1)+1` with `a(0)=1`
-/

namespace A183110.P397169458403453710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (SequenceMachineLib.triLeft a n - (SequenceMachineLib.triUp a n + 1)) * SequenceMachineLib.triUp2Left a n + 1

end

end A183110.P397169458403453710

namespace A183110

/-- `T(n-1,k)+(T(n,k-1)-(T(n-1,k)+1))*T(n-2,k-1)+1` -/
def P397169458403453710.Spec : Prop :=
  ∀ n, P397169458403453710.a n = A183110 (n + 1)

end A183110

/-! ## A183110.P14526568954297658032

`1-((T(n-1,k)-T(n-1,k-1))*T(n-2,k-1)-1)*T(n-1,k)` with `a(0)=1`
-/

namespace A183110.P14526568954297658032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - ((SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n) * SequenceMachineLib.triUp2Left a n - 1) * SequenceMachineLib.triUp a n

end

end A183110.P14526568954297658032

namespace A183110

/-- `1-((T(n-1,k)-T(n-1,k-1))*T(n-2,k-1)-1)*T(n-1,k)` -/
def P14526568954297658032.Spec : Prop :=
  ∀ n, P14526568954297658032.a n = A183110 (n + 1)

end A183110

/-! ## A183110.P219120706374485781

`T(T(n-1,k-1)-2, 1-T(n-1,k))+T(n-1,k)+1` with `a(0)=1`
-/

namespace A183110.P219120706374485781
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) - 2) (1 - ((SequenceMachineLib.triUp a n : ℕ) : ℤ)) + SequenceMachineLib.triUp a n + 1

end

end A183110.P219120706374485781

namespace A183110

/-- `T(T(n-1,k-1)-2, 1-T(n-1,k))+T(n-1,k)+1` -/
def P219120706374485781.Spec : Prop :=
  ∀ n, (P219120706374485781.a n : ℤ) = A183110 (n + 1)

end A183110

/-!
# A183111: Magnetic Tower of Hanoi, number of moves of disk number k, optimally solving the [RED ; BLUE ; NEUTRAL] or [NEUTRAL ; RED ; BLUE] pre-colored puzzle.

The programs for A183111, the canonical program `A183111.P1832721978839378359` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183111 has offset 0).

The definition of A183111 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183111.P1832721978839378359

`ogf((x-x^3-4x^4)/(1-3x-x^2+x^3+6x^4))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183111

/-- `ogf((x-x^3-4x^4)/(1-3x-x^2+x^3+6x^4))` -/
def P1832721978839378359.Spec : Prop :=
  ∀ n, P1832721978839378359.a n = A183111 n

theorem P1832721978839378359.correct : P1832721978839378359.Spec := by
  intro n
  simp only [A183111]

end A183111

/-! ## A183111.P2980975058665592591

`Δ[A183112(log2(A011782(n)))]`
-/

namespace A183111.P2980975058665592591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183112 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183111.P2980975058665592591

namespace A183111

/-- `Δ[A183112(log2(A011782(n)))]` -/
def P2980975058665592591.Spec : Prop :=
  ∀ n, P2980975058665592591.a n = A183111 n

end A183111

/-! ## A183111.P10582153524129419430

`record[Δ[A183112(A004523(n))]]`
-/

namespace A183111.P10582153524129419430
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183112 (A004523 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183111.P10582153524129419430

namespace A183111

/-- `record[Δ[A183112(A004523(n))]]` -/
def P10582153524129419430.Spec : Prop :=
  ∀ n, P10582153524129419430.a n = A183111 n

end A183111

/-! ## A183111.P14060896420737628797

`record[Δ[A183112(A005379(n))]]`
-/

namespace A183111.P14060896420737628797
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183112 (A005379 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183111.P14060896420737628797

namespace A183111

/-- `record[Δ[A183112(A005379(n))]]` -/
def P14060896420737628797.Spec : Prop :=
  ∀ n, P14060896420737628797.a n = A183111 n

end A183111

/-! ## A183111.P9657202795847736430

`record[Δ[A183112(A028391(n))]]`
-/

namespace A183111.P9657202795847736430
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183112 (A028391 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183111.P9657202795847736430

namespace A183111

/-- `record[Δ[A183112(A028391(n))]]` -/
def P9657202795847736430.Spec : Prop :=
  ∀ n, P9657202795847736430.a n = A183111 n

end A183111

/-! ## A183111.P10790215713025882487

`record[Δ[A183112(A049472(n))]]`
-/

namespace A183111.P10790215713025882487
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183112 (A049472 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183111.P10790215713025882487

namespace A183111

/-- `record[Δ[A183112(A049472(n))]]` -/
def P10790215713025882487.Spec : Prop :=
  ∀ n, P10790215713025882487.a n = A183111 n

end A183111

/-! ## A183111.P8430168625974943200

`Δ[A183112(A028310(n)-1)]`
-/

namespace A183111.P8430168625974943200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183112 (A028310 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183111.P8430168625974943200

namespace A183111

/-- `Δ[A183112(A028310(n)-1)]` -/
def P8430168625974943200.Spec : Prop :=
  ∀ n, P8430168625974943200.a n = A183111 n

end A183111

/-! ## A183111.P5735434372085201295

`record[Δ[A183112(A183138(n+1))]]`
-/

namespace A183111.P5735434372085201295
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183112 (A183138 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183111.P5735434372085201295

namespace A183111

/-- `record[Δ[A183112(A183138(n+1))]]` -/
def P5735434372085201295.Spec : Prop :=
  ∀ n, P5735434372085201295.a n = A183111 n

end A183111

/-! ## A183111.P6161514164645232615

`Δ[A183112(n+1-A040001(2*n))]`
-/

namespace A183111.P6161514164645232615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183112 ((n + 1 : ℤ) - A040001 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183111.P6161514164645232615

namespace A183111

/-- `Δ[A183112(n+1-A040001(2*n))]` -/
def P6161514164645232615.Spec : Prop :=
  ∀ n, P6161514164645232615.a n = A183111 n

end A183111

/-! ## A183111.P5063037485598381290

`A183112(n)-A183112(log2(A011782(n)))`
-/

namespace A183111.P5063037485598381290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183112 n - A183112 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

end

end A183111.P5063037485598381290

namespace A183111

/-- `A183112(n)-A183112(log2(A011782(n)))` -/
def P5063037485598381290.Spec : Prop :=
  ∀ n, P5063037485598381290.a n = A183111 n

end A183111

/-! ## A183111.P2176640233742941242

`A183112(n)-A183112(A028310(n)-1)`
-/

namespace A183111.P2176640233742941242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183112 n - A183112 (A028310 n - 1).toNat

end

end A183111.P2176640233742941242

namespace A183111

/-- `A183112(n)-A183112(A028310(n)-1)` -/
def P2176640233742941242.Spec : Prop :=
  ∀ n, P2176640233742941242.a n = A183111 n

end A183111

/-! ## A183111.P10239044874470616675

`A183113(n+1)+A183115(n)-A183115(n+1)`
-/

namespace A183111.P10239044874470616675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183113 (n + 1) + (A183115 n - A183115 (n + 1))

end

end A183111.P10239044874470616675

namespace A183111

/-- `A183113(n+1)+A183115(n)-A183115(n+1)` -/
def P10239044874470616675.Spec : Prop :=
  ∀ n, P10239044874470616675.a n = A183111 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10239044874470616675.correct : P10239044874470616675.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183111, Nat.add_sub_cancel, A183111.P10239044874470616675.a, A183111.P1832721978839378359.a, A183113, A183113.P14373595764470486030.a, A183115, A183115.P7044516091039357042.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 0, -1, -4] [1, -3, -1, 1, 6] [1] [1, -3, -1, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, 0, -3, -4] [1, -3, -1, 1, 6] [1] [1, -3, -1, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 0, -3, -4] [1, -3, -1, 1, 6] [1] [1, -3, -1, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A183111

/-!
# A183112: Magnetic Tower of Hanoi, total number of moves, optimally solving the [RED ; BLUE ; NEUTRAL] or [NEUTRAL ; RED ; BLUE] pre-colored puzzle.

The programs for A183112, the canonical program `A183112.P413820652325535379` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183112 has offset 0).

The definition of A183112 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183112.P413820652325535379

`ogf((x-x^3-4x^4)/(1-4x+2x^2+2x^3+5x^4-6x^5))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183112

/-- `ogf((x-x^3-4x^4)/(1-4x+2x^2+2x^3+5x^4-6x^5))` -/
def P413820652325535379.Spec : Prop :=
  ∀ n, P413820652325535379.a n = A183112 n

theorem P413820652325535379.correct : P413820652325535379.Spec := by
  intro n
  simp only [A183112]

end A183112

/-! ## A183112.P1136988005582575148

`4*a(n-1)-2*a(n-2)-2*a(n-3)-5*a(n-4)+6*a(n-5)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=13, a(4)=38`
-/

namespace A183112.P1136988005582575148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4, 13, 38] fun n a =>
  4 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) - 5 * a (n - 4) + 6 * a (n - 5)

end

end A183112.P1136988005582575148

namespace A183112

/-- `4*a(n-1)-2*a(n-2)-2*a(n-3)-5*a(n-4)+6*a(n-5)` -/
def P1136988005582575148.Spec : Prop :=
  ∀ n, P1136988005582575148.a n = A183112 n

/-- Found by the tactic `generating_function`. -/
theorem P1136988005582575148.correct : P1136988005582575148.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183112, Nat.add_sub_cancel, A183112.P1136988005582575148.a, A183112.P413820652325535379.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A183112

/-! ## A183112.P7875901264152329866

`∑[A183111(n)]`
-/

namespace A183112.P7875901264152329866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183111 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183112.P7875901264152329866

namespace A183112

/-- `∑[A183111(n)]` -/
def P7875901264152329866.Spec : Prop :=
  ∀ n, P7875901264152329866.a n = A183112 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7875901264152329866.correct : P7875901264152329866.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183112, Nat.add_sub_cancel, A183112.P7875901264152329866.f1, A183112.P7875901264152329866.a, A183112.P413820652325535379.a, A183111, A183111.P1832721978839378359.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 0, -1, -4] [1, -4, 2, 2, 5, -6] [1] [1, -4, 2, 2, 5, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 0, -1, -4] [1, -3, -1, 1, 6] [1] [1, -3, -1, 1, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A183112

/-! ## A183112.P1104729983672119263

`3*a(n-1)+2-A159284(n)` with `a(0)=0`
-/

namespace A183112.P1104729983672119263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  3 * a (n - 1) + (2 - A159284 n)

end

end A183112.P1104729983672119263

namespace A183112

/-- `3*a(n-1)+2-A159284(n)` -/
def P1104729983672119263.Spec : Prop :=
  ∀ n, P1104729983672119263.a n = A183112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1104729983672119263.correct : P1104729983672119263.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183112] [A183112.P1104729983672119263.a, A183112.P413820652325535379.a] [A159284, A159284.P2807081445144999103.a]

end A183112

/-! ## A183112.P2365243548373440161

`A183111(n)+A183114(n)-A183115(n)`
-/

namespace A183112.P2365243548373440161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183111 n + (A183114 n - A183115 n)

end

end A183112.P2365243548373440161

namespace A183112

/-- `A183111(n)+A183114(n)-A183115(n)` -/
def P2365243548373440161.Spec : Prop :=
  ∀ n, P2365243548373440161.a n = A183112 n

end A183112

/-! ## A183112.P16613683054883184009

`A183114(n+1)-A183115(n+1)`
-/

namespace A183112.P16613683054883184009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183114 (n + 1) - A183115 (n + 1)

end

end A183112.P16613683054883184009

namespace A183112

/-- `A183114(n+1)-A183115(n+1)` -/
def P16613683054883184009.Spec : Prop :=
  ∀ n, P16613683054883184009.a n = A183112 n

end A183112

/-! ## A183112.P10611138010901942916

`A000244(n)+A183114(n)-A183111(n+1)`
-/

namespace A183112.P10611138010901942916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n + (A183114 n - A183111 (n + 1))

end

end A183112.P10611138010901942916

namespace A183112

/-- `A000244(n)+A183114(n)-A183111(n+1)` -/
def P10611138010901942916.Spec : Prop :=
  ∀ n, P10611138010901942916.a n = A183112 n

end A183112

/-! ## A183112.P7160786369331530258

`A183118(n+1)+A003462(n)-A183116(n+1)`
-/

namespace A183112.P7160786369331530258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183118 (n + 1) + (A003462 n - A183116 (n + 1))

end

end A183112.P7160786369331530258

namespace A183112

/-- `A183118(n+1)+A003462(n)-A183116(n+1)` -/
def P7160786369331530258.Spec : Prop :=
  ∀ n, P7160786369331530258.a n = A183112 n

end A183112

/-! ## A183112.P13696982218135952292

`A183114(n+1)-Δ[A183117(n+2)%A007051(n)]`
-/

namespace A183112.P13696982218135952292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A183117 (n + 2)) (A007051 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183114 (n + 1) - (f1 (n + 1) - f1 n)

end

end A183112.P13696982218135952292

namespace A183112

/-- `A183114(n+1)-Δ[A183117(n+2)%A007051(n)]` -/
def P13696982218135952292.Spec : Prop :=
  ∀ n, P13696982218135952292.a n = A183112 n

end A183112

/-!
# A183113: Magnetic Tower of Hanoi, number of moves of disk number k, optimally solving the [RED ; NEUTRAL ; BLUE] pre-colored puzzle.

The programs for A183113, the canonical program `A183113.P14373595764470486030` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183113 has offset 0).

The definition of A183113 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183113.P8946674690548953005

`ogf((x-3x^3-2x^4)/(1-3x-x^2+x^3+6x^4))`
-/

namespace A183113.P8946674690548953005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, -3, -2] [1, -3, -1, 1, 6] n

end

end A183113.P8946674690548953005

namespace A183113

/-- `ogf((x-3x^3-2x^4)/(1-3x-x^2+x^3+6x^4))` -/
def P8946674690548953005.Spec : Prop :=
  ∀ n, P8946674690548953005.a n = A183113 n

/-- Found by the tactic `generating_function`. -/
theorem P8946674690548953005.correct : P8946674690548953005.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183113, Nat.add_sub_cancel, A183113.P8946674690548953005.a, A183113.P14373595764470486030.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A183113

/-! ## A183113.P14373595764470486030

`3*a(n-1)+a(n-2)-a(n-3)-6*a(n-4)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=7, a(4)=21`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183113

/-- `3*a(n-1)+a(n-2)-a(n-3)-6*a(n-4)` -/
def P14373595764470486030.Spec : Prop :=
  ∀ n, P14373595764470486030.a n = A183113 n

theorem P14373595764470486030.correct : P14373595764470486030.Spec := by
  intro n
  simp only [A183113]

end A183113

/-! ## A183113.P4097228641574989092

`Δ[A183114(log2(A011782(n)))]`
-/

namespace A183113.P4097228641574989092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183114 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183113.P4097228641574989092

namespace A183113

/-- `Δ[A183114(log2(A011782(n)))]` -/
def P4097228641574989092.Spec : Prop :=
  ∀ n, P4097228641574989092.a n = A183113 n

end A183113

/-! ## A183113.P2107208204437705982

`record[Δ[A183114(A004523(n))]]`
-/

namespace A183113.P2107208204437705982
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183114 (A004523 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183113.P2107208204437705982

namespace A183113

/-- `record[Δ[A183114(A004523(n))]]` -/
def P2107208204437705982.Spec : Prop :=
  ∀ n, P2107208204437705982.a n = A183113 n

end A183113

/-! ## A183113.P17070680341905011823

`record[Δ[A183114(A005379(n))]]`
-/

namespace A183113.P17070680341905011823
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183114 (A005379 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183113.P17070680341905011823

namespace A183113

/-- `record[Δ[A183114(A005379(n))]]` -/
def P17070680341905011823.Spec : Prop :=
  ∀ n, P17070680341905011823.a n = A183113 n

end A183113

/-! ## A183113.P12607338444436385388

`record[Δ[A183114(A028391(n))]]`
-/

namespace A183113.P12607338444436385388
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183114 (A028391 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183113.P12607338444436385388

namespace A183113

/-- `record[Δ[A183114(A028391(n))]]` -/
def P12607338444436385388.Spec : Prop :=
  ∀ n, P12607338444436385388.a n = A183113 n

end A183113

/-! ## A183113.P17348278694167643820

`record[Δ[A183114(A049472(n))]]`
-/

namespace A183113.P17348278694167643820
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183114 (A049472 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183113.P17348278694167643820

namespace A183113

/-- `record[Δ[A183114(A049472(n))]]` -/
def P17348278694167643820.Spec : Prop :=
  ∀ n, P17348278694167643820.a n = A183113 n

end A183113

/-! ## A183113.P9223853968444596294

`Δ[A183114(A028310(n)-1)]`
-/

namespace A183113.P9223853968444596294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183114 (A028310 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183113.P9223853968444596294

namespace A183113

/-- `Δ[A183114(A028310(n)-1)]` -/
def P9223853968444596294.Spec : Prop :=
  ∀ n, P9223853968444596294.a n = A183113 n

end A183113

/-! ## A183113.P2405542692222196711

`record[Δ[A183114(A183138(n+1))]]`
-/

namespace A183113.P2405542692222196711
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183114 (A183138 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183113.P2405542692222196711

namespace A183113

/-- `record[Δ[A183114(A183138(n+1))]]` -/
def P2405542692222196711.Spec : Prop :=
  ∀ n, P2405542692222196711.a n = A183113 n

end A183113

/-! ## A183113.P13614750344466171976

`A183114(n)-A183114(log2(A011782(n)))`
-/

namespace A183113.P13614750344466171976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183114 n - A183114 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

end

end A183113.P13614750344466171976

namespace A183113

/-- `A183114(n)-A183114(log2(A011782(n)))` -/
def P13614750344466171976.Spec : Prop :=
  ∀ n, P13614750344466171976.a n = A183113 n

end A183113

/-! ## A183113.P7086857789071224406

`A183114(n)-A183114(A028310(n)-1)`
-/

namespace A183113.P7086857789071224406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183114 n - A183114 (A028310 n - 1).toNat

end

end A183113.P7086857789071224406

namespace A183113

/-- `A183114(n)-A183114(A028310(n)-1)` -/
def P7086857789071224406.Spec : Prop :=
  ∀ n, P7086857789071224406.a n = A183113 n

end A183113

/-! ## A183113.P10646937350317819714

`A183115(n+1)+A183115(n)-A183117(n+1)`
-/

namespace A183113.P10646937350317819714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183115 (n + 1) + (A183115 n - A183117 (n + 1))

end

end A183113.P10646937350317819714

namespace A183113

/-- `A183115(n+1)+A183115(n)-A183117(n+1)` -/
def P10646937350317819714.Spec : Prop :=
  ∀ n, P10646937350317819714.a n = A183113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10646937350317819714.correct : P10646937350317819714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183113] [A183113.P10646937350317819714.a, A183113.P14373595764470486030.a] [A183115, A183115.P7044516091039357042.a, A183117, A183117.P1630622554033562283.a]

end A183113

/-!
# A183114: Magnetic Tower of Hanoi, total number of moves, optimally solving the [RED ; NEUTRAL ; BLUE] pre-colored puzzle.

The programs for A183114, the canonical program `A183114.P12538032029697417017` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183114 has offset 0).

The definition of A183114 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183114.P10421194589008791869

`ogf((x-3x^3-2x^4)/(1-4x+2x^2+2x^3+5x^4-6x^5))`
-/

namespace A183114.P10421194589008791869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, -3, -2] [1, -4, 2, 2, 5, -6] n

end

end A183114.P10421194589008791869

namespace A183114

/-- `ogf((x-3x^3-2x^4)/(1-4x+2x^2+2x^3+5x^4-6x^5))` -/
def P10421194589008791869.Spec : Prop :=
  ∀ n, P10421194589008791869.a n = A183114 n

end A183114

/-! ## A183114.P12538032029697417017

`a(n-2)+2*a(n-3)+8*3^(n-3)+2` with `a(0)=0, a(1)=1, a(2)=4`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183114

/-- `a(n-2)+2*a(n-3)+8*3^(n-3)+2` -/
def P12538032029697417017.Spec : Prop :=
  ∀ n, P12538032029697417017.a n = (A183114 n : ℚ)

end A183114

/-! ## A183114.P299706157312442100

`4*a(n-1)-2*a(n-2)-2*a(n-3)-5*a(n-4)+6*a(n-5)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=11, a(4)=32`
-/

namespace A183114.P299706157312442100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4, 11, 32] fun n a =>
  4 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) - 5 * a (n - 4) + 6 * a (n - 5)

end

end A183114.P299706157312442100

namespace A183114

/-- `4*a(n-1)-2*a(n-2)-2*a(n-3)-5*a(n-4)+6*a(n-5)` -/
def P299706157312442100.Spec : Prop :=
  ∀ n, P299706157312442100.a n = A183114 n

end A183114

/-! ## A183114.P4711730299535056320

`∑[A183113(n)]`
-/

namespace A183114.P4711730299535056320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183113 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183114.P4711730299535056320

namespace A183114

/-- `∑[A183113(n)]` -/
def P4711730299535056320.Spec : Prop :=
  ∀ n, P4711730299535056320.a n = A183114 n

end A183114

/-! ## A183114.P1182722536956326505

`A003462(n)+A183116(n)-A183112(n)`
-/

namespace A183114.P1182722536956326505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n + (A183116 n - A183112 n)

end

end A183114.P1182722536956326505

namespace A183114

/-- `A003462(n)+A183116(n)-A183112(n)` -/
def P1182722536956326505.Spec : Prop :=
  ∀ n, P1182722536956326505.a n = A183114 n

end A183114

/-! ## A183114.P5076026658202177961

`A183112(n+1)-3^n`
-/

namespace A183114.P5076026658202177961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183112 (n + 1) - (3 ^ n : ℤ)

end

end A183114.P5076026658202177961

namespace A183114

/-- `A183112(n+1)-3^n` -/
def P5076026658202177961.Spec : Prop :=
  ∀ n, P5076026658202177961.a n = A183114 n

end A183114

/-! ## A183114.P5422807558261032021

`A183112(n+1)%A000244(n)`
-/

namespace A183114.P5422807558261032021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A183112 (n + 1)) (A000244 n)

end

end A183114.P5422807558261032021

namespace A183114

/-- `A183112(n+1)%A000244(n)` -/
def P5422807558261032021.Spec : Prop :=
  ∀ n, P5422807558261032021.a n = A183114 n

end A183114

/-! ## A183114.P16138593930114741777

`A183112(n+1)+A003462(n)-A003462(n+1)`
-/

namespace A183114.P16138593930114741777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183112 (n + 1) + A003462 n - A003462 (n + 1)

end

end A183114.P16138593930114741777

namespace A183114

/-- `A183112(n+1)+A003462(n)-A003462(n+1)` -/
def P16138593930114741777.Spec : Prop :=
  ∀ n, P16138593930114741777.a n = A183114 n

end A183114

/-! ## A183114.P17047391964360792474

`A183112(n+1)+A007051(n)-A007051(n+1)`
-/

namespace A183114.P17047391964360792474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183112 (n + 1) + A007051 n - A007051 (n + 1)

end

end A183114.P17047391964360792474

namespace A183114

/-- `A183112(n+1)+A007051(n)-A007051(n+1)` -/
def P17047391964360792474.Spec : Prop :=
  ∀ n, P17047391964360792474.a n = A183114 n

end A183114

/-! ## A183114.P12097091067566433746

`A183116(n+1)+A183116(n)-A183118(n+1)`
-/

namespace A183114.P12097091067566433746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183116 (n + 1) + (A183116 n - A183118 (n + 1))

end

end A183114.P12097091067566433746

namespace A183114

/-- `A183116(n+1)+A183116(n)-A183118(n+1)` -/
def P12097091067566433746.Spec : Prop :=
  ∀ n, P12097091067566433746.a n = A183114 n

end A183114

/-! ## A183114.P15503102634417979705

`A000244(n+1)+A183112(n+1)-A003946(n+1)`
-/

namespace A183114.P15503102634417979705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (n + 1) + (A183112 (n + 1) - A003946 (n + 1))

end

end A183114.P15503102634417979705

namespace A183114

/-- `A000244(n+1)+A183112(n+1)-A003946(n+1)` -/
def P15503102634417979705.Spec : Prop :=
  ∀ n, P15503102634417979705.a n = A183114 n

end A183114

/-!
# A183115: Magnetic Tower of Hanoi, number of moves of disk number k, optimally solving the [RED ; NEUTRAL ; NEUTRAL] or [NEUTRAL ; NEUTRAL ; BLUE] pre-colored puzzle.

The programs for A183115, the canonical program `A183115.P7044516091039357042` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183115 has offset 0).

The definition of A183115 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183115.P7044516091039357042

`ogf((x-3x^3-4x^4)/(1-3x-x^2+x^3+6x^4))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183115

/-- `ogf((x-3x^3-4x^4)/(1-3x-x^2+x^3+6x^4))` -/
def P7044516091039357042.Spec : Prop :=
  ∀ n, P7044516091039357042.a n = A183115 n

theorem P7044516091039357042.correct : P7044516091039357042.Spec := by
  intro n
  simp only [A183115]

end A183115

/-! ## A183115.P15852955643258259097

`3*a(n-1)+a(n-2)-a(n-3)-6*a(n-4)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=7, a(4)=19`
-/

namespace A183115.P15852955643258259097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3, 7, 19] fun n a =>
  3 * a (n - 1) + a (n - 2) - a (n - 3) - 6 * a (n - 4)

end

end A183115.P15852955643258259097

namespace A183115

/-- `3*a(n-1)+a(n-2)-a(n-3)-6*a(n-4)` -/
def P15852955643258259097.Spec : Prop :=
  ∀ n, P15852955643258259097.a n = A183115 n

/-- Found by the tactic `generating_function`. -/
theorem P15852955643258259097.correct : P15852955643258259097.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183115, Nat.add_sub_cancel, A183115.P15852955643258259097.a, A183115.P7044516091039357042.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A183115

/-! ## A183115.P14026630791455994799

`A183114(n)-A183112(log2(A011782(n)))`
-/

namespace A183115.P14026630791455994799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183114 n - A183112 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

end

end A183115.P14026630791455994799

namespace A183115

/-- `A183114(n)-A183112(log2(A011782(n)))` -/
def P14026630791455994799.Spec : Prop :=
  ∀ n, P14026630791455994799.a n = A183115 n

end A183115

/-! ## A183115.P4808967821789217751

`A183111(n)+A183114(n)-A183112(n)`
-/

namespace A183115.P4808967821789217751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183111 n + (A183114 n - A183112 n)

end

end A183115.P4808967821789217751

namespace A183115

/-- `A183111(n)+A183114(n)-A183112(n)` -/
def P4808967821789217751.Spec : Prop :=
  ∀ n, P4808967821789217751.a n = A183115 n

end A183115

/-! ## A183115.P8996034358032492088

`A183111(n+1)+A183111(n)-A000244(n)`
-/

namespace A183115.P8996034358032492088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183111 (n + 1) + (A183111 n - A000244 n)

end

end A183115.P8996034358032492088

namespace A183115

/-- `A183111(n+1)+A183111(n)-A000244(n)` -/
def P8996034358032492088.Spec : Prop :=
  ∀ n, P8996034358032492088.a n = A183115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8996034358032492088.correct : P8996034358032492088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183115] [A183115.P8996034358032492088.a, A183115.P7044516091039357042.a] [A000244, A000244.P17162167222172810417.a, A183111, A183111.P1832721978839378359.a]

end A183115

/-! ## A183115.P3950639285486838780

`Δ[Δ[A183118(n)]]%(3^n)`
-/

namespace A183115.P3950639285486838780
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183118 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (3 ^ n : ℤ)

end

end A183115.P3950639285486838780

namespace A183115

/-- `Δ[Δ[A183118(n)]]%(3^n)` -/
def P3950639285486838780.Spec : Prop :=
  ∀ n, P3950639285486838780.a n = A183115 n

end A183115

/-! ## A183115.P5332754232911960543

`Δ[Δ[A183118(n)]%A124302(n)]`
-/

namespace A183115.P5332754232911960543
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183118 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A124302 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183115.P5332754232911960543

namespace A183115

/-- `Δ[Δ[A183118(n)]%A124302(n)]` -/
def P5332754232911960543.Spec : Prop :=
  ∀ n, P5332754232911960543.a n = A183115 n

end A183115

/-!
# A183116: Magnetic Tower of Hanoi, total number of moves, optimally solving the [RED ; NEUTRAL ; NEUTRAL] or [NEUTRAL ; NEUTRAL ; BLUE] pre-colored puzzle.

The programs for A183116, the canonical program `A183116.P14214458870589238909` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183116 has offset 0).

The definition of A183116 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183116.P14214458870589238909

`∑[A183115(n)]`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A183116

/-- `∑[A183115(n)]` -/
def P14214458870589238909.Spec : Prop :=
  ∀ n, P14214458870589238909.a n = A183116 n

theorem P14214458870589238909.correct : P14214458870589238909.Spec := by
  intro n
  simp only [A183116]

end A183116

/-! ## A183116.P15260775211641623913

`∑[Δ[A183117(n+1)]%(3^n)]`
-/

namespace A183116.P15260775211641623913
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183117 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (3 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183116.P15260775211641623913

namespace A183116

/-- `∑[Δ[A183117(n+1)]%(3^n)]` -/
def P15260775211641623913.Spec : Prop :=
  ∀ n, P15260775211641623913.a n = A183116 n

end A183116

/-! ## A183116.P5531747806986353239

`A183117(n+2)%∑[ceil(3^(n-1))]`
-/

namespace A183116.P5531747806986353239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A183117 (n + 2)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A183116.P5531747806986353239

namespace A183116

/-- `A183117(n+2)%∑[ceil(3^(n-1))]` -/
def P5531747806986353239.Spec : Prop :=
  ∀ n, P5531747806986353239.a n = A183116 n

end A183116

/-! ## A183116.P3751708416807610606

`A183112(n+1)+A183112(n)-A003462(n+1)`
-/

namespace A183116.P3751708416807610606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183112 (n + 1) + (A183112 n - A003462 (n + 1))

end

end A183116.P3751708416807610606

namespace A183116

/-- `A183112(n+1)+A183112(n)-A003462(n+1)` -/
def P3751708416807610606.Spec : Prop :=
  ∀ n, P3751708416807610606.a n = A183116 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3751708416807610606.correct : P3751708416807610606.Spec := by
  sequence_tactic Tactics.window7_closers_references [A183116] [A183116.P3751708416807610606.a, A183116.P14214458870589238909.f1, A183116.P14214458870589238909.a] [A003462, A003462.P13985754852886705544.a, A183112, A183112.P413820652325535379.a, A183115, A183115.P7044516091039357042.a]

end A183116

/-! ## A183116.P4389202076821612547

`∑[Δ[Δ[A183118(n)]]%(3^n)]`
-/

namespace A183116.P4389202076821612547
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183118 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (3 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183116.P4389202076821612547

namespace A183116

/-- `∑[Δ[Δ[A183118(n)]]%(3^n)]` -/
def P4389202076821612547.Spec : Prop :=
  ∀ n, P4389202076821612547.a n = A183116 n

end A183116

/-! ## A183116.P11093848100705703468

`Δ[A183118(n+1)]%A007051(n)`
-/

namespace A183116.P11093848100705703468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183118 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A007051 n)

end

end A183116.P11093848100705703468

namespace A183116

/-- `Δ[A183118(n+1)]%A007051(n)` -/
def P11093848100705703468.Spec : Prop :=
  ∀ n, P11093848100705703468.a n = A183116 n

end A183116

/-!
# A183117: Magnetic Tower of Hanoi, number of moves of disk number k, optimally solving the [NEUTRAL ; NEUTRAL ; NEUTRAL] pre-colored puzzle.

The programs for A183117, the canonical program `A183117.P1630622554033562283` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183117 has offset 0).

The definition of A183117 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183117.P1630622554033562283

`3*a(n-1)+a(n-2)-a(n-3)-6*a(n-4)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=7, a(4)=19, a(5)=53`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183117

/-- `3*a(n-1)+a(n-2)-a(n-3)-6*a(n-4)` -/
def P1630622554033562283.Spec : Prop :=
  ∀ n, P1630622554033562283.a n = A183117 n

theorem P1630622554033562283.correct : P1630622554033562283.Spec := by
  intro n
  simp only [A183117]

end A183117

/-! ## A183117.P18301670908390349211

`record[Δ[A183118(floor(n/ϕ))]]`
-/

namespace A183117.P18301670908390349211
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183118 ⌊(n : ℝ) / Real.goldenRatio⌋.toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183117.P18301670908390349211

namespace A183117

/-- `record[Δ[A183118(floor(n/ϕ))]]` -/
def P18301670908390349211.Spec : Prop :=
  ∀ n, P18301670908390349211.a n = A183117 n

end A183117

/-! ## A183117.P11916250760589090922

`Δ[A183118(log2(ceil(2^(n-1))))]`
-/

namespace A183117.P11916250760589090922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183118 (SequenceMachineLib.roundAway (Real.logb 2 (⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183117.P11916250760589090922

namespace A183117

/-- `Δ[A183118(log2(ceil(2^(n-1))))]` -/
def P11916250760589090922.Spec : Prop :=
  ∀ n, P11916250760589090922.a n = A183117 n

end A183117

/-! ## A183117.P3827083520986612468

`A183118(n)-A183118(A028310(n)-1)`
-/

namespace A183117.P3827083520986612468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183118 n - A183118 (A028310 n - 1).toNat

end

end A183117.P3827083520986612468

namespace A183117

/-- `A183118(n)-A183118(A028310(n)-1)` -/
def P3827083520986612468.Spec : Prop :=
  ∀ n, P3827083520986612468.a n = A183117 n

end A183117

/-!
# A183118: Magnetic Tower of Hanoi, total number of moves, optimally solving the [NEUTRAL ; NEUTRAL ; NEUTRAL] pre-colored puzzle.

The programs for A183118, the canonical program `A183118.P1322329897683414282` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183118 has offset 0).

The definition of A183118 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183118.P1322329897683414282

`∑[A183117(n)]`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A183118

/-- `∑[A183117(n)]` -/
def P1322329897683414282.Spec : Prop :=
  ∀ n, P1322329897683414282.a n = A183118 n

theorem P1322329897683414282.correct : P1322329897683414282.Spec := by
  intro n
  simp only [A183118]

end A183118

/-! ## A183118.P5669285075964798383

`∑{d}[2^n, A183117(log2(#))]`
-/

namespace A183118.P5669285075964798383
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A183117 (SequenceMachineLib.roundAway (Real.logb 2 (d : ℝ))).toNat

end

end A183118.P5669285075964798383

namespace A183118

/-- `∑{d}[2^n, A183117(log2(#))]` -/
def P5669285075964798383.Spec : Prop :=
  ∀ n, P5669285075964798383.a n = A183118 n

end A183118

/-! ## A183118.P14979784093635199854

`xor(A183125(n), A185035(A185035(n+3)))`
-/

namespace A183118.P14979784093635199854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A183125 n) (A185035 (A185035 (n + 3)).toNat)

end

end A183118.P14979784093635199854

namespace A183118

/-- `xor(A183125(n), A185035(A185035(n+3)))` -/
def P14979784093635199854.Spec : Prop :=
  ∀ n, P14979784093635199854.a n = A183118 n

end A183118

/-! ## A183118.P449512146513766248

`A183125(n)-A025442(A171872(3*n+1))`
-/

namespace A183118.P449512146513766248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183125 n - A025442 (A171872 (3 * n + 1)).toNat

end

end A183118.P449512146513766248

namespace A183118

/-- `A183125(n)-A025442(A171872(3*n+1))` -/
def P449512146513766248.Spec : Prop :=
  ∀ n, P449512146513766248.a n = A183118 n

end A183118

/-!
# A183119: Magnetic Tower of Hanoi, total number of moves generated by a certain algorithm, yielding a "forward moving" non-optimal solution of the [RED ; NEUTRAL ; BLUE] pre-colored puzzle.

The programs for A183119, the canonical program `A183119.P17204924491404100711` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183119 has offset 0).

The definition of A183119 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183119.P17204924491404100711

`ogf((x-3x^3)/(1-4x+2x^2+4x^3-3x^4))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183119

/-- `ogf((x-3x^3)/(1-4x+2x^2+4x^3-3x^4))` -/
def P17204924491404100711.Spec : Prop :=
  ∀ n, P17204924491404100711.a n = A183119 n

theorem P17204924491404100711.correct : P17204924491404100711.Spec := by
  intro n
  simp only [A183119]

end A183119

/-! ## A183119.P11583159022905054324

`a(n-2)+3^(n-1)+1` with `a(0)=0, a(1)=1`
-/

namespace A183119.P11583159022905054324
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 1

end

end A183119.P11583159022905054324

namespace A183119

/-- `a(n-2)+3^(n-1)+1` -/
def P11583159022905054324.Spec : Prop :=
  ∀ n, P11583159022905054324.a n = (A183119 n : ℚ)

end A183119

/-! ## A183119.P7424862657342292354

`3^(n+1)/8+(n-1)/2+(-1)^n/8`
-/

namespace A183119.P7424862657342292354
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 1) : ℚ) / 8 + ((n : ℤ) - 1 : ℚ) / 2 + ((-1) ^ n : ℚ) / 8

end

end A183119.P7424862657342292354

namespace A183119

/-- `3^(n+1)/8+(n-1)/2+(-1)^n/8` -/
def P7424862657342292354.Spec : Prop :=
  ∀ n, P7424862657342292354.a n = (A183119 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7424862657342292354.correct : P7424862657342292354.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183119, Nat.add_sub_cancel, A183119.P7424862657342292354.a, A183119.P17204924491404100711.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A183119

/-! ## A183119.P5042325424224365291

`∑[∑[xor(2, 3*a(n-1))]]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A183119.P5042325424224365291
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n f2 =>
  Nat.xor 2 (3 * f2 (n - 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183119.P5042325424224365291

namespace A183119

/-- `∑[∑[xor(2, 3*a(n-1))]]` -/
def P5042325424224365291.Spec : Prop :=
  ∀ n, (P5042325424224365291.a n : ℤ) = A183119 n

end A183119

/-! ## A183119.P1562483564433409682

`record[n-3-3*a(n-2)]` with `a(0)=0, a(1)=1`
-/

namespace A183119.P1562483564433409682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  (n : ℤ) - 3 - 3 * f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183119.P1562483564433409682

namespace A183119

/-- `record[n-3-3*a(n-2)]` -/
def P1562483564433409682.Spec : Prop :=
  ∀ n, P1562483564433409682.a n = A183119 n

end A183119

/-! ## A183119.P10775244068109900954

`∑[or(1, 3^(n-1)-a(n-1))]` with `a(0)=0`
-/

namespace A183119.P10775244068109900954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  Int.lor 1 (SequenceMachineLib.roundAway ((3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - (f1 (n - 1) : ℚ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183119.P10775244068109900954

namespace A183119

/-- `∑[or(1, 3^(n-1)-a(n-1))]` -/
def P10775244068109900954.Spec : Prop :=
  ∀ n, P10775244068109900954.a n = A183119 n

end A183119

/-! ## A183119.P11621256296321064135

`4*a(n-1)-2*a(n-2)-4*a(n-3)+3*a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=11`
-/

namespace A183119.P11621256296321064135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4, 11] fun n a =>
  4 * a (n - 1) - 2 * a (n - 2) - 4 * a (n - 3) + 3 * a (n - 4)

end

end A183119.P11621256296321064135

namespace A183119

/-- `4*a(n-1)-2*a(n-2)-4*a(n-3)+3*a(n-4)` -/
def P11621256296321064135.Spec : Prop :=
  ∀ n, P11621256296321064135.a n = A183119 n

/-- Found by the tactic `generating_function`. -/
theorem P11621256296321064135.correct : P11621256296321064135.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183119, Nat.add_sub_cancel, A183119.P11621256296321064135.a, A183119.P17204924491404100711.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A183119

/-! ## A183119.P9116946045114943791

`(A080926(n)+n)/2`
-/

namespace A183119.P9116946045114943791
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080926 n + (n : ℤ) : ℚ) / 2

end

end A183119.P9116946045114943791

namespace A183119

/-- `(A080926(n)+n)/2` -/
def P9116946045114943791.Spec : Prop :=
  ∀ n, P9116946045114943791.a n = (A183119 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9116946045114943791.correct : P9116946045114943791.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183119] [A183119.P9116946045114943791.a, A183119.P17204924491404100711.a] [A080926, A080926.P13495431233528803592.a]

end A183119

/-! ## A183119.P7201502599668443260

`(∑[A080925(n)]+n)/2`
-/

namespace A183119.P7201502599668443260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080925 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ) : ℤ) : ℚ) / 2

end

end A183119.P7201502599668443260

namespace A183119

/-- `(∑[A080925(n)]+n)/2` -/
def P7201502599668443260.Spec : Prop :=
  ∀ n, P7201502599668443260.a n = (A183119 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7201502599668443260.correct : P7201502599668443260.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183119] [A183119.P7201502599668443260.f1, A183119.P7201502599668443260.a, A183119.P17204924491404100711.a] [A080925, A080925.P4293455848562125327.a]

end A183119

/-! ## A183119.P8691268034644976390

`A104743(n)%A104522(n)`
-/

namespace A183119.P8691268034644976390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A104743 n) (A104522 n)

end

end A183119.P8691268034644976390

namespace A183119

/-- `A104743(n)%A104522(n)` -/
def P8691268034644976390.Spec : Prop :=
  ∀ n, P8691268034644976390.a n = A183119 n

end A183119

/-! ## A183119.P6677795802382377065

`∑[∑[A152011(n)]-A152011(n)]`
-/

namespace A183119.P6677795802382377065
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152011 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A152011 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183119.P6677795802382377065

namespace A183119

/-- `∑[∑[A152011(n)]-A152011(n)]` -/
def P6677795802382377065.Spec : Prop :=
  ∀ n, P6677795802382377065.a n = A183119 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6677795802382377065.correct : P6677795802382377065.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183119] [A183119.P6677795802382377065.f2, A183119.P6677795802382377065.f1, A183119.P6677795802382377065.a, A183119.P17204924491404100711.a] [A152011, A152011.P9746076011406795181.a]

end A183119

/-! ## A183119.P11228279992620356958

`A090328(n+1)%A153774(n+1)`
-/

namespace A183119.P11228279992620356958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A090328 (n + 1)) (A153774 (n + 1))

end

end A183119.P11228279992620356958

namespace A183119

/-- `A090328(n+1)%A153774(n+1)` -/
def P11228279992620356958.Spec : Prop :=
  ∀ n, P11228279992620356958.a n = A183119 n

end A183119

/-!
# A183120: Magnetic Tower of Hanoi, number of moves of disk number k, generated by a certain algorithm, yielding a "forward moving" non-optimal solution of the [RED ; NEUTRAL ; NEUTRAL] or [NEUTRAL ; NEUTRAL ; BLUE] pre-colored puzzle.

The programs for A183120, the canonical program `A183120.P567255154679092161` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183120 has offset 0).

The definition of A183120 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183120.P18057091498624842451

`ogf((x-x^2-3x^3+x^4+2x^5-4x^6)/(1-4x+2x^2+4x^3-3x^4))`
-/

namespace A183120.P18057091498624842451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1, -3, 1, 2, -4] [1, -4, 2, 4, -3] n

end

end A183120.P18057091498624842451

namespace A183120

/-- `ogf((x-x^2-3x^3+x^4+2x^5-4x^6)/(1-4x+2x^2+4x^3-3x^4))` -/
def P18057091498624842451.Spec : Prop :=
  ∀ n, P18057091498624842451.a n = A183120 n

/-- Found by the tactic `generating_function`. -/
theorem P18057091498624842451.correct : P18057091498624842451.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183120, Nat.add_sub_cancel, A183120.P18057091498624842451.a, A183120.P567255154679092161.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A183120

/-! ## A183120.P567255154679092161

`4*a(n-1)-2*a(n-2)-4*a(n-3)+3*a(n-4)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=7, a(4)=19, a(5)=55, a(6)=159`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183120

/-- `4*a(n-1)-2*a(n-2)-4*a(n-3)+3*a(n-4)` -/
def P567255154679092161.Spec : Prop :=
  ∀ n, P567255154679092161.a n = A183120 n

theorem P567255154679092161.correct : P567255154679092161.Spec := by
  intro n
  simp only [A183120]

end A183120

/-! ## A183120.P18263656446040614608

`Δ[A183121(log2(A011782(n)))]`
-/

namespace A183120.P18263656446040614608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183121 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183120.P18263656446040614608

namespace A183120

/-- `Δ[A183121(log2(A011782(n)))]` -/
def P18263656446040614608.Spec : Prop :=
  ∀ n, P18263656446040614608.a n = A183120 n

end A183120

/-! ## A183120.P13411214005719184844

`record[Δ[A183121(A004523(n))]]`
-/

namespace A183120.P13411214005719184844
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183121 (A004523 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183120.P13411214005719184844

namespace A183120

/-- `record[Δ[A183121(A004523(n))]]` -/
def P13411214005719184844.Spec : Prop :=
  ∀ n, P13411214005719184844.a n = A183120 n

end A183120

/-! ## A183120.P17487809286562306835

`record[Δ[A183121(A005379(n))]]`
-/

namespace A183120.P17487809286562306835
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183121 (A005379 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183120.P17487809286562306835

namespace A183120

/-- `record[Δ[A183121(A005379(n))]]` -/
def P17487809286562306835.Spec : Prop :=
  ∀ n, P17487809286562306835.a n = A183120 n

end A183120

/-! ## A183120.P4642006866095957076

`record[Δ[A183121(A028391(n))]]`
-/

namespace A183120.P4642006866095957076
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183121 (A028391 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183120.P4642006866095957076

namespace A183120

/-- `record[Δ[A183121(A028391(n))]]` -/
def P4642006866095957076.Spec : Prop :=
  ∀ n, P4642006866095957076.a n = A183120 n

end A183120

/-! ## A183120.P12881704069242396304

`record[Δ[A183121(A049472(n))]]`
-/

namespace A183120.P12881704069242396304
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183121 (A049472 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183120.P12881704069242396304

namespace A183120

/-- `record[Δ[A183121(A049472(n))]]` -/
def P12881704069242396304.Spec : Prop :=
  ∀ n, P12881704069242396304.a n = A183120 n

end A183120

/-! ## A183120.P17110896751852619427

`record[Δ[A183121(A183138(n+1))]]`
-/

namespace A183120.P17110896751852619427
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183121 (A183138 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183120.P17110896751852619427

namespace A183120

/-- `record[Δ[A183121(A183138(n+1))]]` -/
def P17110896751852619427.Spec : Prop :=
  ∀ n, P17110896751852619427.a n = A183120 n

end A183120

/-! ## A183120.P5793956108137970090

`A183121(n)-A183121(log2(A011782(n)))`
-/

namespace A183120.P5793956108137970090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183121 n - A183121 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

end

end A183120.P5793956108137970090

namespace A183120

/-- `A183121(n)-A183121(log2(A011782(n)))` -/
def P5793956108137970090.Spec : Prop :=
  ∀ n, P5793956108137970090.a n = A183120 n

end A183120

/-!
# A183121: Magnetic Tower of Hanoi, total number of moves, generated by a certain algorithm, yielding a "forward moving" non-optimal solution of the [RED ; NEUTRAL ; NEUTRAL] or [NEUTRAL ; NEUTRAL ; BLUE] pre-colored puzzle.

The programs for A183121, the canonical program `A183121.P3474302200725983681` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183121 has offset 0).

The definition of A183121 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183121.P3474302200725983681

`ogf((x-x^2-3x^3+x^4+2x^5-4x^6)/(1-5x+6x^2+2x^3-7x^4+3x^5))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183121

/-- `ogf((x-x^2-3x^3+x^4+2x^5-4x^6)/(1-5x+6x^2+2x^3-7x^4+3x^5))` -/
def P3474302200725983681.Spec : Prop :=
  ∀ n, P3474302200725983681.a n = A183121 n

theorem P3474302200725983681.correct : P3474302200725983681.Spec := by
  intro n
  simp only [A183121]

end A183121

/-! ## A183121.P10056443279133338240

`∑[A183120(n)]`
-/

namespace A183121.P10056443279133338240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183121.P10056443279133338240

namespace A183121

/-- `∑[A183120(n)]` -/
def P10056443279133338240.Spec : Prop :=
  ∀ n, P10056443279133338240.a n = A183121 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10056443279133338240.correct : P10056443279133338240.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183121, Nat.add_sub_cancel, A183121.P10056443279133338240.f1, A183121.P10056443279133338240.a, A183121.P3474302200725983681.a, A183120, A183120.P567255154679092161.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, -1, -3, 1, 2, -4] [1, -5, 6, 2, -7, 3] [1] [1, -5, 6, 2, -7, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A183121

/-! ## A183121.P4517865161962128874

`∑{d}[A000079(n), A183120(log2(#))]`
-/

namespace A183121.P4517865161962128874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A183120 (SequenceMachineLib.roundAway (Real.logb 2 (d : ℝ))).toNat

end

end A183121.P4517865161962128874

namespace A183121

/-- `∑{d}[A000079(n), A183120(log2(#))]` -/
def P4517865161962128874.Spec : Prop :=
  ∀ n, P4517865161962128874.a n = A183121 n

end A183121

/-!
# A183122: Magnetic Tower of Hanoi, number of moves of disk number k, generated by a certain algorithm, yielding a "forward moving" non-optimal solution of the [NEUTRAL ; NEUTRAL ; NEUTRAL] pre-colored puzzle.

The programs for A183122, the canonical program `A183122.P15113777353597004259` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183122 has offset 0).

The definition of A183122 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183122.P1432249806821116233

`ogf((x-3x^3-2x^4-2x^5-4x^6)/(1-3x-x^2+3x^3))`
-/

namespace A183122.P1432249806821116233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, -3, -2, -2, -4] [1, -3, -1, 3] n

end

end A183122.P1432249806821116233

namespace A183122

/-- `ogf((x-3x^3-2x^4-2x^5-4x^6)/(1-3x-x^2+3x^3))` -/
def P1432249806821116233.Spec : Prop :=
  ∀ n, P1432249806821116233.a n = A183122 n

/-- Found by the tactic `generating_function`. -/
theorem P1432249806821116233.correct : P1432249806821116233.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183122, Nat.add_sub_cancel, A183122.P1432249806821116233.a, A183122.P15113777353597004259.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A183122

/-! ## A183122.P15113777353597004259

`3*a(n-1)+a(n-2)-3*a(n-3)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=7, a(4)=19, a(5)=53, a(6)=153`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183122

/-- `3*a(n-1)+a(n-2)-3*a(n-3)` -/
def P15113777353597004259.Spec : Prop :=
  ∀ n, P15113777353597004259.a n = A183122 n

theorem P15113777353597004259.correct : P15113777353597004259.Spec := by
  intro n
  simp only [A183122]

end A183122

/-! ## A183122.P15517948864186167075

`Δ[A183123(log2(A011782(n)))]`
-/

namespace A183122.P15517948864186167075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183123 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183122.P15517948864186167075

namespace A183122

/-- `Δ[A183123(log2(A011782(n)))]` -/
def P15517948864186167075.Spec : Prop :=
  ∀ n, P15517948864186167075.a n = A183122 n

end A183122

/-! ## A183122.P16480266155913922325

`record[Δ[A183123(A004523(n))]]`
-/

namespace A183122.P16480266155913922325
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183123 (A004523 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183122.P16480266155913922325

namespace A183122

/-- `record[Δ[A183123(A004523(n))]]` -/
def P16480266155913922325.Spec : Prop :=
  ∀ n, P16480266155913922325.a n = A183122 n

end A183122

/-! ## A183122.P10704798222954215279

`record[Δ[A183123(A005379(n))]]`
-/

namespace A183122.P10704798222954215279
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183123 (A005379 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183122.P10704798222954215279

namespace A183122

/-- `record[Δ[A183123(A005379(n))]]` -/
def P10704798222954215279.Spec : Prop :=
  ∀ n, P10704798222954215279.a n = A183122 n

end A183122

/-! ## A183122.P4064290819673505948

`record[Δ[A183123(A028391(n))]]`
-/

namespace A183122.P4064290819673505948
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183123 (A028391 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183122.P4064290819673505948

namespace A183122

/-- `record[Δ[A183123(A028391(n))]]` -/
def P4064290819673505948.Spec : Prop :=
  ∀ n, P4064290819673505948.a n = A183122 n

end A183122

/-! ## A183122.P7770973179417177048

`record[Δ[A183123(A049472(n))]]`
-/

namespace A183122.P7770973179417177048
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183123 (A049472 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183122.P7770973179417177048

namespace A183122

/-- `record[Δ[A183123(A049472(n))]]` -/
def P7770973179417177048.Spec : Prop :=
  ∀ n, P7770973179417177048.a n = A183122 n

end A183122

/-! ## A183122.P10092211293860899083

`record[Δ[A183123(A183138(n+1))]]`
-/

namespace A183122.P10092211293860899083
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183123 (A183138 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183122.P10092211293860899083

namespace A183122

/-- `record[Δ[A183123(A183138(n+1))]]` -/
def P10092211293860899083.Spec : Prop :=
  ∀ n, P10092211293860899083.a n = A183122 n

end A183122

/-! ## A183122.P6259408477180955321

`A183123(n)-A183123(log2(A011782(n)))`
-/

namespace A183122.P6259408477180955321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183123 n - A183123 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

end

end A183122.P6259408477180955321

namespace A183122

/-- `A183123(n)-A183123(log2(A011782(n)))` -/
def P6259408477180955321.Spec : Prop :=
  ∀ n, P6259408477180955321.a n = A183122 n

end A183122

/-!
# A183123: Magnetic Tower of Hanoi, total number of moves, generated by a certain algorithm, yielding a "forward moving" non-optimal solution of the [NEUTRAL ; NEUTRAL ; NEUTRAL] pre-colored puzzle.

The programs for A183123, the canonical program `A183123.P9336656746788519640` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183123 has offset 0).

The definition of A183123 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183123.P6008052534223256275

`ogf((x-3x^3-2x^4-2x^5-4x^6)/(1-4x+2x^2+4x^3-3x^4))`
-/

namespace A183123.P6008052534223256275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, -3, -2, -2, -4] [1, -4, 2, 4, -3] n

end

end A183123.P6008052534223256275

namespace A183123

/-- `ogf((x-3x^3-2x^4-2x^5-4x^6)/(1-4x+2x^2+4x^3-3x^4))` -/
def P6008052534223256275.Spec : Prop :=
  ∀ n, P6008052534223256275.a n = A183123 n

/-- Found by the tactic `generating_function`. -/
theorem P6008052534223256275.correct : P6008052534223256275.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183123, Nat.add_sub_cancel, A183123.P6008052534223256275.a, A183123.P9336656746788519640.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A183123

/-! ## A183123.P9336656746788519640

`4*a(n-1)-2*a(n-2)-4*a(n-3)+3*a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=11, a(4)=30, a(5)=83, a(6)=236`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183123

/-- `4*a(n-1)-2*a(n-2)-4*a(n-3)+3*a(n-4)` -/
def P9336656746788519640.Spec : Prop :=
  ∀ n, P9336656746788519640.a n = A183123 n

theorem P9336656746788519640.correct : P9336656746788519640.Spec := by
  intro n
  simp only [A183123]

end A183123

/-! ## A183123.P7921325025657020739

`∑[A183122(n)]`
-/

namespace A183123.P7921325025657020739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183122 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183123.P7921325025657020739

namespace A183123

/-- `∑[A183122(n)]` -/
def P7921325025657020739.Spec : Prop :=
  ∀ n, P7921325025657020739.a n = A183123 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7921325025657020739.correct : P7921325025657020739.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183123] [A183123.P7921325025657020739.f1, A183123.P7921325025657020739.a, A183123.P9336656746788519640.a] [A183122, A183122.P15113777353597004259.a]

end A183123

/-! ## A183123.P618412688435342846

`∑{d}[A000079(n), A183122(val(#, 2))]`
-/

namespace A183123.P618412688435342846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A183122 (SequenceMachineLib.valuation d 2)

end

end A183123.P618412688435342846

namespace A183123

/-- `∑{d}[A000079(n), A183122(val(#, 2))]` -/
def P618412688435342846.Spec : Prop :=
  ∀ n, P618412688435342846.a n = A183123 n

end A183123

/-! ## A183123.P7484800668416763291

`∑{d}[A000079(n), A183122(A001222(#))]`
-/

namespace A183123.P7484800668416763291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A183122 (A001222 d).toNat

end

end A183123.P7484800668416763291

namespace A183123

/-- `∑{d}[A000079(n), A183122(A001222(#))]` -/
def P7484800668416763291.Spec : Prop :=
  ∀ n, P7484800668416763291.a n = A183123 n

end A183123

/-!
# A183124: Magnetic Tower of Hanoi, number of moves of disk number n, generated by a certain algorithm, yielding a "forward moving" non-optimal solution of the [NEUTRAL ; NEUTRAL ; NEUTRAL] pre-colored puzzle.

The programs for A183124, the canonical program `A183124.P9312552594436839173` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183124 has offset 0).

The definition of A183124 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183124.P9312552594436839173

`ogf((x-x^2-3x^3+x^4-2x^6-4x^8)/(1-4x+2x^2+4x^3-3x^4))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183124

/-- `ogf((x-x^2-3x^3+x^4-2x^6-4x^8)/(1-4x+2x^2+4x^3-3x^4))` -/
def P9312552594436839173.Spec : Prop :=
  ∀ n, P9312552594436839173.a n = A183124 n

theorem P9312552594436839173.correct : P9312552594436839173.Spec := by
  intro n
  simp only [A183124]

end A183124

/-! ## A183124.P14146169498028730573

`Δ[A183125(log2(A011782(n)))]`
-/

namespace A183124.P14146169498028730573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183125 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183124.P14146169498028730573

namespace A183124

/-- `Δ[A183125(log2(A011782(n)))]` -/
def P14146169498028730573.Spec : Prop :=
  ∀ n, P14146169498028730573.a n = A183124 n

end A183124

/-! ## A183124.P2042969361109077500

`record[Δ[A183125(A004523(n))]]`
-/

namespace A183124.P2042969361109077500
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183125 (A004523 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183124.P2042969361109077500

namespace A183124

/-- `record[Δ[A183125(A004523(n))]]` -/
def P2042969361109077500.Spec : Prop :=
  ∀ n, P2042969361109077500.a n = A183124 n

end A183124

/-! ## A183124.P7452555038545701684

`record[Δ[A183125(A004524(n))]]`
-/

namespace A183124.P7452555038545701684
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183125 (A004524 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183124.P7452555038545701684

namespace A183124

/-- `record[Δ[A183125(A004524(n))]]` -/
def P7452555038545701684.Spec : Prop :=
  ∀ n, P7452555038545701684.a n = A183124 n

end A183124

/-! ## A183124.P187122980563026583

`record[Δ[A183125(A004526(n))]]`
-/

namespace A183124.P187122980563026583
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183125 (A004526 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183124.P187122980563026583

namespace A183124

/-- `record[Δ[A183125(A004526(n))]]` -/
def P187122980563026583.Spec : Prop :=
  ∀ n, P187122980563026583.a n = A183124 n

end A183124

/-! ## A183124.P8586843182217621557

`record[Δ[A183125(A005379(n))]]`
-/

namespace A183124.P8586843182217621557
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183125 (A005379 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183124.P8586843182217621557

namespace A183124

/-- `record[Δ[A183125(A005379(n))]]` -/
def P8586843182217621557.Spec : Prop :=
  ∀ n, P8586843182217621557.a n = A183124 n

end A183124

/-! ## A183124.P2369312223370802181

`record[Δ[A183125(A183138(n+1))]]`
-/

namespace A183124.P2369312223370802181
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183125 (A183138 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183124.P2369312223370802181

namespace A183124

/-- `record[Δ[A183125(A183138(n+1))]]` -/
def P2369312223370802181.Spec : Prop :=
  ∀ n, P2369312223370802181.a n = A183124 n

end A183124

/-! ## A183124.P9837721170417401223

`A183125(n)-A183125(log2(A011782(n)))`
-/

namespace A183124.P9837721170417401223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183125 n - A183125 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

end

end A183124.P9837721170417401223

namespace A183124

/-- `A183125(n)-A183125(log2(A011782(n)))` -/
def P9837721170417401223.Spec : Prop :=
  ∀ n, P9837721170417401223.a n = A183124 n

end A183124

/-! ## A183124.P1714507795917341806

`record[Δ[A183125(A002262(n))]]`
-/

namespace A183124.P1714507795917341806
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183125 (A002262 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183124.P1714507795917341806

namespace A183124

/-- `record[Δ[A183125(A002262(n))]]` -/
def P1714507795917341806.Spec : Prop :=
  ∀ n, P1714507795917341806.a n = A183124 n

end A183124

/-!
# A183125: Magnetic Tower of Hanoi, total number of moves, generated by a certain algorithm, yielding a "forward moving" non-optimal solution of the [NEUTRAL ; NEUTRAL ; NEUTRAL] pre-colored puzzle.

The programs for A183125, the canonical program `A183125.P9250948175259421873` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183125 has offset 0).

The definition of A183125 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183125.P9250948175259421873

`ogf((x-x^2-3x^3+x^4-2x^6-4x^8)/(1-5x+6x^2+2x^3-7x^4+3x^5))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183125

/-- `ogf((x-x^2-3x^3+x^4-2x^6-4x^8)/(1-5x+6x^2+2x^3-7x^4+3x^5))` -/
def P9250948175259421873.Spec : Prop :=
  ∀ n, P9250948175259421873.a n = A183125 n

theorem P9250948175259421873.correct : P9250948175259421873.Spec := by
  intro n
  simp only [A183125]

end A183125

/-! ## A183125.P17813038171217984157

`∑[A183124(n)]`
-/

namespace A183125.P17813038171217984157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183125.P17813038171217984157

namespace A183125

/-- `∑[A183124(n)]` -/
def P17813038171217984157.Spec : Prop :=
  ∀ n, P17813038171217984157.a n = A183125 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17813038171217984157.correct : P17813038171217984157.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183125, Nat.add_sub_cancel, A183125.P17813038171217984157.f1, A183125.P17813038171217984157.a, A183125.P9250948175259421873.a, A183124, A183124.P9312552594436839173.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 1, -1, -3, 1, 0, -2, 0, -4] [1, -5, 6, 2, -7, 3] [1] [1, -5, 6, 2, -7, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 1, -1, -3, 1, 0, -2, 0, -4] [1, -4, 2, 4, -3] [1] [1, -4, 2, 4, -3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A183125

/-! ## A183125.P9847149914706291366

`A183124(n)+a(A023443(n))` with `a(0)=0`
-/

namespace A183125.P9847149914706291366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A183124 n + a (A023443 n).toNat

end

end A183125.P9847149914706291366

namespace A183125

/-- `A183124(n)+a(A023443(n))` -/
def P9847149914706291366.Spec : Prop :=
  ∀ n, P9847149914706291366.a n = A183125 n

end A183125

/-! ## A183125.P9030648235878891548

`a(n-1)+A057427(n)*A183124(n)` with `a(0)=0`
-/

namespace A183125.P9030648235878891548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + A057427 n * A183124 n

end

end A183125.P9030648235878891548

namespace A183125

/-- `a(n-1)+A057427(n)*A183124(n)` -/
def P9030648235878891548.Spec : Prop :=
  ∀ n, P9030648235878891548.a n = A183125 n

end A183125

/-! ## A183125.P13412335623197432296

`∑{d}[A000079(n), A183124(log2(#))]`
-/

namespace A183125.P13412335623197432296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A183124 (SequenceMachineLib.roundAway (Real.logb 2 (d : ℝ))).toNat

end

end A183125.P13412335623197432296

namespace A183125

/-- `∑{d}[A000079(n), A183124(log2(#))]` -/
def P13412335623197432296.Spec : Prop :=
  ∀ n, P13412335623197432296.a n = A183125 n

end A183125

/-!
# A183126: Toothpick sequence with toothpicks connected by their endpoints.

The programs for A183126, the canonical program `A183126.P13932271397595957484` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183126 has offset 0).

The definition of A183126 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183126.P13932271397595957484

`record[A160410(A142150(n))+A004273(n)]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A183126

/-- `record[A160410(A142150(n))+A004273(n)]` -/
def P13932271397595957484.Spec : Prop :=
  ∀ n, P13932271397595957484.a n = A183126 n

theorem P13932271397595957484.correct : P13932271397595957484.Spec := by
  intro n
  simp only [A183126]

end A183126

/-! ## A183126.P4620738932840030039

`∑[A183127(n)]`
-/

namespace A183126.P4620738932840030039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183127 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183126.P4620738932840030039

namespace A183126

/-- `∑[A183127(n)]` -/
def P4620738932840030039.Spec : Prop :=
  ∀ n, P4620738932840030039.a n = A183126 n

end A183126

/-! ## A183126.P9392464095396269124

`a(n-1)+A183127(n)+A000038(n)` with `a(0)=0`
-/

namespace A183126.P9392464095396269124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (A183127 n + A000038 n)

end

end A183126.P9392464095396269124

namespace A183126

/-- `a(n-1)+A183127(n)+A000038(n)` -/
def P9392464095396269124.Spec : Prop :=
  ∀ n, P9392464095396269124.a n = A183126 n

end A183126

/-! ## A183126.P15246840991275831304

`a(n-1)+A183127(n)%A001105(n)` with `a(0)=0`
-/

namespace A183126.P15246840991275831304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + Int.tmod (A183127 n) (A001105 n)

end

end A183126.P15246840991275831304

namespace A183126

/-- `a(n-1)+A183127(n)%A001105(n)` -/
def P15246840991275831304.Spec : Prop :=
  ∀ n, P15246840991275831304.a n = A183126 n

end A183126

/-! ## A183126.P8382841288079530507

`A183127(n)+a(A025581(A000124(n)))` with `a(0)=0`
-/

namespace A183126.P8382841288079530507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A183127 n + a (A025581 (A000124 n).toNat).toNat

end

end A183126.P8382841288079530507

namespace A183126

/-- `A183127(n)+a(A025581(A000124(n)))` -/
def P8382841288079530507.Spec : Prop :=
  ∀ n, P8382841288079530507.a n = A183126 n

end A183126

/-!
# A183127: Number of toothpicks added at n-th stage to the toothpick structure of A183126.

The programs for A183127, there is no canonical definition to state claims against.
-/

/-! ## A183127.P1323474412546874281

`Δ[A183126(log2(ceil(2^(n-1))))]`
-/

namespace A183127.P1323474412546874281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183126 (SequenceMachineLib.roundAway (Real.logb 2 (⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183127.P1323474412546874281

/-!
# A183128: G.f.: A(x) = exp( Sum_{n>=1} [Sum_{k>=0} C(n+k-1,k)^(k^2+1)*x^k]*x^n/n ).

The programs for A183128, there is no canonical definition to state claims against.
-/

/-! ## A183128.P11041626686528938959

`a(n-1)!+11` with `a(0)=1, a(1)=1, a(2)=2, a(3)=5`
-/

namespace A183128.P11041626686528938959
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 5] fun n a =>
  Nat.factorial (a (n - 1)) + 11

end

end A183128.P11041626686528938959

/-!
# A183129: G.f.: A(x) = exp( Sum_{n>=1} [Sum_{k>=0} C(n+k-1,k)^(k^2+k)*x^k]*x^n/n ).

The programs for A183129, there is no canonical definition to state claims against.
-/

/-! ## A183129.P16116232825497094780

`floor(2^a(n-1)^(4/3))` with `a(0)=1, a(1)=1`
-/

namespace A183129.P16116232825497094780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ⌊(2 : ℝ) ^ ((a (n - 1) : ℝ) ^ ((4 : ℚ) / 3 : ℝ))⌋

end

end A183129.P16116232825497094780

/-!
# A183130: a(n) = Sum_{k=0..n-1} n*C(n-1,k)^(k^2+k)/(n-k).

The programs for A183130, the canonical program `A183130.P15078063995690650091` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183130 has offset 1).

The definition of A183130 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183130.P15078063995690650091

`∑{#}[n, C(n+1, #)*C(n, #)^(#²+#-1)]`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183130

/-- `∑{#}[n, C(n+1, #)*C(n, #)^(#²+#-1)]` -/
def P15078063995690650091.Spec : Prop :=
  ∀ n, P15078063995690650091.a n = (A183130 (n + 1) : ℚ)

end A183130

/-! ## A183130.P9429263119718200001

`∑{#}[n, (n+1)*C(n, #)^(#²+#)/(n+1-#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A183130.P9429263119718200001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((n + 1) * Nat.choose n k ^ (k ^ 2 + k) : ℚ) / ((n + 1 : ℤ) - (k : ℤ) : ℚ)

end

end A183130.P9429263119718200001

namespace A183130

/-- `∑{#}[n, (n+1)*C(n, #)^(#²+#)/(n+1-#)]` -/
def P9429263119718200001.Spec : Prop :=
  ∀ n, P9429263119718200001.a n = (A183130 (n + 1) : ℚ)

end A183130

/-!
# A183134: Square array A(n,k) by antidiagonals. A(n,k) is the number of length 2n k-ary words (n,k>=0), either empty or beginning with the first character of the alphabet, that can be built by repeatedly inserting doublets into the initially empty word.

The programs for A183134, there is no canonical definition to state claims against.
-/

/-! ## A183134.P10104822130778467129

`A002487(8*A289481(n))`
-/

namespace A183134.P10104822130778467129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (8 * A289481 n).toNat

end

end A183134.P10104822130778467129

/-! ## A183134.P16789064574391378644

`A283976(8*A289481(n))`
-/

namespace A183134.P16789064574391378644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283976 (8 * A289481 n).toNat

end

end A183134.P16789064574391378644

/-! ## A183134.P5766166421402817668

`A283977(8*A289481(n))`
-/

namespace A183134.P5766166421402817668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283977 (8 * A289481 n).toNat

end

end A183134.P5766166421402817668

/-! ## A183134.P8972316814501006557

`A318557(n)+A044941(A008958(n))`
-/

namespace A183134.P8972316814501006557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318557 n + A044941 (A008958 n).toNat

end

end A183134.P8972316814501006557

/-! ## A183134.P9385958267219092087

`A164092(A289481(n))`
-/

namespace A183134.P9385958267219092087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164092 (A289481 n).toNat

end

end A183134.P9385958267219092087

/-!
# A183135: Square array A(n,k) by antidiagonals. A(n,k) is the number of length 2n k-ary words (n,k>=0) that can be built by repeatedly inserting doublets into the initially empty word.

The programs for A183135, there is no canonical definition to state claims against.
-/

/-! ## A183135.P17630136302642794822

`gcd(A025581(n), A322280(n))*A183134(n)`
-/

namespace A183135.P17630136302642794822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A025581 n) (A322280 n) : ℤ) * A183134 n

end

end A183135.P17630136302642794822

/-! ## A183135.P8857011025397354394

`A294042(A135382(n+1))%record[xor(3, n)]`
-/

namespace A183135.P8857011025397354394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A294042 (A135382 (n + 1)).toNat) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ)

end

end A183135.P8857011025397354394

/-! ## A183135.P762405969073158294

`A305933(A343095(n))`
-/

namespace A183135.P762405969073158294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305933 (A343095 n).toNat

end

end A183135.P762405969073158294

/-!
# A183136: a(n) = [1/r]+[2/r]+...+[n/r], where r = golden ratio = (1+sqrt(5))/2 and []=floor.

The programs for A183136, the canonical program `A183136.P9318080522064298672` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183136 has offset 1).

The definition of A183136 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183136.P2913058243063836959

`∑[floor((1+n)/ϕ)]`
-/

namespace A183136.P2913058243063836959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) / Real.goldenRatio⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183136.P2913058243063836959

namespace A183136

/-- `∑[floor((1+n)/ϕ)]` -/
def P2913058243063836959.Spec : Prop :=
  ∀ n, P2913058243063836959.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P9318080522064298672

`∑[n-a(a(n-1))]` with `a(0)=0`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183136

/-- `∑[n-a(a(n-1))]` -/
def P9318080522064298672.Spec : Prop :=
  ∀ n, P9318080522064298672.a n = A183136 (n + 1)

theorem P9318080522064298672.correct : P9318080522064298672.Spec := by
  intro n
  simp only [A183136, Nat.add_sub_cancel]

end A183136

/-! ## A183136.P4575231436478725852

`abs(∑[ceil(xor(n, -1)/ϕ)])`
-/

namespace A183136.P4575231436478725852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.xor (n : ℤ) (-1) : ℝ) / Real.goldenRatio⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A183136.P4575231436478725852

namespace A183136

/-- `abs(∑[ceil(xor(n, -1)/ϕ)])` -/
def P4575231436478725852.Spec : Prop :=
  ∀ n, P4575231436478725852.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P14738233764670484653

`-∑[ceil(xor(n, -1)/ϕ)]`
-/

namespace A183136.P14738233764670484653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.xor (n : ℤ) (-1) : ℝ) / Real.goldenRatio⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A183136.P14738233764670484653

namespace A183136

/-- `-∑[ceil(xor(n, -1)/ϕ)]` -/
def P14738233764670484653.Spec : Prop :=
  ∀ n, P14738233764670484653.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P3967956026849725439

`∑[comp[floor(ϕ*n)]]%∑[n+1]`
-/

namespace A183136.P3967956026849725439
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n : ℝ)⌋

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (∑ j ∈ Finset.range (n + 1), f3 j)

end

end A183136.P3967956026849725439

namespace A183136

/-- `∑[comp[floor(ϕ*n)]]%∑[n+1]` -/
def P3967956026849725439.Spec : Prop :=
  ∀ n, (P3967956026849725439.a n : ℤ) = A183136 (n + 1)

end A183136

/-! ## A183136.P11870409449037659348

`floor(a(n-1)+(n+1)/ϕ)` with `a(0)=0`
-/

namespace A183136.P11870409449037659348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(a (n - 1) : ℝ) + (n + 1 : ℝ) / Real.goldenRatio⌋

end

end A183136.P11870409449037659348

namespace A183136

/-- `floor(a(n-1)+(n+1)/ϕ)` -/
def P11870409449037659348.Spec : Prop :=
  ∀ n, P11870409449037659348.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P9462709584752372588

`∑[floor(ϕ*(n+1))]-C(n+2, 2)`
-/

namespace A183136.P9462709584752372588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (Nat.choose (n + 2) 2 : ℤ)

end

end A183136.P9462709584752372588

namespace A183136

/-- `∑[floor(ϕ*(n+1))]-C(n+2, 2)` -/
def P9462709584752372588.Spec : Prop :=
  ∀ n, P9462709584752372588.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P6457980799885986576

`a(n-1)+floor((n+1)*(ϕ-1))` with `a(0)=0`
-/

namespace A183136.P6457980799885986576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + ⌊(n + 1 : ℝ) * (Real.goldenRatio - 1)⌋

end

end A183136.P6457980799885986576

namespace A183136

/-- `a(n-1)+floor((n+1)*(ϕ-1))` -/
def P6457980799885986576.Spec : Prop :=
  ∀ n, P6457980799885986576.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P18394626528321857316

`A385177(n+1)-(n+1)`
-/

namespace A183136.P18394626528321857316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385177 (n + 1) - (n + 1 : ℤ)

end

end A183136.P18394626528321857316

namespace A183136

/-- `A385177(n+1)-(n+1)` -/
def P18394626528321857316.Spec : Prop :=
  ∀ n, P18394626528321857316.a n = A183136 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18394626528321857316.correct : P18394626528321857316.Spec := by
  intro n
  simp only [A183136, Nat.add_sub_cancel, A183136.P18394626528321857316.a, A183136.P9318080522064298672.f1, A183136.P9318080522064298672.a, A385177, A385177.P2434834977820488632.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A183136

/-! ## A183136.P5151791140229723455

`A054347(n+1)-∑[n+1]`
-/

namespace A183136.P5151791140229723455
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054347 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A183136.P5151791140229723455

namespace A183136

/-- `A054347(n+1)-∑[n+1]` -/
def P5151791140229723455.Spec : Prop :=
  ∀ n, P5151791140229723455.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P4918632198165272859

`∑[A003622(n+1)]-(n+1)²`
-/

namespace A183136.P4918632198165272859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 1) ^ 2 : ℤ)

end

end A183136.P4918632198165272859

namespace A183136

/-- `∑[A003622(n+1)]-(n+1)²` -/
def P4918632198165272859.Spec : Prop :=
  ∀ n, P4918632198165272859.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P3765060384094326415

`(n+1)²-∑[A249115(n+1)]`
-/

namespace A183136.P3765060384094326415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249115 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183136.P3765060384094326415

namespace A183136

/-- `(n+1)²-∑[A249115(n+1)]` -/
def P3765060384094326415.Spec : Prop :=
  ∀ n, P3765060384094326415.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P10075047489736668751

`A194126(n+1)-A028387(n)`
-/

namespace A183136.P10075047489736668751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194126 (n + 1) - A028387 n

end

end A183136.P10075047489736668751

namespace A183136

/-- `A194126(n+1)-A028387(n)` -/
def P10075047489736668751.Spec : Prop :=
  ∀ n, P10075047489736668751.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P17323953263920565504

`A054066(n+1)-A283968(n)`
-/

namespace A183136.P17323953263920565504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054066 (n + 1) - A283968 n

end

end A183136.P17323953263920565504

namespace A183136

/-- `A054066(n+1)-A283968(n)` -/
def P17323953263920565504.Spec : Prop :=
  ∀ n, P17323953263920565504.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P3338387293994692860

`A283733(n)-A372231(n+1)`
-/

namespace A183136.P3338387293994692860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283733 n - A372231 (n + 1)

end

end A183136.P3338387293994692860

namespace A183136

/-- `A283733(n)-A372231(n+1)` -/
def P3338387293994692860.Spec : Prop :=
  ∀ n, P3338387293994692860.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P10678850991104231271

`A088207(n+1)-A002378(n+1)`
-/

namespace A183136.P10678850991104231271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088207 (n + 1) - A002378 (n + 1)

end

end A183136.P10678850991104231271

namespace A183136

/-- `A088207(n+1)-A002378(n+1)` -/
def P10678850991104231271.Spec : Prop :=
  ∀ n, P10678850991104231271.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P6203814351109170711

`A088207(n+1)-(A000217(n+1)+A000217(n+1))`
-/

namespace A183136.P6203814351109170711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088207 (n + 1) - (A000217 (n + 1) + A000217 (n + 1))

end

end A183136.P6203814351109170711

namespace A183136

/-- `A088207(n+1)-(A000217(n+1)+A000217(n+1))` -/
def P6203814351109170711.Spec : Prop :=
  ∀ n, P6203814351109170711.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P8066907672918200922

`A054347(n+1)+A054347(n+1)-A088207(n+1)`
-/

namespace A183136.P8066907672918200922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054347 (n + 1) + A054347 (n + 1) - A088207 (n + 1)

end

end A183136.P8066907672918200922

namespace A183136

/-- `A054347(n+1)+A054347(n+1)-A088207(n+1)` -/
def P8066907672918200922.Spec : Prop :=
  ∀ n, P8066907672918200922.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P13325500019408324037

`A255977(n+2)-(n+2)`
-/

namespace A183136.P13325500019408324037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255977 (n + 2) - (n + 2 : ℤ)

end

end A183136.P13325500019408324037

namespace A183136

/-- `A255977(n+2)-(n+2)` -/
def P13325500019408324037.Spec : Prop :=
  ∀ n, P13325500019408324037.a n = A183136 (n + 1)

end A183136

/-! ## A183136.P13890172772696605142

`eq[1, A107638(n+1)]`
-/

namespace A183136.P13890172772696605142
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107638 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A183136.P13890172772696605142

namespace A183136

/-- `eq[1, A107638(n+1)]` -/
def P13890172772696605142.Spec : Prop :=
  ∀ n, (P13890172772696605142.a n : ℤ) = A183136 (n + 1)

end A183136

/-!
# A183137: a(n) = [1/s] + [2/s] + ... + [n/s], where s = (golden ratio)^2 = (3+sqrt(5))/2 and [] = floor.

The programs for A183137, there is no canonical definition to state claims against.
-/

/-! ## A183137.P9931373149344152848

`∑[floor((1+n)/ϕ²)]`
-/

namespace A183137.P9931373149344152848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) / Real.goldenRatio ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183137.P9931373149344152848

/-! ## A183137.P15097357541496714184

`∑[floor((n-a(n-1))/ϕ)]` with `a(0)=0`
-/

namespace A183137.P15097357541496714184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  ⌊((n : ℤ) - f1 (n - 1) : ℝ) / Real.goldenRatio⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183137.P15097357541496714184

/-! ## A183137.P1119999594825941569

`abs(∑[ceil(xor(n, -1)/ϕ)+n])`
-/

namespace A183137.P1119999594825941569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.xor (n : ℤ) (-1) : ℝ) / Real.goldenRatio⌉ + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A183137.P1119999594825941569

/-! ## A183137.P18203315419522045879

`∑[ceil(xor(n, -1)/ϕ)]+∑[n]`
-/

namespace A183137.P18203315419522045879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.xor (n : ℤ) (-1) : ℝ) / Real.goldenRatio⌉

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A183137.P18203315419522045879

/-! ## A183137.P18280861579386639661

`∑[n]-∑[ceil(n/(acot(n)+ϕ))]`
-/

namespace A183137.P18280861579386639661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / (SequenceMachineLib.acot (n : ℝ) + Real.goldenRatio)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A183137.P18280861579386639661

/-! ## A183137.P11430074633818300637

`(n+1)²%∑[floor(ϕ*(n+1))]`
-/

namespace A183137.P11430074633818300637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n + 1) ^ 2 : ℤ) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A183137.P11430074633818300637

/-! ## A183137.P6929795648275553551

`∑[n]-∑[n-a(a(n-1))]` with `a(0)=0`
-/

namespace A183137.P6929795648275553551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  (n : ℤ) - f2 (f2 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A183137.P6929795648275553551

/-! ## A183137.P15290104451134731618

`floor(a(n-1)+(n+1)/ϕ²)` with `a(0)=0`
-/

namespace A183137.P15290104451134731618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(a (n - 1) : ℝ) + (n + 1 : ℝ) / Real.goldenRatio ^ 2⌋

end

end A183137.P15290104451134731618

/-! ## A183137.P10281506138716977215

`C(n+1, 2)-∑[floor((n+1)/ϕ)]`
-/

namespace A183137.P10281506138716977215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.goldenRatio⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183137.P10281506138716977215

/-! ## A183137.P15285486506788362190

`a(n-1)+floor((n+1)/(ϕ+1))` with `a(0)=0`
-/

namespace A183137.P15285486506788362190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + ⌊(n + 1 : ℝ) / (Real.goldenRatio + 1)⌋

end

end A183137.P15285486506788362190

/-!
# A183138: a(n) = floor(n/(2+sqrt(2))).

The programs for A183138, the canonical program `A183138.P3528231843107441536` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183138 has offset 1).

The definition of A183138 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((n+1)/(2+sqrt(2)))` (program `A183138.P3528231843107441536`, by `A183138.P3528231843107441536.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A183138.P3528231843107441536

`floor((n+1)/(2+sqrt(2)))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183138

/-- `floor((n+1)/(2+sqrt(2)))` -/
def P3528231843107441536.Spec : Prop :=
  ∀ n, P3528231843107441536.a n = A183138 (n + 1)

theorem P3528231843107441536.correct : P3528231843107441536.Spec := by
  intro n
  simp only [A183138, Nat.add_sub_cancel]

end A183138

/-! ## A183138.P15414860783432863581

`1-ceil(sqrt(∑[or(1, n)]))+n`
-/

namespace A183138.P15414860783432863581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ⌈Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌉ + (n : ℤ)

end

end A183138.P15414860783432863581

namespace A183138

/-- `1-ceil(sqrt(∑[or(1, n)]))+n` -/
def P15414860783432863581.Spec : Prop :=
  ∀ n, P15414860783432863581.a n = A183138 (n + 1)

end A183138

/-! ## A183138.P8020201789813577259

`n-(ceil(sqrt(∑[or(1, n)]))-1)`
-/

namespace A183138.P8020201789813577259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (⌈Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌉ - 1)

end

end A183138.P8020201789813577259

namespace A183138

/-- `n-(ceil(sqrt(∑[or(1, n)]))-1)` -/
def P8020201789813577259.Spec : Prop :=
  ∀ n, P8020201789813577259.a n = A183138 (n + 1)

end A183138

/-! ## A183138.P3095736123761299396

`(n+1)%ceil(sqrt(∑[or(1, n)]))`
-/

namespace A183138.P3095736123761299396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) ⌈Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌉

end

end A183138.P3095736123761299396

namespace A183138

/-- `(n+1)%ceil(sqrt(∑[or(1, n)]))` -/
def P3095736123761299396.Spec : Prop :=
  ∀ n, P3095736123761299396.a n = A183138 (n + 1)

end A183138

/-! ## A183138.P656848724543217326

`fp[fp[n-(n+1)/sqrt(2)]]`
-/

namespace A183138.P656848724543217326
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) - (n + 1 : ℝ) / Real.sqrt (2 : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A183138.P656848724543217326

namespace A183138

/-- `fp[fp[n-(n+1)/sqrt(2)]]` -/
def P656848724543217326.Spec : Prop :=
  ∀ n, (P656848724543217326.a n : ℤ) = A183138 (n + 1)

end A183138

/-! ## A183138.P1378949505944901643

`n-floor(sqrt(∑[n%2+n]))`
-/

namespace A183138.P1378949505944901643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.sqrt (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)

end

end A183138.P1378949505944901643

namespace A183138

/-- `n-floor(sqrt(∑[n%2+n]))` -/
def P1378949505944901643.Spec : Prop :=
  ∀ n, P1378949505944901643.a n = A183138 (n + 1)

end A183138

/-! ## A183138.P10170414154264886162

`floor(xor(n, -1)/sqrt(2))-xor(n, -1)`
-/

namespace A183138.P10170414154264886162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.xor (n : ℤ) (-1) : ℝ) / Real.sqrt (2 : ℝ)⌋ - Int.xor (n : ℤ) (-1)

end

end A183138.P10170414154264886162

namespace A183138

/-- `floor(xor(n, -1)/sqrt(2))-xor(n, -1)` -/
def P10170414154264886162.Spec : Prop :=
  ∀ n, P10170414154264886162.a n = A183138 (n + 1)

end A183138

/-! ## A183138.P15612200606646355698

`fp[(n+1)*sqrt(2)+2*n+1]`
-/

namespace A183138.P15612200606646355698
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * Real.sqrt (2 : ℝ) + (2 * n + 1 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A183138.P15612200606646355698

namespace A183138

/-- `fp[(n+1)*sqrt(2)+2*n+1]` -/
def P15612200606646355698.Spec : Prop :=
  ∀ n, (P15612200606646355698.a n : ℤ) = A183138 (n + 1)

end A183138

/-! ## A183138.P13388884503423517701

`round((n+1)/(2-sqrt(2)))%ceil((n+1)*sqrt(2))`
-/

namespace A183138.P13388884503423517701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((n + 1 : ℝ) / (2 - Real.sqrt (2 : ℝ)))) ⌈(n + 1 : ℝ) * Real.sqrt (2 : ℝ)⌉

end

end A183138.P13388884503423517701

namespace A183138

/-- `round((n+1)/(2-sqrt(2)))%ceil((n+1)*sqrt(2))` -/
def P13388884503423517701.Spec : Prop :=
  ∀ n, P13388884503423517701.a n = A183138 (n + 1)

end A183138

/-! ## A183138.P4185428363274610118

`∑[char[comp[A001951(n)]]]`
-/

namespace A183138.P4185428363274610118
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183138.P4185428363274610118

namespace A183138

/-- `∑[char[comp[A001951(n)]]]` -/
def P4185428363274610118.Spec : Prop :=
  ∀ n, (P4185428363274610118.a n : ℤ) = A183138 (n + 1)

end A183138

/-! ## A183138.P17776467737224929447

`A194920(n+1)-1`
-/

namespace A183138.P17776467737224929447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194920 (n + 1) - 1

end

end A183138.P17776467737224929447

namespace A183138

/-- `A194920(n+1)-1` -/
def P17776467737224929447.Spec : Prop :=
  ∀ n, P17776467737224929447.a n = A183138 (n + 1)

end A183138

/-! ## A183138.P14287990960946101611

`n-A049472(n+1)`
-/

namespace A183138.P14287990960946101611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A049472 (n + 1)

end

end A183138.P14287990960946101611

namespace A183138

/-- `n-A049472(n+1)` -/
def P14287990960946101611.Spec : Prop :=
  ∀ n, P14287990960946101611.a n = A183138 (n + 1)

end A183138

/-! ## A183138.P10370303862705595645

`Δ[A183140(abs(1-n))]`
-/

namespace A183138.P10370303862705595645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183140 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183138.P10370303862705595645

namespace A183138

/-- `Δ[A183140(abs(1-n))]` -/
def P10370303862705595645.Spec : Prop :=
  ∀ n, P10370303862705595645.a n = A183138 (n + 1)

end A183138

/-! ## A183138.P3996059619551785588

`∑[1-Δ[A049474(n)]]`
-/

namespace A183138.P3996059619551785588
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049474 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183138.P3996059619551785588

namespace A183138

/-- `∑[1-Δ[A049474(n)]]` -/
def P3996059619551785588.Spec : Prop :=
  ∀ n, P3996059619551785588.a n = A183138 (n + 1)

end A183138

/-! ## A183138.P5229458427720474412

`∑[char[A001952(n+1)]]`
-/

namespace A183138.P5229458427720474412
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001952 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183138.P5229458427720474412

namespace A183138

/-- `∑[char[A001952(n+1)]]` -/
def P5229458427720474412.Spec : Prop :=
  ∀ n, (P5229458427720474412.a n : ℤ) = A183138 (n + 1)

end A183138

/-! ## A183138.P1134516073405313130

`n-floor(sqrt(A194274(n)))`
-/

namespace A183138.P1134516073405313130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.sqrt (A194274 n)

end

end A183138.P1134516073405313130

namespace A183138

/-- `n-floor(sqrt(A194274(n)))` -/
def P1134516073405313130.Spec : Prop :=
  ∀ n, P1134516073405313130.a n = A183138 (n + 1)

end A183138

/-! ## A183138.P879381989470512579

`fp[A083051(n)-1]-1`
-/

namespace A183138.P879381989470512579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083051 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - 1

end

end A183138.P879381989470512579

namespace A183138

/-- `fp[A083051(n)-1]-1` -/
def P879381989470512579.Spec : Prop :=
  ∀ n, P879381989470512579.a n = A183138 (n + 1)

end A183138

/-! ## A183138.P3244625676374225765

`∑[n]-A081946(n+1)`
-/

namespace A183138.P3244625676374225765
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A081946 (n + 1)

end

end A183138.P3244625676374225765

namespace A183138

/-- `∑[n]-A081946(n+1)` -/
def P3244625676374225765.Spec : Prop :=
  ∀ n, P3244625676374225765.a n = A183138 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3244625676374225765.correct : P3244625676374225765.Spec := by
  intro n
  simp only [A183138, Nat.add_sub_cancel, A183138.P3244625676374225765.f1, A183138.P3244625676374225765.a, A183138.P3528231843107441536.a, A081946, A081946.P868424948214428651.f1, A081946.P868424948214428651.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A183138

/-! ## A183138.P884370965554289230

`n-∑[A188295(n+1)]`
-/

namespace A183138.P884370965554289230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188295 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183138.P884370965554289230

namespace A183138

/-- `n-∑[A188295(n+1)]` -/
def P884370965554289230.Spec : Prop :=
  ∀ n, P884370965554289230.a n = A183138 (n + 1)

end A183138

/-!
# A183139: a(n) = [1/r]+[2/r]+...+[n/r], where r=sqrt(2) and []=floor.

The programs for A183139, the canonical program `A183139.P922356334192034262` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183139 has offset 1).

The definition of A183139 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183139.P14512781371904074202

`∑[floor((1+n)/sqrt(2))]`
-/

namespace A183139.P14512781371904074202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) / Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183139.P14512781371904074202

namespace A183139

/-- `∑[floor((1+n)/sqrt(2))]` -/
def P14512781371904074202.Spec : Prop :=
  ∀ n, P14512781371904074202.a n = A183139 (n + 1)

end A183139

/-! ## A183139.P14205139031204373972

`floor((1+n)/sqrt(2))+a(n-1)` with `a(0)=0`
-/

namespace A183139.P14205139031204373972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(1 + n : ℝ) / Real.sqrt (2 : ℝ)⌋ + a (n - 1)

end

end A183139.P14205139031204373972

namespace A183139

/-- `floor((1+n)/sqrt(2))+a(n-1)` -/
def P14205139031204373972.Spec : Prop :=
  ∀ n, P14205139031204373972.a n = A183139 (n + 1)

end A183139

/-! ## A183139.P14134439175331677902

`∑[n]-A183140(n)`
-/

namespace A183139.P14134439175331677902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A183140 n

end

end A183139.P14134439175331677902

namespace A183139

/-- `∑[n]-A183140(n)` -/
def P14134439175331677902.Spec : Prop :=
  ∀ n, P14134439175331677902.a n = A183139 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14134439175331677902.correct : P14134439175331677902.Spec := by
  intro n
  simp only [A183139, Nat.add_sub_cancel, A183139.P14134439175331677902.f1, A183139.P14134439175331677902.a, A183139.P922356334192034262.f1, A183139.P922356334192034262.a, A049474, A049474.P15997388566845969696.a, A183140, A183140.P17476098312596561031.f1, A183140.P17476098312596561031.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A183139

/-! ## A183139.P16088806245622412848

`∑[2*A049472(n+1)]/2`
-/

namespace A183139.P16088806245622412848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A049472 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A183139.P16088806245622412848

namespace A183139

/-- `∑[2*A049472(n+1)]/2` -/
def P16088806245622412848.Spec : Prop :=
  ∀ n, P16088806245622412848.a n = (A183139 (n + 1) : ℚ)

end A183139

/-! ## A183139.P922356334192034262

`∑[A049474(n+1)]-(n+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A183139

/-- `∑[A049474(n+1)]-(n+1)` -/
def P922356334192034262.Spec : Prop :=
  ∀ n, P922356334192034262.a n = A183139 (n + 1)

theorem P922356334192034262.correct : P922356334192034262.Spec := by
  intro n
  simp only [A183139, Nat.add_sub_cancel]

end A183139

/-! ## A183139.P16252523169660123172

`(n+1)²-∑[A187328(n+1)]`
-/

namespace A183139.P16252523169660123172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187328 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183139.P16252523169660123172

namespace A183139

/-- `(n+1)²-∑[A187328(n+1)]` -/
def P16252523169660123172.Spec : Prop :=
  ∀ n, P16252523169660123172.a n = A183139 (n + 1)

end A183139

/-! ## A183139.P9306271773358551321

`∑[A003152(n+1)]-∑[n+1]`
-/

namespace A183139.P9306271773358551321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003152 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A183139.P9306271773358551321

namespace A183139

/-- `∑[A003152(n+1)]-∑[n+1]` -/
def P9306271773358551321.Spec : Prop :=
  ∀ n, P9306271773358551321.a n = A183139 (n + 1)

end A183139

/-! ## A183139.P6370308517462203833

`∑[A188376(n+1)-n-1]/2`
-/

namespace A183139.P6370308517462203833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188376 (n + 1) - (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A183139.P6370308517462203833

namespace A183139

/-- `∑[A188376(n+1)-n-1]/2` -/
def P6370308517462203833.Spec : Prop :=
  ∀ n, P6370308517462203833.a n = (A183139 (n + 1) : ℚ)

end A183139

/-! ## A183139.P3174141014861891765

`∑[∑[char[A001951(n+1)]]-1]+1+n`
-/

namespace A183139.P3174141014861891765
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001951 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1 + (n : ℤ)

end

end A183139.P3174141014861891765

namespace A183139

/-- `∑[∑[char[A001951(n+1)]]-1]+1+n` -/
def P3174141014861891765.Spec : Prop :=
  ∀ n, P3174141014861891765.a n = A183139 (n + 1)

end A183139

/-! ## A183139.P7051048245926128647

`A000096(n)-(A183140(n)+n)`
-/

namespace A183139.P7051048245926128647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 n - (A183140 n + (n : ℤ))

end

end A183139.P7051048245926128647

namespace A183139

/-- `A000096(n)-(A183140(n)+n)` -/
def P7051048245926128647.Spec : Prop :=
  ∀ n, P7051048245926128647.a n = A183139 (n + 1)

end A183139

/-! ## A183139.P3904639082903154317

`A022776(n+1)-A194920(n+1)`
-/

namespace A183139.P3904639082903154317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022776 (n + 1) - A194920 (n + 1)

end

end A183139.P3904639082903154317

namespace A183139

/-- `A022776(n+1)-A194920(n+1)` -/
def P3904639082903154317.Spec : Prop :=
  ∀ n, P3904639082903154317.a n = A183139 (n + 1)

end A183139

/-! ## A183139.P16251256584848195947

`A022776(n+2)-(n+2)`
-/

namespace A183139.P16251256584848195947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022776 (n + 2) - (n + 2 : ℤ)

end

end A183139.P16251256584848195947

namespace A183139

/-- `A022776(n+2)-(n+2)` -/
def P16251256584848195947.Spec : Prop :=
  ∀ n, P16251256584848195947.a n = A183139 (n + 1)

end A183139

/-! ## A183139.P3645716176889332255

`∑[2*A002265(A022842(n+1))]/2`
-/

namespace A183139.P3645716176889332255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002265 (A022842 (n + 1)).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A183139.P3645716176889332255

namespace A183139

/-- `∑[2*A002265(A022842(n+1))]/2` -/
def P3645716176889332255.Spec : Prop :=
  ∀ n, P3645716176889332255.a n = (A183139 (n + 1) : ℚ)

end A183139

/-! ## A183139.P11505035178908475385

`eq[1, A023115(n+2)]-n`
-/

namespace A183139.P11505035178908475385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023115 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - (n : ℤ)

end

end A183139.P11505035178908475385

namespace A183139

/-- `eq[1, A023115(n+2)]-n` -/
def P11505035178908475385.Spec : Prop :=
  ∀ n, P11505035178908475385.a n = A183139 (n + 1)

end A183139

/-! ## A183139.P11258001764376804505

`lt[A023115(lt[1, A023115(n+1)]), 2]`
-/

namespace A183139.P11258001764376804505
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023115 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023115 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f4 j : ℤ)) n

end

end A183139.P11258001764376804505

namespace A183139

/-- `lt[A023115(lt[1, A023115(n+1)]), 2]` -/
def P11258001764376804505.Spec : Prop :=
  ∀ n, (P11258001764376804505.a n : ℤ) = A183139 (n + 1)

end A183139

/-!
# A183140: a(n) = [1/s]+[2/s]+...+[n/s], where s=2+sqrt(2) and []=floor.

The programs for A183140, the canonical program `A183140.P17476098312596561031` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183140 has offset 0).

The definition of A183140 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183140.P15353570882884019541

`∑[floor((1+n)/(sqrt(2)+2))]`
-/

namespace A183140.P15353570882884019541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) / (Real.sqrt (2 : ℝ) + 2)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183140.P15353570882884019541

namespace A183140

/-- `∑[floor((1+n)/(sqrt(2)+2))]` -/
def P15353570882884019541.Spec : Prop :=
  ∀ n, P15353570882884019541.a n = A183140 n

end A183140

/-! ## A183140.P17476098312596561031

`∑[n]-A183139(n+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A183140

/-- `∑[n]-A183139(n+1)` -/
def P17476098312596561031.Spec : Prop :=
  ∀ n, P17476098312596561031.a n = A183140 n

theorem P17476098312596561031.correct : P17476098312596561031.Spec := by
  intro n
  simp only [A183140]

end A183140

/-! ## A183140.P13443338233865743128

`∑[A194920(n+1)]-(1+n)`
-/

namespace A183140.P13443338233865743128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194920 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (1 + n : ℤ)

end

end A183140.P13443338233865743128

namespace A183140

/-- `∑[A194920(n+1)]-(1+n)` -/
def P13443338233865743128.Spec : Prop :=
  ∀ n, P13443338233865743128.a n = A183140 n

end A183140

/-! ## A183140.P16015059595167971564

`(n+1)²-∑[A003152(n+1)]`
-/

namespace A183140.P16015059595167971564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183140.P16015059595167971564

namespace A183140

/-- `(n+1)²-∑[A003152(n+1)]` -/
def P16015059595167971564.Spec : Prop :=
  ∀ n, P16015059595167971564.a n = A183140 n

end A183140

/-! ## A183140.P15326134617406095542

`∑[∑[(4*A188295(n+1))!%2]]-(n+1)`
-/

namespace A183140.P15326134617406095542
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (4 * A188295 (n + 1)).toNat % 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n + 1 : ℤ)

end

end A183140.P15326134617406095542

namespace A183140

/-- `∑[∑[(4*A188295(n+1))!%2]]-(n+1)` -/
def P15326134617406095542.Spec : Prop :=
  ∀ n, P15326134617406095542.a n = A183140 n

end A183140

/-! ## A183140.P4524288189982461072

`A000096(n)-(A183139(n+1)+n)`
-/

namespace A183140.P4524288189982461072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 n - (A183139 (n + 1) + (n : ℤ))

end

end A183140.P4524288189982461072

namespace A183140

/-- `A000096(n)-(A183139(n+1)+n)` -/
def P4524288189982461072.Spec : Prop :=
  ∀ n, P4524288189982461072.a n = A183140 n

end A183140

/-! ## A183140.P6573999227085390702

`∑[A187328(n+1)]-A000217(n+1)`
-/

namespace A183140.P6573999227085390702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187328 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000217 (n + 1)

end

end A183140.P6573999227085390702

namespace A183140

/-- `∑[A187328(n+1)]-A000217(n+1)` -/
def P6573999227085390702.Spec : Prop :=
  ∀ n, P6573999227085390702.a n = A183140 n

end A183140

/-! ## A183140.P17503602930467366544

`∑[A004277(n)-A003152(n+1)]+n`
-/

namespace A183140.P17503602930467366544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n - A003152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A183140.P17503602930467366544

namespace A183140

/-- `∑[A004277(n)-A003152(n+1)]+n` -/
def P17503602930467366544.Spec : Prop :=
  ∀ n, P17503602930467366544.a n = A183140 n

end A183140

/-! ## A183140.P11795469970819574593

`∑[A183138(n+2)]-A183138(n+2)`
-/

namespace A183140.P11795469970819574593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183138 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A183138 (n + 2)

end

end A183140.P11795469970819574593

namespace A183140

/-- `∑[A183138(n+2)]-A183138(n+2)` -/
def P11795469970819574593.Spec : Prop :=
  ∀ n, P11795469970819574593.a n = A183140 n

end A183140

/-! ## A183140.P14690947691155374998

`A000217(n+1)-(A183139(n+2)+A183138(n+2))`
-/

namespace A183140.P14690947691155374998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) - (A183139 (n + 2) + A183138 (n + 2))

end

end A183140.P14690947691155374998

namespace A183140

/-- `A000217(n+1)-(A183139(n+2)+A183138(n+2))` -/
def P14690947691155374998.Spec : Prop :=
  ∀ n, P14690947691155374998.a n = A183140 n

end A183140

/-!
# A183142: Beatty sequence for 2/(3+sqrt(3)).

The programs for A183142, the canonical program `A183142.P5674147104706252167` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183142 has offset 1).

The definition of A183142 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183142.P5674147104706252167

`floor(2*(n+1)/(3+sqrt(3)))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183142

/-- `floor(2*(n+1)/(3+sqrt(3)))` -/
def P5674147104706252167.Spec : Prop :=
  ∀ n, P5674147104706252167.a n = A183142 (n + 1)

theorem P5674147104706252167.correct : P5674147104706252167.Spec := by
  intro n
  simp only [A183142, Nat.add_sub_cancel]

end A183142

/-! ## A183142.P16326906621603158116

`fp[fp[n-(n+1)/sqrt(3)]]`
-/

namespace A183142.P16326906621603158116
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) - (n + 1 : ℝ) / Real.sqrt (3 : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A183142.P16326906621603158116

namespace A183142

/-- `fp[fp[n-(n+1)/sqrt(3)]]` -/
def P16326906621603158116.Spec : Prop :=
  ∀ n, (P16326906621603158116.a n : ℤ) = A183142 (n + 1)

end A183142

/-! ## A183142.P14088443370906807141

`(n+1)%ceil((1+n)/sqrt(3))`
-/

namespace A183142.P14088443370906807141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) ⌈(1 + n : ℝ) / Real.sqrt (3 : ℝ)⌉

end

end A183142.P14088443370906807141

namespace A183142

/-- `(n+1)%ceil((1+n)/sqrt(3))` -/
def P14088443370906807141.Spec : Prop :=
  ∀ n, P14088443370906807141.a n = A183142 (n + 1)

end A183142

/-! ## A183142.P9511701354881732042

`n-floor(C(n+1, n)/sqrt(3))`
-/

namespace A183142.P9511701354881732042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ⌊(Nat.choose (n + 1) n : ℝ) / Real.sqrt (3 : ℝ)⌋

end

end A183142.P9511701354881732042

namespace A183142

/-- `n-floor(C(n+1, n)/sqrt(3))` -/
def P9511701354881732042.Spec : Prop :=
  ∀ n, P9511701354881732042.a n = A183142 (n + 1)

end A183142

/-! ## A183142.P7312094681552100702

`fp[A054406(n+1)]`
-/

namespace A183142.P7312094681552100702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054406 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A183142.P7312094681552100702

namespace A183142

/-- `fp[A054406(n+1)]` -/
def P7312094681552100702.Spec : Prop :=
  ∀ n, (P7312094681552100702.a n : ℤ) = A183142 (n + 1)

end A183142

/-! ## A183142.P1095072372376007727

`A195072(1+n)-1`
-/

namespace A183142.P1095072372376007727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195072 (1 + n) - 1

end

end A183142.P1095072372376007727

namespace A183142

/-- `A195072(1+n)-1` -/
def P1095072372376007727.Spec : Prop :=
  ∀ n, P1095072372376007727.a n = A183142 (n + 1)

end A183142

/-! ## A183142.P3938113980049402033

`n-A097337(1+n)`
-/

namespace A183142.P3938113980049402033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A097337 (1 + n)

end

end A183142.P3938113980049402033

namespace A183142

/-- `n-A097337(1+n)` -/
def P3938113980049402033.Spec : Prop :=
  ∀ n, P3938113980049402033.a n = A183142 (n + 1)

end A183142

/-! ## A183142.P12932617292062207540

`fp[record[A026255(n+1)]]`
-/

namespace A183142.P12932617292062207540
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026255 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A183142.P12932617292062207540

namespace A183142

/-- `fp[record[A026255(n+1)]]` -/
def P12932617292062207540.Spec : Prop :=
  ∀ n, (P12932617292062207540.a n : ℤ) = A183142 (n + 1)

end A183142

/-! ## A183142.P6711950181758713217

`1-A194979(n+1)+n`
-/

namespace A183142.P6711950181758713217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A194979 (n + 1) + (n : ℤ)

end

end A183142.P6711950181758713217

namespace A183142

/-- `1-A194979(n+1)+n` -/
def P6711950181758713217.Spec : Prop :=
  ∀ n, P6711950181758713217.a n = A183142 (n + 1)

end A183142

/-! ## A183142.P1991524760942764843

`A195129(n+1)-(n+2)`
-/

namespace A183142.P1991524760942764843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195129 (n + 1) - (n + 2 : ℤ)

end

end A183142.P1991524760942764843

namespace A183142

/-- `A195129(n+1)-(n+2)` -/
def P1991524760942764843.Spec : Prop :=
  ∀ n, P1991524760942764843.a n = A183142 (n + 1)

end A183142

/-! ## A183142.P2008699509935091812

`Δ[n²]-A186539(n+1)`
-/

namespace A183142.P2008699509935091812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A186539 (n + 1)

end

end A183142.P2008699509935091812

namespace A183142

/-- `Δ[n²]-A186539(n+1)` -/
def P2008699509935091812.Spec : Prop :=
  ∀ n, P2008699509935091812.a n = A183142 (n + 1)

end A183142

/-! ## A183142.P3707727216535869339

`A023443(A195072(n+1))`
-/

namespace A183142.P3707727216535869339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A195072 (n + 1)).toNat

end

end A183142.P3707727216535869339

namespace A183142

/-- `A023443(A195072(n+1))` -/
def P3707727216535869339.Spec : Prop :=
  ∀ n, P3707727216535869339.a n = A183142 (n + 1)

end A183142

/-! ## A183142.P8985479237176951841

`A016789(n)-A182771(n+1)`
-/

namespace A183142.P8985479237176951841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n - A182771 (n + 1)

end

end A183142.P8985479237176951841

namespace A183142

/-- `A016789(n)-A182771(n+1)` -/
def P8985479237176951841.Spec : Prop :=
  ∀ n, P8985479237176951841.a n = A183142 (n + 1)

end A183142

/-! ## A183142.P2920431309184973653

`A016897(n)-A206908(n+1)`
-/

namespace A183142.P2920431309184973653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016897 n - A206908 (n + 1)

end

end A183142.P2920431309184973653

namespace A183142

/-- `A016897(n)-A206908(n+1)` -/
def P2920431309184973653.Spec : Prop :=
  ∀ n, P2920431309184973653.a n = A183142 (n + 1)

end A183142

/-! ## A183142.P4648441774539991404

`A047282(n+1)-A190333(n+1)`
-/

namespace A183142.P4648441774539991404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047282 (n + 1) - A190333 (n + 1)

end

end A183142.P4648441774539991404

namespace A183142

/-- `A047282(n+1)-A190333(n+1)` -/
def P4648441774539991404.Spec : Prop :=
  ∀ n, P4648441774539991404.a n = A183142 (n + 1)

end A183142

/-! ## A183142.P17433266027169423852

`∑[n]-A083704(n+1)`
-/

namespace A183142.P17433266027169423852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A083704 (n + 1)

end

end A183142.P17433266027169423852

namespace A183142

/-- `∑[n]-A083704(n+1)` -/
def P17433266027169423852.Spec : Prop :=
  ∀ n, P17433266027169423852.a n = A183142 (n + 1)

end A183142

/-! ## A183142.P8091267467095348799

`ceil(n-sqrt(A000212(n+1)))`
-/

namespace A183142.P8091267467095348799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) - Real.sqrt (A000212 (n + 1) : ℝ)⌉

end

end A183142.P8091267467095348799

namespace A183142

/-- `ceil(n-sqrt(A000212(n+1)))` -/
def P8091267467095348799.Spec : Prop :=
  ∀ n, P8091267467095348799.a n = A183142 (n + 1)

end A183142

/-! ## A183142.P3542967430520145940

`A002264(A182777(n+1))`
-/

namespace A183142.P3542967430520145940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A182777 (n + 1)).toNat

end

end A183142.P3542967430520145940

namespace A183142

/-- `A002264(A182777(n+1))` -/
def P3542967430520145940.Spec : Prop :=
  ∀ n, P3542967430520145940.a n = A183142 (n + 1)

end A183142

/-! ## A183142.P12797866288000324175

`n+1-Δ[A022778(n+1)]`
-/

namespace A183142.P12797866288000324175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022778 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (f1 (n + 1) - f1 n)

end

end A183142.P12797866288000324175

namespace A183142

/-- `n+1-Δ[A022778(n+1)]` -/
def P12797866288000324175.Spec : Prop :=
  ∀ n, P12797866288000324175.a n = A183142 (n + 1)

end A183142

/-! ## A183142.P12239142850873632245

`A053616(A083704(n+1))`
-/

namespace A183142.P12239142850873632245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053616 (A083704 (n + 1)).toNat

end

end A183142.P12239142850873632245

namespace A183142

/-- `A053616(A083704(n+1))` -/
def P12239142850873632245.Spec : Prop :=
  ∀ n, P12239142850873632245.a n = A183142 (n + 1)

end A183142

/-!
# A183143: [1/r]+[2/r]+...+[n/r], where r=sqrt(3) and []=floor.

The programs for A183143, the canonical program `A183143.P15961995698808160381` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183143 has offset 1).

The definition of A183143 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183143.P16418707547784353549

`∑[floor((1+n)/sqrt(3))]`
-/

namespace A183143.P16418707547784353549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) / Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183143.P16418707547784353549

namespace A183143

/-- `∑[floor((1+n)/sqrt(3))]` -/
def P16418707547784353549.Spec : Prop :=
  ∀ n, P16418707547784353549.a n = A183143 (n + 1)

end A183143

/-! ## A183143.P8194506810079339652

`floor((1+n)/sqrt(3))+a(n-1)` with `a(0)=0`
-/

namespace A183143.P8194506810079339652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(1 + n : ℝ) / Real.sqrt (3 : ℝ)⌋ + a (n - 1)

end

end A183143.P8194506810079339652

namespace A183143

/-- `floor((1+n)/sqrt(3))+a(n-1)` -/
def P8194506810079339652.Spec : Prop :=
  ∀ n, P8194506810079339652.a n = A183143 (n + 1)

end A183143

/-! ## A183143.P2190547328508457602

`∑[n]-A183144(n+1)`
-/

namespace A183143.P2190547328508457602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A183144 (n + 1)

end

end A183143.P2190547328508457602

namespace A183143

/-- `∑[n]-A183144(n+1)` -/
def P2190547328508457602.Spec : Prop :=
  ∀ n, P2190547328508457602.a n = A183143 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2190547328508457602.correct : P2190547328508457602.Spec := by
  intro n
  simp only [A183143, Nat.add_sub_cancel, A183143.P2190547328508457602.f1, A183143.P2190547328508457602.a, A183143.P15961995698808160381.f1, A183143.P15961995698808160381.f2, A183143.P15961995698808160381.a, A183142, A183142.P5674147104706252167.a, A183144, A183144.P18038817372177583572.f1, A183144.P18038817372177583572.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A183143

/-! ## A183143.P15961995698808160381

`∑[n]-∑[A183142(n+1)]`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A183143

/-- `∑[n]-∑[A183142(n+1)]` -/
def P15961995698808160381.Spec : Prop :=
  ∀ n, P15961995698808160381.a n = A183143 (n + 1)

theorem P15961995698808160381.correct : P15961995698808160381.Spec := by
  intro n
  simp only [A183143, Nat.add_sub_cancel]

end A183143

/-! ## A183143.P5523030213765648640

`∑[A194979(n+1)]-(n+1)`
-/

namespace A183143.P5523030213765648640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)

end

end A183143.P5523030213765648640

namespace A183143

/-- `∑[A194979(n+1)]-(n+1)` -/
def P5523030213765648640.Spec : Prop :=
  ∀ n, P5523030213765648640.a n = A183143 (n + 1)

end A183143

/-! ## A183143.P4235438358011134143

`A022778(n+1)-A195072(n+1)`
-/

namespace A183143.P4235438358011134143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022778 (n + 1) - A195072 (n + 1)

end

end A183143.P4235438358011134143

namespace A183143

/-- `A022778(n+1)-A195072(n+1)` -/
def P4235438358011134143.Spec : Prop :=
  ∀ n, P4235438358011134143.a n = A183143 (n + 1)

end A183143

/-! ## A183143.P10330435517743967440

`A022778(n+2)-(n+2)`
-/

namespace A183143.P10330435517743967440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022778 (n + 2) - (n + 2 : ℤ)

end

end A183143.P10330435517743967440

namespace A183143

/-- `A022778(n+2)-(n+2)` -/
def P10330435517743967440.Spec : Prop :=
  ∀ n, P10330435517743967440.a n = A183143 (n + 1)

end A183143

/-!
# A183144: [1/s]+[2/s]+...+[n/s], where s=(3+sqrt(3))/2, []=floor.

The programs for A183144, the canonical program `A183144.P18038817372177583572` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183144 has offset 1).

The definition of A183144 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183144.P8298132007839830201

`∑[n-floor((1+n)/sqrt(3))]`
-/

namespace A183144.P8298132007839830201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ⌊(1 + n : ℝ) / Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183144.P8298132007839830201

namespace A183144

/-- `∑[n-floor((1+n)/sqrt(3))]` -/
def P8298132007839830201.Spec : Prop :=
  ∀ n, P8298132007839830201.a n = A183144 (n + 1)

end A183144

/-! ## A183144.P18038817372177583572

`∑[n]-A183143(n+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A183144

/-- `∑[n]-A183143(n+1)` -/
def P18038817372177583572.Spec : Prop :=
  ∀ n, P18038817372177583572.a n = A183144 (n + 1)

theorem P18038817372177583572.correct : P18038817372177583572.Spec := by
  intro n
  simp only [A183144, Nat.add_sub_cancel]

end A183144

/-! ## A183144.P4965220330689003079

`∑[n]-∑[A097337(n+1)]`
-/

namespace A183144.P4965220330689003079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097337 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A183144.P4965220330689003079

namespace A183144

/-- `∑[n]-∑[A097337(n+1)]` -/
def P4965220330689003079.Spec : Prop :=
  ∀ n, P4965220330689003079.a n = A183144 (n + 1)

end A183144

/-! ## A183144.P15087791763149087377

`∑[A195072(n+1)]-(n+1)`
-/

namespace A183144.P15087791763149087377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195072 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)

end

end A183144.P15087791763149087377

namespace A183144

/-- `∑[A195072(n+1)]-(n+1)` -/
def P15087791763149087377.Spec : Prop :=
  ∀ n, P15087791763149087377.a n = A183144 (n + 1)

end A183144

/-! ## A183144.P8206303314307424671

`abs(∑[A194979(n+1)-1-n])`
-/

namespace A183144.P8206303314307424671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194979 (n + 1) - 1 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A183144.P8206303314307424671

namespace A183144

/-- `abs(∑[A194979(n+1)-1-n])` -/
def P8206303314307424671.Spec : Prop :=
  ∀ n, P8206303314307424671.a n = A183144 (n + 1)

end A183144

/-! ## A183144.P9987163287379115689

`(n+1)²-∑[A186539(n+1)]`
-/

namespace A183144.P9987163287379115689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183144.P9987163287379115689

namespace A183144

/-- `(n+1)²-∑[A186539(n+1)]` -/
def P9987163287379115689.Spec : Prop :=
  ∀ n, P9987163287379115689.a n = A183144 (n + 1)

end A183144

/-!
# A183145: G.f.: Sum_{n>=0} [Sum_{k=0..n} C(n,k)^3*x^k]^2 * x^n.

The programs for A183145, there is no canonical definition to state claims against.
-/

/-! ## A183145.P124446547279071028

`A209260(A138808(n!))`
-/

namespace A183145.P124446547279071028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209260 (A138808 (Nat.factorial n)).toNat

end

end A183145.P124446547279071028

/-! ## A183145.P2571918131789270281

`A052382(A330626(n+1))`
-/

namespace A183145.P2571918131789270281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052382 (A330626 (n + 1)).toNat

end

end A183145.P2571918131789270281

/-!
# A183146: G.f.: Sum_{n>=0} [Sum_{k=0..n} C(n,k)^2*x^k]^3 * x^n.

The programs for A183146, there is no canonical definition to state claims against.
-/

/-! ## A183146.P6090872087793158413

`floor(sqrt((A366005(n+1)+1)/ϕ))`
-/

namespace A183146.P6090872087793158413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt ((A366005 (n + 1) + 1 : ℝ) / Real.goldenRatio)⌋

end

end A183146.P6090872087793158413

/-! ## A183146.P17060285279459517245

`A002330(A193421(n))`
-/

namespace A183146.P17060285279459517245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002330 (A193421 n).toNat

end

end A183146.P17060285279459517245

/-!
# A183147: 1 together with the numbers with property that at least two successive of their divisors are odd or even.

The programs for A183147, there is no canonical definition to state claims against.
-/

/-! ## A183147.P8015358507158921320

`comp[2*comp[A350803(1+n)]]`
-/

namespace A183147.P8015358507158921320
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350803 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A183147.P8015358507158921320

/-! ## A183147.P8977050545084647576

`comp[A182991(2+n)-1]+1`
-/

namespace A183147.P8977050545084647576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182991 (2 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A183147.P8977050545084647576

/-! ## A183147.P5290157522560562805

`comp[eq[2, A356166(1+n)]]+1`
-/

namespace A183147.P5290157522560562805
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356166 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A183147.P5290157522560562805

/-! ## A183147.P11144276985913951750

`comp[A182991(n+1)%(3^n)]`
-/

namespace A183147.P11144276985913951750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182991 (n + 1)) (3 ^ n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A183147.P11144276985913951750

/-! ## A183147.P4218478809587253009

`∪[∑[C(2, n%3)], A024364(n+1)]`
-/

namespace A183147.P4218478809587253009
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (n % 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024364 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A183147.P4218478809587253009

/-! ## A183147.P11676469797437187879

`∪[ceil((4*n+3)/3), A291046(n+1)]`
-/

namespace A183147.P11676469797437187879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(4 * n + 3 : ℚ) / 3⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291046 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A183147.P11676469797437187879

/-! ## A183147.P1055523867166453285

`lt[4, (n-1)*a(A345994(n+1)-1)]+1` with `a(0)=6`
-/

namespace A183147.P1055523867166453285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f2 =>
  ((n : ℤ) - 1) * f2 (A345994 (n + 1) - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A183147.P1055523867166453285

/-! ## A183147.P15409634694846697313

`A028310(comp[A182991(n+1)])`
-/

namespace A183147.P15409634694846697313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182991 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A183147.P15409634694846697313

/-! ## A183147.P10474922467780008340

`eq[2, A105500(A102419(n+1))]`
-/

namespace A183147.P10474922467780008340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105500 (A102419 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A183147.P10474922467780008340

/-! ## A183147.P13536046244662574494

`∪[A000649(n), A122906(n+1)]`
-/

namespace A183147.P13536046244662574494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000649 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122906 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A183147.P13536046244662574494

/-!
# A183148: Toothpick sequence on the semi-infinite square grid with toothpicks connected by their endpoints.

The programs for A183148, there is no canonical definition to state claims against.
-/

/-! ## A183148.P5113433248796128583

`∑[A183149(n)]`
-/

namespace A183148.P5113433248796128583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183149 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183148.P5113433248796128583

/-! ## A183148.P17219505555530613388

`∑[A105637(A183127(n))]`
-/

namespace A183148.P17219505555530613388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105637 (A183127 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183148.P17219505555530613388

/-! ## A183148.P7073762163840618683

`A122461(∑[A183127(n)])+n`
-/

namespace A183148.P7073762163840618683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183127 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122461 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + (n : ℤ)

end

end A183148.P7073762163840618683

/-! ## A183148.P6710710006240331126

`a(n-1)+or(A040000(n), A183127(n))/2` with `a(0)=0, a(1)=1`
-/

namespace A183148.P6710710006240331126
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (Int.lor (A040000 n) (A183127 n) : ℚ) / 2

end

end A183148.P6710710006240331126

/-! ## A183148.P4013881761317411575

`∑[A004524(A183127(n))+A000040(n+1)%2]`
-/

namespace A183148.P4013881761317411575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A183127 n).toNat + Int.tmod (A000040 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183148.P4013881761317411575

/-!
# A183149: Number of toothpicks added at n-th stage to the toothpick structure of A183148.

The programs for A183149, there is no canonical definition to state claims against.
-/

/-! ## A183149.P4500402898913090629

`Δ[A183148(log2(ceil(2^(n-1))))]`
-/

namespace A183149.P4500402898913090629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183148 (SequenceMachineLib.roundAway (Real.logb 2 (⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183149.P4500402898913090629

/-! ## A183149.P16738624225520559099

`A105637(A183127(n))`
-/

namespace A183149.P16738624225520559099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105637 (A183127 n).toNat

end

end A183149.P16738624225520559099

/-! ## A183149.P15693053972749251668

`A004525(floor(A183127(n)+atan(n)))`
-/

namespace A183149.P15693053972749251668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 ⌊(A183127 n : ℝ) + Real.arctan (n : ℝ)⌋.toNat

end

end A183149.P15693053972749251668

/-! ## A183149.P13559251612128961701

`floor(or(A040000(n), A183127(n))/2)`
-/

namespace A183149.P13559251612128961701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.lor (A040000 n) (A183127 n) : ℚ) / 2⌋

end

end A183149.P13559251612128961701

/-! ## A183149.P7780029270766975457

`A004524(A183127(n))+A000040(n+1)%2`
-/

namespace A183149.P7780029270766975457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A183127 n).toNat + Int.tmod (A000040 (n + 1)) 2

end

end A183149.P7780029270766975457

/-!
# A183150: Semiprimes s such that s^2 is expressible as the sum of two positive cubes.

The programs for A183150, there is no canonical definition to state claims against.
-/

/-! ## A183150.P3224878742681789642

`∩[A050801(n+1), A349202(n+1)]`
-/

namespace A183150.P3224878742681789642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349202 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A183150.P3224878742681789642

/-! ## A183150.P4913673980635104344

`∩[A217248(n+1), A349202(n+1)]`
-/

namespace A183150.P4913673980635104344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349202 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A183150.P4913673980635104344

/-! ## A183150.P4580937032279728107

`∩[A051394(n+1), A349202(n+1)]`
-/

namespace A183150.P4580937032279728107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051394 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349202 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A183150.P4580937032279728107

/-!
# A183151: Number of partitions of n minus the number of primes <= n.

The programs for A183151, there is no canonical definition to state claims against.
-/

/-! ## A183151.P12007384477894483138

`A000041(n+1)-A000720(n+1)`
-/

namespace A183151.P12007384477894483138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - A000720 (n + 1)

end

end A183151.P12007384477894483138

/-! ## A183151.P5423689566926143820

`A000041(n+1)-∑[∑{p}[n+1, C(#, n+1)]]`
-/

namespace A183151.P5423689566926143820
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.choose p (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A183151.P5423689566926143820

/-! ## A183151.P4434372240193791603

`A086739(n+1)+A037228(n+1)`
-/

namespace A183151.P4434372240193791603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086739 (n + 1) + A037228 (n + 1)

end

end A183151.P4434372240193791603

/-! ## A183151.P11186712050279653079

`A152991(n+1)+A086738(n+1)`
-/

namespace A183151.P11186712050279653079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152991 (n + 1) + A086738 (n + 1)

end

end A183151.P11186712050279653079

/-! ## A183151.P17791057282742886740

`A144300(n+1)-A082513(n+1)`
-/

namespace A183151.P17791057282742886740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144300 (n + 1) - A082513 (n + 1)

end

end A183151.P17791057282742886740

/-! ## A183151.P18017351475105253565

`A000041(n+1)-A230980(n+1)`
-/

namespace A183151.P18017351475105253565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - A230980 (n + 1)

end

end A183151.P18017351475105253565

/-! ## A183151.P7888795592466236790

`A195364(n+1)-A082514(n+1)`
-/

namespace A183151.P7888795592466236790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195364 (n + 1) - A082514 (n + 1)

end

end A183151.P7888795592466236790

/-! ## A183151.P9745903301180969950

`A000041(n+1)-∑[char[record[A000010(n+1)]]]`
-/

namespace A183151.P9745903301180969950
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A183151.P9745903301180969950

/-! ## A183151.P4491090422618492832

`A000041(n+1)-∑[char[A000040(n+1)-1]]`
-/

namespace A183151.P4491090422618492832
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A183151.P4491090422618492832

/-! ## A183151.P9169905919931010783

`A000041(n+1)-∑[char[A006530(n+2)-1]]`
-/

namespace A183151.P9169905919931010783
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A183151.P9169905919931010783

/-! ## A183151.P7833218460101744266

`A000041(n+1)-∑[char[A020639(n+2)-1]]`
-/

namespace A183151.P7833218460101744266
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A183151.P7833218460101744266

/-! ## A183151.P5905384300842318991

`A000041(n+1)-∑[1-char[A018252(n+1)-1]]`
-/

namespace A183151.P5905384300842318991
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1) - 1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183151.P5905384300842318991

/-! ## A183151.P4049588632772507404

`A000041(n+1)-∑[floor(n/(A000203(n+1)-2))]`
-/

namespace A183151.P4049588632772507404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (A000203 (n + 1) - 2 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183151.P4049588632772507404

/-! ## A183151.P18229193543419886211

`A000041(n+1)-∑[round(A020639(n+1)/(n+3))]`
-/

namespace A183151.P18229193543419886211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A020639 (n + 1) : ℚ) / (n + 3 : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183151.P18229193543419886211

/-! ## A183151.P5397328130767067960

`A000041(n+1)-∑[val(A000040(A000005(n+1)), 3)]`
-/

namespace A183151.P5397328130767067960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A000040 (A000005 (n + 1)).toNat).toNat 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A183151.P5397328130767067960

/-! ## A183151.P6747153816875432742

`A000837(n+1)+A018783(n+1)-A000720(n+1)`
-/

namespace A183151.P6747153816875432742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000837 (n + 1) + (A018783 (n + 1) - A000720 (n + 1))

end

end A183151.P6747153816875432742

/-! ## A183151.P3298748555508540300

`Δ[A000070(n)]-A000720(n+1)`
-/

namespace A183151.P3298748555508540300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000720 (n + 1)

end

end A183151.P3298748555508540300

/-! ## A183151.P13209899701343686747

`A035363(2*(n+1))-∑[∑{p}[n+1, floor(#/(n+1))]]`
-/

namespace A183151.P13209899701343686747
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), ⌊(p : ℚ) / (n + 1 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * (n + 1)) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183151.P13209899701343686747

/-! ## A183151.P18398088442238427474

`record[A035363(n)]-A000720(n+1)`
-/

namespace A183151.P18398088442238427474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A000720 (n + 1)

end

end A183151.P18398088442238427474

/-! ## A183151.P9876232849142520365

`record[A035444(n)]-A000720(n+1)`
-/

namespace A183151.P9876232849142520365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035444 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A000720 (n + 1)

end

end A183151.P9876232849142520365

/-!
# A183153: T(n,k) is the number of order-preserving partial isometries of an n-chain of height k (height of alpha = |Im(alpha)|).

The programs for A183153, the canonical program `A183153.P5427202907270694970` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183153 has offset 0).

The definition of A183153 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183153.P5066249803844905422

`A110813(n-char[∑[n+1]])`
-/

namespace A183153.P5066249803844905422
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110813 (n - (if ∃ j, f1 j = n then 1 else 0))

end

end A183153.P5066249803844905422

namespace A183153

/-- `A110813(n-char[∑[n+1]])` -/
def P5066249803844905422.Spec : Prop :=
  ∀ n, P5066249803844905422.a n = A183153 n

end A183153

/-! ## A183153.P3773408193502845114

`gcd(2*char[∑[n]], A110813(n))`
-/

namespace A183153.P3773408193502845114
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((2 * (if ∃ j, f1 j = n then 1 else 0) : ℕ) : ℤ) (A110813 n)

end

end A183153.P3773408193502845114

namespace A183153

/-- `gcd(2*char[∑[n]], A110813(n))` -/
def P3773408193502845114.Spec : Prop :=
  ∀ n, (P3773408193502845114.a n : ℤ) = A183153 n

end A183153

/-! ## A183153.P50445504508464872

`A125165((2*n)%comp[∑[n-1]])`
-/

namespace A183153.P50445504508464872
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125165 (2 * n % SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A183153.P50445504508464872

namespace A183153

/-- `A125165((2*n)%comp[∑[n-1]])` -/
def P50445504508464872.Spec : Prop :=
  ∀ n, P50445504508464872.a n = A183153 n

end A183153

/-! ## A183153.P3339332684096016136

`A110813(n)^A166124(n)`
-/

namespace A183153.P3339332684096016136
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110813 n : ℚ) ^ (A166124 n : ℤ)

end

end A183153.P3339332684096016136

namespace A183153

/-- `A110813(n)^A166124(n)` -/
def P3339332684096016136.Spec : Prop :=
  ∀ n, P3339332684096016136.a n = (A183153 n : ℚ)

end A183153

/-! ## A183153.P5427202907270694970

`2*A184049(n)-A007318(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A183153

/-- `2*A184049(n)-A007318(n)` -/
def P5427202907270694970.Spec : Prop :=
  ∀ n, P5427202907270694970.a n = A183153 n

theorem P5427202907270694970.correct : P5427202907270694970.Spec := by
  intro n
  simp only [A183153]

end A183153

/-! ## A183153.P17159444904158433589

`A028326(comp[∑[n]+1])-A007318(n)`
-/

namespace A183153.P17159444904158433589
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) - A007318 n

end

end A183153.P17159444904158433589

namespace A183153

/-- `A028326(comp[∑[n]+1])-A007318(n)` -/
def P17159444904158433589.Spec : Prop :=
  ∀ n, P17159444904158433589.a n = A183153 n

end A183153

/-! ## A183153.P5283803567130096022

`A029655(char[comp[∑[n]]]+n)`
-/

namespace A183153.P5283803567130096022
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029655 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A183153.P5283803567130096022

namespace A183153

/-- `A029655(char[comp[∑[n]]]+n)` -/
def P5283803567130096022.Spec : Prop :=
  ∀ n, P5283803567130096022.a n = A183153 n

end A183153

/-! ## A183153.P5543826867115882552

`A208510(comp[∑[n]+1]+1)`
-/

namespace A183153.P5543826867115882552
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208510 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A183153.P5543826867115882552

namespace A183153

/-- `A208510(comp[∑[n]+1]+1)` -/
def P5543826867115882552.Spec : Prop :=
  ∀ n, P5543826867115882552.a n = A183153 n

end A183153

/-! ## A183153.P13683699945938810384

`abs(A028326(n)-A249757(n))`
-/

namespace A183153.P13683699945938810384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A028326 n - A249757 n|

end

end A183153.P13683699945938810384

namespace A183153

/-- `abs(A028326(n)-A249757(n))` -/
def P13683699945938810384.Spec : Prop :=
  ∀ n, P13683699945938810384.a n = A183153 n

end A183153

/-! ## A183153.P859098538315350481

`A110813(n)%A069138(n+1)`
-/

namespace A183153.P859098538315350481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A110813 n) (A069138 (n + 1))

end

end A183153.P859098538315350481

namespace A183153

/-- `A110813(n)%A069138(n+1)` -/
def P859098538315350481.Spec : Prop :=
  ∀ n, P859098538315350481.a n = A183153 n

end A183153

/-! ## A183153.P13184504076871244702

`A110813(n)^A001221(A059268(n))`
-/

namespace A183153.P13184504076871244702
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110813 n : ℚ) ^ (A001221 (A059268 n).toNat : ℤ)

end

end A183153.P13184504076871244702

namespace A183153

/-- `A110813(n)^A001221(A059268(n))` -/
def P13184504076871244702.Spec : Prop :=
  ∀ n, P13184504076871244702.a n = (A183153 n : ℚ)

end A183153

/-!
# A183154: T(n,k) is the number of order-preserving partial isometries (of an n-chain) of fixed k (fix of alpha is the number of fixed points of alpha).

The programs for A183154, the canonical program `A183154.P14301540790163699873` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183154 has offset 0).

The definition of A183154 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183154.P18408143750283961678

`(char[∑[n]]+1)*A091918(n)-A198954(n)`
-/

namespace A183154.P18408143750283961678
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = n then 1 else 0) + 1 : ℕ) : ℤ) * A091918 n - A198954 n

end

end A183154.P18408143750283961678

namespace A183154

/-- `(char[∑[n]]+1)*A091918(n)-A198954(n)` -/
def P18408143750283961678.Spec : Prop :=
  ∀ n, P18408143750283961678.a n = A183154 n

end A183154

/-! ## A183154.P14301540790163699873

`A005803(A130296(1+n))+A007318(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A183154

/-- `A005803(A130296(1+n))+A007318(n)` -/
def P14301540790163699873.Spec : Prop :=
  ∀ n, P14301540790163699873.a n = A183154 n

theorem P14301540790163699873.correct : P14301540790163699873.Spec := by
  intro n
  simp only [A183154]

end A183154

/-! ## A183154.P10387294474444833940

`A007318(n)+2*A000295(A158821(n))`
-/

namespace A183154.P10387294474444833940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + 2 * A000295 (A158821 n).toNat

end

end A183154.P10387294474444833940

namespace A183154

/-- `A007318(n)+2*A000295(A158821(n))` -/
def P10387294474444833940.Spec : Prop :=
  ∀ n, P10387294474444833940.a n = A183154 n

end A183154

/-! ## A183154.P10682916609429903657

`A005803(A130296(n+1))+abs(A108086(n))`
-/

namespace A183154.P10682916609429903657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005803 (A130296 (n + 1)).toNat + |A108086 n|

end

end A183154.P10682916609429903657

namespace A183154

/-- `A005803(A130296(n+1))+abs(A108086(n))` -/
def P10682916609429903657.Spec : Prop :=
  ∀ n, P10682916609429903657.a n = A183154 n

end A183154

/-! ## A183154.P394108249282069838

`A005803(A130296(n+1))+abs(A117440(n))`
-/

namespace A183154.P394108249282069838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005803 (A130296 (n + 1)).toNat + |A117440 n|

end

end A183154.P394108249282069838

namespace A183154

/-- `A005803(A130296(n+1))+abs(A117440(n))` -/
def P394108249282069838.Spec : Prop :=
  ∀ n, P394108249282069838.a n = A183154 n

end A183154

/-! ## A183154.P2061630772763794266

`A005803(A130296(n+1))+sqrt(A008459(n))`
-/

namespace A183154.P2061630772763794266
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A005803 (A130296 (n + 1)).toNat : ℝ) + Real.sqrt (A008459 n : ℝ)

end

end A183154.P2061630772763794266

namespace A183154

/-- `A005803(A130296(n+1))+sqrt(A008459(n))` -/
def P2061630772763794266.Spec : Prop :=
  ∀ n, P2061630772763794266.a n = (A183154 n : ℝ)

end A183154

/-! ## A183154.P14845260021893414093

`A005803(A130296(n+1))+Δ[A102363(n)]`
-/

namespace A183154.P14845260021893414093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005803 (A130296 (n + 1)).toNat + (f1 (n + 1) - f1 n)

end

end A183154.P14845260021893414093

namespace A183154

/-- `A005803(A130296(n+1))+Δ[A102363(n)]` -/
def P14845260021893414093.Spec : Prop :=
  ∀ n, P14845260021893414093.a n = A183154 n

end A183154

/-! ## A183154.P16534859059037373656

`A005803(A130296(n+1))+A014473(n)+1`
-/

namespace A183154.P16534859059037373656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005803 (A130296 (n + 1)).toNat + (A014473 n + 1)

end

end A183154.P16534859059037373656

namespace A183154

/-- `A005803(A130296(n+1))+A014473(n)+1` -/
def P16534859059037373656.Spec : Prop :=
  ∀ n, P16534859059037373656.a n = A183154 n

end A183154

/-!
# A183155: The number of order-preserving partial isometries (of an n-chain) of fix zero (fix of alpha = 0). Equivalently, the number of order-preserving partial derangement isometries (of an n-chain).

The programs for A183155, the canonical program `A183155.P5859391603233512906` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183155 has offset 0).

The definition of A183155 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183155.P9455790187131269994

`ogf((1-3x+4x^2)/(1-4x+5x^2-2x^3))`
-/

namespace A183155.P9455790187131269994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 4] [1, -4, 5, -2] n

end

end A183155.P9455790187131269994

namespace A183155

/-- `ogf((1-3x+4x^2)/(1-4x+5x^2-2x^3))` -/
def P9455790187131269994.Spec : Prop :=
  ∀ n, P9455790187131269994.a n = A183155 n

/-- Found by the tactic `generating_function`. -/
theorem P9455790187131269994.correct : P9455790187131269994.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183155, Nat.add_sub_cancel, A183155.P9455790187131269994.a, A183155.P5859391603233512906.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A183155

/-! ## A183155.P5859391603233512906

`2^(n+1)-(2*n+1)`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183155

/-- `2^(n+1)-(2*n+1)` -/
def P5859391603233512906.Spec : Prop :=
  ∀ n, P5859391603233512906.a n = A183155 n

theorem P5859391603233512906.correct : P5859391603233512906.Spec := by
  intro n
  simp only [A183155]

end A183155

/-! ## A183155.P2393092672083941624

`2*a(n-1)+2*n-3` with `a(0)=1`
-/

namespace A183155.P2393092672083941624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + (2 * n : ℤ) - 3

end

end A183155.P2393092672083941624

namespace A183155

/-- `2*a(n-1)+2*n-3` -/
def P2393092672083941624.Spec : Prop :=
  ∀ n, P2393092672083941624.a n = A183155 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2393092672083941624.correct : P2393092672083941624.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A183155, Nat.add_sub_cancel, A183155.P2393092672083941624.a, A183155.P5859391603233512906.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A183155, Nat.add_sub_cancel, A183155.P2393092672083941624.a, A183155.P5859391603233512906.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A183155

/-! ## A183155.P12405548816094869061

`∑[xor(-2^n, -2)]`
-/

namespace A183155.P12405548816094869061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-(2 ^ n : ℤ)) (-2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183155.P12405548816094869061

namespace A183155

/-- `∑[xor(-2^n, -2)]` -/
def P12405548816094869061.Spec : Prop :=
  ∀ n, P12405548816094869061.a n = A183155 n

end A183155

/-! ## A183155.P9814609851208438299

`xor(2*n, ∑[2^n])`
-/

namespace A183155.P9814609851208438299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A183155.P9814609851208438299

namespace A183155

/-- `xor(2*n, ∑[2^n])` -/
def P9814609851208438299.Spec : Prop :=
  ∀ n, (P9814609851208438299.a n : ℤ) = A183155 n

end A183155

/-! ## A183155.P685603413312408372

`xor(n, ∑[2^n])-n`
-/

namespace A183155.P685603413312408372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor n (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - (n : ℤ)

end

end A183155.P685603413312408372

namespace A183155

/-- `xor(n, ∑[2^n])-n` -/
def P685603413312408372.Spec : Prop :=
  ∀ n, P685603413312408372.a n = A183155 n

end A183155

/-! ## A183155.P9827565808080887627

`∑[abs(2-2^and(n, n))]`
-/

namespace A183155.P9827565808080887627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (2 ^ Nat.land n n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183155.P9827565808080887627

namespace A183155

/-- `∑[abs(2-2^and(n, n))]` -/
def P9827565808080887627.Spec : Prop :=
  ∀ n, P9827565808080887627.a n = A183155 n

end A183155

/-! ## A183155.P1344234876925899603

`and(∑[2^n], Δ[-n²])`
-/

namespace A183155.P1344234876925899603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (f2 (n + 1) - f2 n)

end

end A183155.P1344234876925899603

namespace A183155

/-- `and(∑[2^n], Δ[-n²])` -/
def P1344234876925899603.Spec : Prop :=
  ∀ n, P1344234876925899603.a n = A183155 n

end A183155

/-! ## A183155.P8732312969949779031

`∑[ogf((1-3x+4x^2)/(1-3x+2x^2))]`
-/

namespace A183155.P8732312969949779031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 4] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183155.P8732312969949779031

namespace A183155

/-- `∑[ogf((1-3x+4x^2)/(1-3x+2x^2))]` -/
def P8732312969949779031.Spec : Prop :=
  ∀ n, P8732312969949779031.a n = A183155 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8732312969949779031.correct : P8732312969949779031.Spec := by
  sequence_tactic Tactics.keepers_merged [A183155] [A183155.P8732312969949779031.f1, A183155.P8732312969949779031.a, A183155.P5859391603233512906.a] []

end A183155

/-! ## A183155.P12091361446089936351

`∑[2*xor(1, a(n-1))]` with `a(0)=1`
-/

namespace A183155.P12091361446089936351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * Nat.xor 1 (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183155.P12091361446089936351

namespace A183155

/-- `∑[2*xor(1, a(n-1))]` -/
def P12091361446089936351.Spec : Prop :=
  ∀ n, (P12091361446089936351.a n : ℤ) = A183155 n

end A183155

/-! ## A183155.P11502486488605440250

`∑[2^n]-lcm(2, 2*n)`
-/

namespace A183155.P11502486488605440250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.lcm 2 (2 * n) : ℤ)

end

end A183155.P11502486488605440250

namespace A183155

/-- `∑[2^n]-lcm(2, 2*n)` -/
def P11502486488605440250.Spec : Prop :=
  ∀ n, P11502486488605440250.a n = A183155 n

end A183155

/-! ## A183155.P9665413791181483395

`or(1, ∑[2^n]-2*n)`
-/

namespace A183155.P9665413791181483395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (2 * n : ℤ))

end

end A183155.P9665413791181483395

namespace A183155

/-- `or(1, ∑[2^n]-2*n)` -/
def P9665413791181483395.Spec : Prop :=
  ∀ n, P9665413791181483395.a n = A183155 n

end A183155

/-! ## A183155.P2841515380683023484

`2^(n+1)-record[xor(1, n)]`
-/

namespace A183155.P2841515380683023484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ)

end

end A183155.P2841515380683023484

namespace A183155

/-- `2^(n+1)-record[xor(1, n)]` -/
def P2841515380683023484.Spec : Prop :=
  ∀ n, P2841515380683023484.a n = A183155 n

end A183155

/-! ## A183155.P18372745411064732326

`-or(2*n, ∑[-2^n])`
-/

namespace A183155.P18372745411064732326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor (2 * n : ℤ) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A183155.P18372745411064732326

namespace A183155

/-- `-or(2*n, ∑[-2^n])` -/
def P18372745411064732326.Spec : Prop :=
  ∀ n, P18372745411064732326.a n = A183155 n

end A183155

/-! ## A183155.P1441462662205318775

`∑[2*(a(n-1)+1)]` with `a(0)=1, a(1)=0`
-/

namespace A183155.P1441462662205318775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  2 * (f1 (n - 1) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183155.P1441462662205318775

namespace A183155

/-- `∑[2*(a(n-1)+1)]` -/
def P1441462662205318775.Spec : Prop :=
  ∀ n, (P1441462662205318775.a n : ℤ) = A183155 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1441462662205318775.correct : P1441462662205318775.Spec := by
  sequence_tactic Tactics.keepers_merged [A183155] [A183155.P1441462662205318775.f1, A183155.P1441462662205318775.a, A183155.P5859391603233512906.a] []

end A183155

/-! ## A183155.P8353992572372804602

`∑[2*or(1, a(n-1))]` with `a(0)=1, a(1)=0`
-/

namespace A183155.P8353992572372804602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  2 * Nat.lor 1 (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183155.P8353992572372804602

namespace A183155

/-- `∑[2*or(1, a(n-1))]` -/
def P8353992572372804602.Spec : Prop :=
  ∀ n, (P8353992572372804602.a n : ℤ) = A183155 n

end A183155

/-! ## A183155.P12665740880703534525

`2*(a(n-1)+n)-3` with `a(0)=1`
-/

namespace A183155.P12665740880703534525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) + (n : ℤ)) - 3

end

end A183155.P12665740880703534525

namespace A183155

/-- `2*(a(n-1)+n)-3` -/
def P12665740880703534525.Spec : Prop :=
  ∀ n, P12665740880703534525.a n = A183155 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12665740880703534525.correct : P12665740880703534525.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A183155, Nat.add_sub_cancel, A183155.P12665740880703534525.a, A183155.P5859391603233512906.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A183155, Nat.add_sub_cancel, A183155.P12665740880703534525.a, A183155.P5859391603233512906.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A183155

/-! ## A183155.P10179440345746272994

`a(n-1)+2^n-2` with `a(0)=1`
-/

namespace A183155.P10179440345746272994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ((2 ^ n : ℤ) - 2)

end

end A183155.P10179440345746272994

namespace A183155

/-- `a(n-1)+2^n-2` -/
def P10179440345746272994.Spec : Prop :=
  ∀ n, P10179440345746272994.a n = A183155 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10179440345746272994.correct : P10179440345746272994.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A183155, Nat.add_sub_cancel, A183155.P10179440345746272994.a, A183155.P5859391603233512906.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A183155, Nat.add_sub_cancel, A183155.P10179440345746272994.a, A183155.P5859391603233512906.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A183155

/-! ## A183155.P7983950647798911503

`or(2^n, a(n-1))-2` with `a(0)=1`
-/

namespace A183155.P7983950647798911503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (2 ^ n : ℤ) (a (n - 1)) - 2

end

end A183155.P7983950647798911503

namespace A183155

/-- `or(2^n, a(n-1))-2` -/
def P7983950647798911503.Spec : Prop :=
  ∀ n, P7983950647798911503.a n = A183155 n

end A183155

/-! ## A183155.P15537369147260437871

`∑[∑[2*a(n-1)]]` with `a(0)=1, a(1)=-1, a(2)=2`
-/

namespace A183155.P15537369147260437871
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 2] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183155.P15537369147260437871

namespace A183155

/-- `∑[∑[2*a(n-1)]]` -/
def P15537369147260437871.Spec : Prop :=
  ∀ n, P15537369147260437871.a n = A183155 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15537369147260437871.correct : P15537369147260437871.Spec := by
  sequence_tactic Tactics.keepers_merged [A183155] [A183155.P15537369147260437871.f2, A183155.P15537369147260437871.f1, A183155.P15537369147260437871.a, A183155.P5859391603233512906.a] []

end A183155

/-!
# A183156: The number T(n) of isometries of all subspaces of the finite metric space {1,2,...,n} (as a subspace of the reals with the Euclidean metric).

The programs for A183156, the canonical program `A183156.P3829462642693290082` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183156 has offset 0).

The definition of A183156 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183156.P8759228758602777952

`ogf((1-3x+6x^2-2x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A183156.P8759228758602777952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 6, -2] [1, -5, 9, -7, 2] n

end

end A183156.P8759228758602777952

namespace A183156

/-- `ogf((1-3x+6x^2-2x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P8759228758602777952.Spec : Prop :=
  ∀ n, P8759228758602777952.a n = A183156 n

/-- Found by the tactic `generating_function`. -/
theorem P8759228758602777952.correct : P8759228758602777952.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183156, Nat.add_sub_cancel, A183156.P8759228758602777952.a, A183156.P3829462642693290082.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A183156

/-! ## A183156.P3829462642693290082

`2*a(n-1)+n²-1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183156

/-- `2*a(n-1)+n²-1` -/
def P3829462642693290082.Spec : Prop :=
  ∀ n, P3829462642693290082.a n = A183156 n

theorem P3829462642693290082.correct : P3829462642693290082.Spec := by
  intro n
  simp only [A183156]

end A183156

/-! ## A183156.P10644907384627306657

`3*2^(n+1)-(n+2)²-1`
-/

namespace A183156.P10644907384627306657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * 2 ^ (n + 1) : ℤ) - ((n + 2) ^ 2 : ℤ) - 1

end

end A183156.P10644907384627306657

namespace A183156

/-- `3*2^(n+1)-(n+2)²-1` -/
def P10644907384627306657.Spec : Prop :=
  ∀ n, P10644907384627306657.a n = A183156 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10644907384627306657.correct : P10644907384627306657.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A183156, Nat.add_sub_cancel, A183156.P10644907384627306657.a, A183156.P3829462642693290082.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A183156, Nat.add_sub_cancel, A183156.P10644907384627306657.a, A183156.P3829462642693290082.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A183156

/-! ## A183156.P12833746697730108629

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=2, a(2)=7, a(3)=22`
-/

namespace A183156.P12833746697730108629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 7, 22] fun n a =>
  5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4)

end

end A183156.P12833746697730108629

namespace A183156

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P12833746697730108629.Spec : Prop :=
  ∀ n, P12833746697730108629.a n = A183156 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12833746697730108629.correct : P12833746697730108629.Spec := by
  sequence_tactic Tactics.keepers_merged [A183156] [A183156.P12833746697730108629.a, A183156.P3829462642693290082.a] []

end A183156

/-! ## A183156.P11630933977408678844

`2*a(n-1)+n²-1` with `a(0)=1`
-/

namespace A183156.P11630933977408678844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + ((n ^ 2 : ℤ) - 1)

end

end A183156.P11630933977408678844

namespace A183156

/-- `2*a(n-1)+n²-1` -/
def P11630933977408678844.Spec : Prop :=
  ∀ n, P11630933977408678844.a n = A183156 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11630933977408678844.correct : P11630933977408678844.Spec := by
  intro n
  simp only [A183156, Nat.add_sub_cancel, A183156.P11630933977408678844.a, A183156.P3829462642693290082.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A183156

/-! ## A183156.P615490494911412799

`∑{#}[n, #²*2^(n-#)]+1`
-/

namespace A183156.P615490494911412799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k ^ 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) + 1

end

end A183156.P615490494911412799

namespace A183156

/-- `∑{#}[n, #²*2^(n-#)]+1` -/
def P615490494911412799.Spec : Prop :=
  ∀ n, P615490494911412799.a n = (A183156 n : ℚ)

end A183156

/-! ## A183156.P1085743223502715264

`∑[∑[2*(a(n-1)+1)]]` with `a(0)=1, a(1)=0, a(2)=4`
-/

namespace A183156.P1085743223502715264
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 4] fun n f2 =>
  2 * (f2 (n - 1) + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183156.P1085743223502715264

namespace A183156

/-- `∑[∑[2*(a(n-1)+1)]]` -/
def P1085743223502715264.Spec : Prop :=
  ∀ n, (P1085743223502715264.a n : ℤ) = A183156 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1085743223502715264.correct : P1085743223502715264.Spec := by
  sequence_tactic Tactics.keepers_merged [A183156] [A183156.P1085743223502715264.f2, A183156.P1085743223502715264.f1, A183156.P1085743223502715264.a, A183156.P3829462642693290082.a] []

end A183156

/-! ## A183156.P1961124413406106020

`1-(2*(1-a(n-1))-n²)` with `a(0)=1`
-/

namespace A183156.P1961124413406106020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (2 * (1 - a (n - 1)) - (n ^ 2 : ℤ))

end

end A183156.P1961124413406106020

namespace A183156

/-- `1-(2*(1-a(n-1))-n²)` -/
def P1961124413406106020.Spec : Prop :=
  ∀ n, P1961124413406106020.a n = A183156 n

/-- Found by the tactic `unfold_ring`. -/
theorem P1961124413406106020.correct : P1961124413406106020.Spec := by
  intro n
  simp only [A183156, Nat.add_sub_cancel, A183156.P1961124413406106020.a, A183156.P3829462642693290082.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A183156

/-! ## A183156.P4740758208790613081

`floor(2*a(n-1))+n*n-1` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A183156.P4740758208790613081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + (n * n : ℤ) - 1

end

end A183156.P4740758208790613081

namespace A183156

/-- `floor(2*a(n-1))+n*n-1` -/
def P4740758208790613081.Spec : Prop :=
  ∀ n, P4740758208790613081.a n = A183156 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4740758208790613081.correct : P4740758208790613081.Spec := by
  intro n
  simp only [A183156, Nat.add_sub_cancel, A183156.P4740758208790613081.a, A183156.P3829462642693290082.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A183156

/-! ## A183156.P11973833034014234680

`(n+1)*(n-1)+2*a(n-1)` with `a(0)=1`
-/

namespace A183156.P11973833034014234680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) * ((n : ℤ) - 1) + 2 * a (n - 1)

end

end A183156.P11973833034014234680

namespace A183156

/-- `(n+1)*(n-1)+2*a(n-1)` -/
def P11973833034014234680.Spec : Prop :=
  ∀ n, P11973833034014234680.a n = A183156 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11973833034014234680.correct : P11973833034014234680.Spec := by
  sequence_tactic Tactics.keepers_merged [A183156] [A183156.P11973833034014234680.a, A183156.P3829462642693290082.a] []

end A183156

/-! ## A183156.P5832827675257697918

`a(n-1)+a(n-1)+n²-1` with `a(0)=1`
-/

namespace A183156.P5832827675257697918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + (n ^ 2 : ℤ)) - 1

end

end A183156.P5832827675257697918

namespace A183156

/-- `a(n-1)+a(n-1)+n²-1` -/
def P5832827675257697918.Spec : Prop :=
  ∀ n, P5832827675257697918.a n = A183156 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5832827675257697918.correct : P5832827675257697918.Spec := by
  intro n
  simp only [A183156, Nat.add_sub_cancel, A183156.P5832827675257697918.a, A183156.P3829462642693290082.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A183156

/-! ## A183156.P1168319448142417015

`∑[∑[a(n-1)+a(n-1)+2]]` with `a(0)=1, a(1)=0, a(2)=4`
-/

namespace A183156.P1168319448142417015
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 4] fun n f2 =>
  f2 (n - 1) + (f2 (n - 1) + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183156.P1168319448142417015

namespace A183156

/-- `∑[∑[a(n-1)+a(n-1)+2]]` -/
def P1168319448142417015.Spec : Prop :=
  ∀ n, (P1168319448142417015.a n : ℤ) = A183156 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P1168319448142417015.correct : P1168319448142417015.Spec := by
  sequence_tactic Tactics.offset_window_closers [A183156] [A183156.P1168319448142417015.f2, A183156.P1168319448142417015.f1, A183156.P1168319448142417015.a, A183156.P3829462642693290082.a] []

end A183156

/-! ## A183156.P10342680697083032318

`a(n-1)-(∑[a(n-1)-2]-a(n-1))` with `a(0)=1`
-/

namespace A183156.P10342680697083032318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - (∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1))

end

end A183156.P10342680697083032318

namespace A183156

/-- `a(n-1)-(∑[a(n-1)-2]-a(n-1))` -/
def P10342680697083032318.Spec : Prop :=
  ∀ n, P10342680697083032318.a n = A183156 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10342680697083032318.correct : P10342680697083032318.Spec := by
  sequence_tactic Tactics.keepers_merged [A183156] [A183156.P10342680697083032318.f1, A183156.P10342680697083032318.a, A183156.P3829462642693290082.a] []

end A183156

/-! ## A183156.P11339883411797278715

`∑[or(1, A050488(n))]`
-/

namespace A183156.P11339883411797278715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A050488 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183156.P11339883411797278715

namespace A183156

/-- `∑[or(1, A050488(n))]` -/
def P11339883411797278715.Spec : Prop :=
  ∀ n, P11339883411797278715.a n = A183156 n

end A183156

/-! ## A183156.P17799609489108226876

`∑[A077802(n)-n]`
-/

namespace A183156.P17799609489108226876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077802 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183156.P17799609489108226876

namespace A183156

/-- `∑[A077802(n)-n]` -/
def P17799609489108226876.Spec : Prop :=
  ∀ n, P17799609489108226876.a n = A183156 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17799609489108226876.correct : P17799609489108226876.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183156] [A183156.P17799609489108226876.f1, A183156.P17799609489108226876.a, A183156.P3829462642693290082.a] [A077802, A077802.P10514780311267771554.a]

end A183156

/-! ## A183156.P16511604976715496705

`record[A290114(n)-n²]`
-/

namespace A183156.P16511604976715496705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290114 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183156.P16511604976715496705

namespace A183156

/-- `record[A290114(n)-n²]` -/
def P16511604976715496705.Spec : Prop :=
  ∀ n, P16511604976715496705.a n = A183156 n

end A183156

/-! ## A183156.P2874346821018149996

`∑[A068156(n)-2*n]`
-/

namespace A183156.P2874346821018149996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068156 n - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183156.P2874346821018149996

namespace A183156

/-- `∑[A068156(n)-2*n]` -/
def P2874346821018149996.Spec : Prop :=
  ∀ n, P2874346821018149996.a n = A183156 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2874346821018149996.correct : P2874346821018149996.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183156] [A183156.P2874346821018149996.f1, A183156.P2874346821018149996.a, A183156.P3829462642693290082.a] [A068156, A068156.P1770333181684600762.a]

end A183156

/-! ## A183156.P5699149724363630124

`∑[∑[abs(2-A111286(n+1))]]`
-/

namespace A183156.P5699149724363630124
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A111286 (n + 1)|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183156.P5699149724363630124

namespace A183156

/-- `∑[∑[abs(2-A111286(n+1))]]` -/
def P5699149724363630124.Spec : Prop :=
  ∀ n, P5699149724363630124.a n = A183156 n

end A183156

/-!
# A183157: Triangle read by rows: T(n,k) is the number of partial isometries of an n-chain of height k (height of alpha = |Im(alpha)|).

The programs for A183157, there is no canonical definition to state claims against.
-/

/-! ## A183157.P17830167276955351980

`A020639(A233543(n))*A183153(n)`
-/

namespace A183157.P17830167276955351980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A233543 n).toNat * A183153 n

end

end A183157.P17830167276955351980

/-!
# A183159: The number of partial isometries (of an n-chain) of fix zero (fix of alpha = 0). Equivalently, the number of partial derangement isometries (of an n-chain).

The programs for A183159, the canonical program `A183159.P213649662217461683` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183159 has offset 0).

The definition of A183159 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183159.P213649662217461683

`ogf((1-2x+10x^3-3x^4)/(1-3x-x^2+11x^3-12x^4+4x^5))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183159

/-- `ogf((1-2x+10x^3-3x^4)/(1-3x-x^2+11x^3-12x^4+4x^5))` -/
def P213649662217461683.Spec : Prop :=
  ∀ n, P213649662217461683.a n = A183159 n

theorem P213649662217461683.correct : P213649662217461683.Spec := by
  intro n
  simp only [A183159]

end A183159

/-! ## A183159.P9239487381901080605

`(51*2^n+(-2)^n-40)/12-n*(n+3)`
-/

namespace A183159.P9239487381901080605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((51 * 2 ^ n : ℤ) + (-2) ^ n - 40 : ℚ) / 12 - (n * (n + 3) : ℚ)

end

end A183159.P9239487381901080605

namespace A183159

/-- `(51*2^n+(-2)^n-40)/12-n*(n+3)` -/
def P9239487381901080605.Spec : Prop :=
  ∀ n, P9239487381901080605.a n = (A183159 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9239487381901080605.correct : P9239487381901080605.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183159, Nat.add_sub_cancel, A183159.P9239487381901080605.a, A183159.P213649662217461683.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A183159

/-! ## A183159.P17607023634104319340

`∑[A075255(A029744(n+1)²)]`
-/

namespace A183159.P17607023634104319340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075255 (A029744 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183159.P17607023634104319340

namespace A183159

/-- `∑[A075255(A029744(n+1)²)]` -/
def P17607023634104319340.Spec : Prop :=
  ∀ n, P17607023634104319340.a n = A183159 n

end A183159

/-! ## A183159.P3767012841570364401

`A183158(∑[n])`
-/

namespace A183159.P3767012841570364401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183158 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A183159.P3767012841570364401

namespace A183159

/-- `A183158(∑[n])` -/
def P3767012841570364401.Spec : Prop :=
  ∀ n, P3767012841570364401.a n = A183159 n

end A183159

/-!
# A183160: a(n) = Sum_{k=0..n} C(n+k,n-k)*C(2*n-k,k).

The programs for A183160, the canonical program `A183160.P1542570291105877101` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183160 has offset 0).

The definition of A183160 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n+#, n-#)*C(2*n-#, #)]` (program `A183160.P1542570291105877101`, by `A183160.P1542570291105877101.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A183160.P1542570291105877101

`∑{#}[n, C(n+#, n-#)*C(2*n-#, #)]`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183160

/-- `∑{#}[n, C(n+#, n-#)*C(2*n-#, #)]` -/
def P1542570291105877101.Spec : Prop :=
  ∀ n, (P1542570291105877101.a n : ℤ) = A183160 n

theorem P1542570291105877101.correct : P1542570291105877101.Spec := by
  intro n
  simp only [A183160]

end A183160

/-! ## A183160.P13192070827363733420

`∑{#}[n, A171822(C(n+1, 2)+#)]`
-/

namespace A183160.P13192070827363733420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A171822 (Nat.choose (n + 1) 2 + k)

end

end A183160.P13192070827363733420

namespace A183160

/-- `∑{#}[n, A171822(C(n+1, 2)+#)]` -/
def P13192070827363733420.Spec : Prop :=
  ∀ n, P13192070827363733420.a n = A183160 n

end A183160

/-! ## A183160.P595566968906696668

`∑{#}[n, A183161(#)*A183161(n-#)]`
-/

namespace A183160.P595566968906696668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A183161 k * A183161 (n - k)

end

end A183160.P595566968906696668

namespace A183160

/-- `∑{#}[n, A183161(#)*A183161(n-#)]` -/
def P595566968906696668.Spec : Prop :=
  ∀ n, P595566968906696668.a n = A183160 n

end A183160

/-! ## A183160.P16305277124611039888

`∑{#}[n, (-2)^(n-#)*C(3*n+1, #)]`
-/

namespace A183160.P16305277124611039888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (3 * n + 1) k : ℚ)

end

end A183160.P16305277124611039888

namespace A183160

/-- `∑{#}[n, (-2)^(n-#)*C(3*n+1, #)]` -/
def P16305277124611039888.Spec : Prop :=
  ∀ n, P16305277124611039888.a n = (A183160 n : ℚ)

end A183160

/-! ## A183160.P12380418983078638362

`∑{#}[n, C(2*n+#, #)*cos((n+#)*π)]`
-/

namespace A183160.P12380418983078638362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (2 * n + k) k : ℝ) * Real.cos ((n + k : ℝ) * Real.pi)

end

end A183160.P12380418983078638362

namespace A183160

/-- `∑{#}[n, C(2*n+#, #)*cos((n+#)*π)]` -/
def P12380418983078638362.Spec : Prop :=
  ∀ n, P12380418983078638362.a n = (A183160 n : ℝ)

end A183160

/-! ## A183160.P6410572220647430983

`A109244(∑[4*n])`
-/

namespace A183160.P6410572220647430983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109244 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A183160.P6410572220647430983

namespace A183160

/-- `A109244(∑[4*n])` -/
def P6410572220647430983.Spec : Prop :=
  ∀ n, P6410572220647430983.a n = A183160 n

end A183160

/-! ## A183160.P6796971840150683446

`abs(A158454(∑[4*n]))`
-/

namespace A183160.P6796971840150683446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A158454 (∑ j ∈ Finset.range (n + 1), f1 j)|

end

end A183160.P6796971840150683446

namespace A183160

/-- `abs(A158454(∑[4*n]))` -/
def P6796971840150683446.Spec : Prop :=
  ∀ n, P6796971840150683446.a n = A183160 n

end A183160

/-! ## A183160.P10705095570865122766

`A123521(n*Δ[n²])`
-/

namespace A183160.P10705095570865122766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123521 ((n : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A183160.P10705095570865122766

namespace A183160

/-- `A123521(n*Δ[n²])` -/
def P10705095570865122766.Spec : Prop :=
  ∀ n, P10705095570865122766.a n = A183160 n

end A183160

/-! ## A183160.P8781035587940311632

`A201635(A056220(n+1))`
-/

namespace A183160.P8781035587940311632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201635 (A056220 (n + 1)).toNat

end

end A183160.P8781035587940311632

namespace A183160

/-- `A201635(A056220(n+1))` -/
def P8781035587940311632.Spec : Prop :=
  ∀ n, P8781035587940311632.a n = A183160 n

end A183160

/-!
# A183161: Self-convolution equals A183160.

The programs for A183161, there is no canonical definition to state claims against.
-/

/-! ## A183161.P2176289114854395419

`A265911(A002203(n)²)`
-/

namespace A183161.P2176289114854395419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265911 (A002203 n ^ 2).toNat

end

end A183161.P2176289114854395419

/-! ## A183161.P9800029938342011118

`A194245(A001108(n)+3)`
-/

namespace A183161.P9800029938342011118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194245 (A001108 n + 3).toNat

end

end A183161.P9800029938342011118

/-!
# A183162: Least integer k such that floor(k*sqrt(n+1)) > k*sqrt(n).

The programs for A183162, there is no canonical definition to state claims against.
-/

/-! ## A183162.P3122068418240928323

`A275817(n)-Δ[A048760(n)]`
-/

namespace A183162.P3122068418240928323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048760 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275817 n - (f1 (n + 1) - f1 n)

end

end A183162.P3122068418240928323

/-! ## A183162.P13336618566792076856

`A275817(n)/Δ[A061887(n)]`
-/

namespace A183162.P13336618566792076856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061887 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275817 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A183162.P13336618566792076856

/-! ## A183162.P3361171772537863680

`gcd(Δ[A000196(n)], A275817(n))`
-/

namespace A183162.P3361171772537863680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A275817 n)

end

end A183162.P3361171772537863680

/-! ## A183162.P2675958646235530958

`A275817(n)^A151878(Δ[A000196(n)])`
-/

namespace A183162.P2675958646235530958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275817 n : ℚ) ^ (A151878 (f1 (n + 1) - f1 n).toNat : ℤ)

end

end A183162.P2675958646235530958

/-! ## A183162.P17677642011981118661

`A275817(n)^A151909(Δ[A000196(n)])`
-/

namespace A183162.P17677642011981118661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275817 n : ℚ) ^ (A151909 (f1 (n + 1) - f1 n).toNat : ℤ)

end

end A183162.P17677642011981118661

/-! ## A183162.P11215769924659486295

`A275817(n)^A178334(A003285(n+1))`
-/

namespace A183162.P11215769924659486295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275817 n : ℚ) ^ (A178334 (A003285 (n + 1)).toNat : ℤ)

end

end A183162.P11215769924659486295

/-!
# A183163: Least integer k such that floor(k*log(n+1))>k*log(n).

The programs for A183163, there is no canonical definition to state claims against.
-/

/-! ## A183163.P17531263200386828948

`floor(A227634(n+1)+acot(n))`
-/

namespace A183163.P17531263200386828948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A227634 (n + 1) : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

end

end A183163.P17531263200386828948

/-! ## A183163.P3330103109540004837

`A227634(ceil(2/(n+1))²+n)`
-/

namespace A183163.P3330103109540004837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227634 (⌈2 / (n + 1 : ℚ)⌉ ^ 2 + (n : ℤ)).toNat

end

end A183163.P3330103109540004837

/-! ## A183163.P6404644256840260278

`A227634(1+n)+A000007(n)`
-/

namespace A183163.P6404644256840260278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227634 (1 + n) + A000007 n

end

end A183163.P6404644256840260278

/-! ## A183163.P2492044317677107685

`A227634(n+1)+A151878(n)`
-/

namespace A183163.P2492044317677107685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227634 (n + 1) + A151878 n

end

end A183163.P2492044317677107685

/-! ## A183163.P7565260792148613772

`A227634(n+1)+A151909(n)`
-/

namespace A183163.P7565260792148613772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227634 (n + 1) + A151909 n

end

end A183163.P7565260792148613772

/-! ## A183163.P17837240518581881322

`A227634(n+1)+A151933(n)`
-/

namespace A183163.P17837240518581881322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227634 (n + 1) + A151933 n

end

end A183163.P17837240518581881322

/-! ## A183163.P284325030672212484

`A054977(n)*A227634(n+1)`
-/

namespace A183163.P284325030672212484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n * A227634 (n + 1)

end

end A183163.P284325030672212484

/-! ## A183163.P16280212792332023915

`A227634(n+1)+C(2, comp[A000032(n)])`
-/

namespace A183163.P16280212792332023915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227634 (n + 1) + (Nat.choose 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) : ℤ)

end

end A183163.P16280212792332023915

/-! ## A183163.P11235739403781302793

`A227634(n+1)+A000010(n+2)%2`
-/

namespace A183163.P11235739403781302793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227634 (n + 1) + Int.tmod (A000010 (n + 2)) 2

end

end A183163.P11235739403781302793

/-!
# A183165: G.f.: Sum_{n>=0} [Sum_{k>=0} C(n+k-1,k)^2*x^k]^n * x^n.

The programs for A183165, there is no canonical definition to state claims against.
-/

/-! ## A183165.P1833262646214616906

`A332086(∑[A193651(n)])`
-/

namespace A183165.P1833262646214616906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193651 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332086 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A183165.P1833262646214616906

/-! ## A183165.P17913461453562655969

`A285870(A124529(n)+1)`
-/

namespace A183165.P17913461453562655969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285870 (A124529 n + 1).toNat

end

end A183165.P17913461453562655969

/-!
# A183166: G.f.: Sum_{n>=0} [Sum_{k=0..n} C(n,k)^2*x^k]^n*x^n.

The programs for A183166, there is no canonical definition to state claims against.
-/

/-! ## A183166.P7661039716744656402

`A063272(∑[A215708(n)])`
-/

namespace A183166.P7661039716744656402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215708 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063272 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A183166.P7661039716744656402

/-! ## A183166.P1937716129100385902

`A113993(A129922(n+1))`
-/

namespace A183166.P1937716129100385902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113993 (A129922 (n + 1)).toNat

end

end A183166.P1937716129100385902

/-!
# A183168: Number of partitions of n^2 into three distinct primes.

The programs for A183168, there is no canonical definition to state claims against.
-/

/-! ## A183168.P1693794161246658956

`A125688((1+n)²)`
-/

namespace A183168.P1693794161246658956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125688 ((1 + n) ^ 2)

end

end A183168.P1693794161246658956

/-! ## A183168.P7851206175818262562

`∑{p}[A000040(n+1), A125688((n+1)*A000720(#))]`
-/

namespace A183168.P7851206175818262562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A125688 ((n + 1 : ℤ) * A000720 p).toNat

end

end A183168.P7851206175818262562

/-!
# A183169: Tree generated by the squares.

The programs for A183169, there is no canonical definition to state claims against.
-/

/-! ## A183169.P10707811740757048953

`A334866(n)-A333359(A246006(n))`
-/

namespace A183169.P10707811740757048953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334866 n - A333359 (A246006 n).toNat

end

end A183169.P10707811740757048953

/-!
# A183172: Ordering of the numbers in set S generated by these rules: 1 is in S, and if n is in S then floor(r*n) and floor(s*n) are in S, where r=sqrt(2) and s=r/(r-1).

The programs for A183172, there is no canonical definition to state claims against.
-/

/-! ## A183172.P2659839624226151189

`comp[A183173(1+n)-1]+1`
-/

namespace A183172.P2659839624226151189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183173 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A183172.P2659839624226151189

/-! ## A183172.P8962818364951145680

`eq[char[A183173(n+1)], A000007(n)]`
-/

namespace A183172.P8962818364951145680
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183173 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A183172.P8962818364951145680

/-! ## A183172.P1947205923789463060

`eq[char[A183173(n+1)], A000038(n)]`
-/

namespace A183172.P1947205923789463060
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183173 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A183172.P1947205923789463060

/-! ## A183172.P18333982911037276454

`eq[A189078(n+1), A189081(n+1)]+1`
-/

namespace A183172.P18333982911037276454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189078 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189081 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A183172.P18333982911037276454

/-! ## A183172.P6774628964396894144

`eq[char[A183173(n+1)], A134746(2*n)]`
-/

namespace A183172.P6774628964396894144
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183173 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134746 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A183172.P6774628964396894144

/-! ## A183172.P14390565129147453487

`eq[char[A183173(n+1)], A151933(n)]`
-/

namespace A183172.P14390565129147453487
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183173 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A183172.P14390565129147453487

/-!
# A183173: Ordering of the numbers in set S generated by these rules: 2 is in S, and if n is in S then floor(r*n) and floor(s*n) are in S, where r=sqrt(2) and s=r/(r-1).

The programs for A183173, there is no canonical definition to state claims against.
-/

/-! ## A183173.P3651354902579328926

`eq[char[A183172(n+1)], A000007(n)]`
-/

namespace A183173.P3651354902579328926
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183172 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A183173.P3651354902579328926

/-! ## A183173.P3951328689698467483

`eq[char[A183172(n+1)], A000038(n)]`
-/

namespace A183173.P3951328689698467483
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183172 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A183173.P3951328689698467483

/-! ## A183173.P15914222599010056530

`eq[char[A183172(n+1)], A266070(2*n)]`
-/

namespace A183173.P15914222599010056530
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183172 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266070 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A183173.P15914222599010056530

/-! ## A183173.P4808980012825752037

`eq[char[A183172(n+1)], A151909(n)]`
-/

namespace A183173.P4808980012825752037
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183172 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151909 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A183173.P4808980012825752037

/-! ## A183173.P876026012833650862

`eq[char[A183172(n+1)], A151933(n)]`
-/

namespace A183173.P876026012833650862
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183172 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A183173.P876026012833650862

/-!
# A183174: Numbers k such that (10^(2k+1) - 6*10^k - 1)/3 is prime.

The programs for A183174, there is no canonical definition to state claims against.
-/

/-! ## A183174.P10474770280963723517

`(A077775(n+1)-1)/2`
-/

namespace A183174.P10474770280963723517
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077775 (n + 1) - 1 : ℚ) / 2

end

end A183174.P10474770280963723517

/-! ## A183174.P73796208017258657

`floor(A077775(n+1)/2)`
-/

namespace A183174.P73796208017258657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077775 (n + 1) : ℚ) / 2⌋

end

end A183174.P73796208017258657

/-! ## A183174.P10020337705383489582

`A014682(A077775(n+1)-1)`
-/

namespace A183174.P10020337705383489582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A077775 (n + 1) - 1).toNat

end

end A183174.P10020337705383489582

/-! ## A183174.P8967143123893440876

`A273943(A077775(n+1)-1)`
-/

namespace A183174.P8967143123893440876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A077775 (n + 1) - 1).toNat

end

end A183174.P8967143123893440876

/-!
# A183175: Numbers k such that (10^(2k+1) + 6*10^k - 1)/3 is prime.

The programs for A183175, there is no canonical definition to state claims against.
-/

/-! ## A183175.P6426284603491157751

`(A077784(n+1)-1)/2`
-/

namespace A183175.P6426284603491157751
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077784 (n + 1) - 1 : ℚ) / 2

end

end A183175.P6426284603491157751

/-! ## A183175.P11206918681484818878

`floor(A077784(n+1)/2)`
-/

namespace A183175.P11206918681484818878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077784 (n + 1) : ℚ) / 2⌋

end

end A183175.P11206918681484818878

/-! ## A183175.P14067141796799524988

`A004524(A077784(n+1))`
-/

namespace A183175.P14067141796799524988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A077784 (n + 1)).toNat

end

end A183175.P14067141796799524988

/-! ## A183175.P902272527022536514

`A140106(A077784(n+1)+1)`
-/

namespace A183175.P902272527022536514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (A077784 (n + 1) + 1).toNat

end

end A183175.P902272527022536514

/-! ## A183175.P4580034857721900562

`A001281(A077784(n+1)-1)`
-/

namespace A183175.P4580034857721900562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A077784 (n + 1) - 1).toNat

end

end A183175.P4580034857721900562

/-!
# A183176: Numbers k such that (10^(2k+1) + 12*10^k - 1)/3 is prime.

The programs for A183176, there is no canonical definition to state claims against.
-/

/-! ## A183176.P13946437619835036704

`(A077790(n+1)-1)/2`
-/

namespace A183176.P13946437619835036704
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077790 (n + 1) - 1 : ℚ) / 2

end

end A183176.P13946437619835036704

/-! ## A183176.P5028604088719653974

`floor(A077790(n+1)/2)`
-/

namespace A183176.P5028604088719653974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077790 (n + 1) : ℚ) / 2⌋

end

end A183176.P5028604088719653974

/-! ## A183176.P6143926845771438713

`A014682(A077790(n+1)-1)`
-/

namespace A183176.P6143926845771438713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A077790 (n + 1) - 1).toNat

end

end A183176.P6143926845771438713

/-! ## A183176.P2208073599842710167

`A273943(A077790(n+1)-1)`
-/

namespace A183176.P2208073599842710167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A077790 (n + 1) - 1).toNat

end

end A183176.P2208073599842710167

/-!
# A183177: Numbers k such that (10^(2*k+1)+15*10^k-1)/3 is prime.

The programs for A183177, there is no canonical definition to state claims against.
-/

/-! ## A183177.P7037631728998596995

`(A077792(n+1)-1)/2`
-/

namespace A183177.P7037631728998596995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077792 (n + 1) - 1 : ℚ) / 2

end

end A183177.P7037631728998596995

/-! ## A183177.P3546095438023486476

`floor(A077792(n+1)/2)`
-/

namespace A183177.P3546095438023486476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077792 (n + 1) : ℚ) / 2⌋

end

end A183177.P3546095438023486476

/-! ## A183177.P13154675200723783913

`A014682(A077792(n+1)-1)`
-/

namespace A183177.P13154675200723783913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A077792 (n + 1) - 1).toNat

end

end A183177.P13154675200723783913

/-! ## A183177.P8734753966074234608

`A326139(A077792(n+1)-1)`
-/

namespace A183177.P8734753966074234608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326139 (A077792 (n + 1) - 1).toNat

end

end A183177.P8734753966074234608

/-!
# A183179: Numbers k such that 7*(10^(2*k+1)-1)/9 - 3*10^k is prime.

The programs for A183179, there is no canonical definition to state claims against.
-/

/-! ## A183179.P2957799095494206571

`(A077781(n+1)-1)/2`
-/

namespace A183179.P2957799095494206571
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077781 (n + 1) - 1 : ℚ) / 2

end

end A183179.P2957799095494206571

/-! ## A183179.P7394782174561350447

`floor(A077781(n+1)/2)`
-/

namespace A183179.P7394782174561350447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077781 (n + 1) : ℚ) / 2⌋

end

end A183179.P7394782174561350447

/-! ## A183179.P2872066582807732837

`A014682(A077781(n+1)-1)`
-/

namespace A183179.P2872066582807732837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A077781 (n + 1) - 1).toNat

end

end A183179.P2872066582807732837

/-! ## A183179.P5492435775038838987

`A273943(A077781(n+1)-1)`
-/

namespace A183179.P5492435775038838987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A077781 (n + 1) - 1).toNat

end

end A183179.P5492435775038838987

/-! ## A183179.P14682580833995174950

`A302042(A077781(n+1)-1)`
-/

namespace A183179.P14682580833995174950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302042 (A077781 (n + 1) - 1).toNat

end

end A183179.P14682580833995174950

/-!
# A183180: Numbers k such that (7*10^(2k+1) - 18*10^k - 7)/9 is prime.

The programs for A183180, there is no canonical definition to state claims against.
-/

/-! ## A183180.P13798790212849857588

`A122330(∑[∑[A037456(n)]])`
-/

namespace A183180.P13798790212849857588
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037456 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122330 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A183180.P13798790212849857588

/-! ## A183180.P4239184040569487917

`A089862(xor(2, A107316(n+1)))`
-/

namespace A183180.P4239184040569487917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089862 (Int.xor 2 (A107316 (n + 1))).toNat

end

end A183180.P4239184040569487917

/-!
# A183181: Numbers k such that (7*10^(2*k+1) - 9*10^k - 7)/9 is prime.

The programs for A183181, there is no canonical definition to state claims against.
-/

/-! ## A183181.P16501328372663757406

`(A077788(n+1)-1)/2`
-/

namespace A183181.P16501328372663757406
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077788 (n + 1) - 1 : ℚ) / 2

end

end A183181.P16501328372663757406

/-! ## A183181.P9355815056590060388

`floor(A077788(n+1)/2)`
-/

namespace A183181.P9355815056590060388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077788 (n + 1) : ℚ) / 2⌋

end

end A183181.P9355815056590060388

/-! ## A183181.P3304459915546474618

`A273943(A077788(n+1)-1)`
-/

namespace A183181.P3304459915546474618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A077788 (n + 1) - 1).toNat

end

end A183181.P3304459915546474618

/-! ## A183181.P10456773249082727220

`A014682(A077788(n+1)-1)`
-/

namespace A183181.P10456773249082727220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A077788 (n + 1) - 1).toNat

end

end A183181.P10456773249082727220

/-! ## A183181.P8351454116121598605

`A318518(A077788(n+1)-1)`
-/

namespace A183181.P8351454116121598605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318518 (A077788 (n + 1) - 1).toNat

end

end A183181.P8351454116121598605

/-!
# A183182: Numbers k such that (7*10^(2*k+1) + 9*10^k - 7)/9 is prime.

The programs for A183182, there is no canonical definition to state claims against.
-/

/-! ## A183182.P8174373421033624738

`(A077793(n+1)-1)/2`
-/

namespace A183182.P8174373421033624738
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077793 (n + 1) - 1 : ℚ) / 2

end

end A183182.P8174373421033624738

/-! ## A183182.P8466115029522541669

`floor(A077793(n+1)/2)`
-/

namespace A183182.P8466115029522541669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077793 (n + 1) : ℚ) / 2⌋

end

end A183182.P8466115029522541669

/-! ## A183182.P3412595902026613860

`A332893(A077793(n+1)-1)`
-/

namespace A183182.P3412595902026613860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332893 (A077793 (n + 1) - 1).toNat

end

end A183182.P3412595902026613860

/-!
# A183183: Numbers k such that (7*10^(2*k+1)+18*10^k-7)/9 is prime.

The programs for A183183, there is no canonical definition to state claims against.
-/

/-! ## A183183.P3850154738525334827

`(A077796(n+1)-1)/2`
-/

namespace A183183.P3850154738525334827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077796 (n + 1) - 1 : ℚ) / 2

end

end A183183.P3850154738525334827

/-! ## A183183.P3869155369462778197

`floor(A077796(n+1)/2)`
-/

namespace A183183.P3869155369462778197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077796 (n + 1) : ℚ) / 2⌋

end

end A183183.P3869155369462778197

/-! ## A183183.P16914778937424319664

`A014682(A077796(n+1)-1)`
-/

namespace A183183.P16914778937424319664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A077796 (n + 1) - 1).toNat

end

end A183183.P16914778937424319664

/-! ## A183183.P3621430429444741788

`A302042(A077796(n+1)-1)`
-/

namespace A183183.P3621430429444741788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302042 (A077796 (n + 1) - 1).toNat

end

end A183183.P3621430429444741788

/-!
# A183184: Numbers k such that 10^(2*k+1)-8*10^k-1 is prime.

The programs for A183184, there is no canonical definition to state claims against.
-/

/-! ## A183184.P16398064221391305232

`(A077776(n+1)-1)/2`
-/

namespace A183184.P16398064221391305232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077776 (n + 1) - 1 : ℚ) / 2

end

end A183184.P16398064221391305232

/-! ## A183184.P8593301455111235023

`floor(A077776(n+1)/2)`
-/

namespace A183184.P8593301455111235023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077776 (n + 1) : ℚ) / 2⌋

end

end A183184.P8593301455111235023

/-! ## A183184.P1843337051670483032

`A004526(A077776(n+1))`
-/

namespace A183184.P1843337051670483032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A077776 (n + 1)).toNat

end

end A183184.P1843337051670483032

/-!
# A183185: Numbers k such that 10^(2*k+1)-5*10^k-1 is prime.

The programs for A183185, there is no canonical definition to state claims against.
-/

/-! ## A183185.P5064352266167606163

`(A077782(n+1)-1)/2`
-/

namespace A183185.P5064352266167606163
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077782 (n + 1) - 1 : ℚ) / 2

end

end A183185.P5064352266167606163

/-! ## A183185.P3994046230638066129

`floor(A077782(n+1)/2)`
-/

namespace A183185.P3994046230638066129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077782 (n + 1) : ℚ) / 2⌋

end

end A183185.P3994046230638066129

/-! ## A183185.P12271792346385034474

`A014682(A077782(n+1)-1)`
-/

namespace A183185.P12271792346385034474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A077782 (n + 1) - 1).toNat

end

end A183185.P12271792346385034474

/-!
# A183186: Numbers k such that 10^(2k+1) - 4*10^k - 1 is prime.

The programs for A183186, there is no canonical definition to state claims against.
-/

/-! ## A183186.P2419702581357919195

`(A077786(n+1)-1)/2`
-/

namespace A183186.P2419702581357919195
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077786 (n + 1) - 1 : ℚ) / 2

end

end A183186.P2419702581357919195

/-! ## A183186.P4360431654528960015

`floor(A077786(n+1)/2)`
-/

namespace A183186.P4360431654528960015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077786 (n + 1) : ℚ) / 2⌋

end

end A183186.P4360431654528960015

/-!
# A183187: Numbers k such that 10^(2*k+1) - 10^k - 1 is prime.

The programs for A183187, there is no canonical definition to state claims against.
-/

/-! ## A183187.P15462544407751355175

`(A077794(n+1)-1)/2`
-/

namespace A183187.P15462544407751355175
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077794 (n + 1) - 1 : ℚ) / 2

end

end A183187.P15462544407751355175

/-! ## A183187.P4725385005206684214

`floor(A077794(n+1)/2)`
-/

namespace A183187.P4725385005206684214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077794 (n + 1) : ℚ) / 2⌋

end

end A183187.P4725385005206684214

/-! ## A183187.P9012671232152418484

`A014682(A077794(n+1)-1)`
-/

namespace A183187.P9012671232152418484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A077794 (n + 1) - 1).toNat

end

end A183187.P9012671232152418484

/-!
# A183188: a(n) = 3*a(n-1) + a(n-3) with a(0)=1, a(1)=2, a(2)=6.

The programs for A183188, the canonical program `A183188.P17568360898630000309` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183188 has offset 0).

The definition of A183188 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)+a(n-3)` (program `A183188.P17568360898630000309`, by `A183188.P17568360898630000309.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A183188.P10719086780829685656

`ogf((1-x)/(1-3x-x^3))`
-/

namespace A183188.P10719086780829685656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -3, 0, -1] n

end

end A183188.P10719086780829685656

namespace A183188

/-- `ogf((1-x)/(1-3x-x^3))` -/
def P10719086780829685656.Spec : Prop :=
  ∀ n, P10719086780829685656.a n = A183188 n

/-- Found by the tactic `generating_function`. -/
theorem P10719086780829685656.correct : P10719086780829685656.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183188, Nat.add_sub_cancel, A183188.P10719086780829685656.a, A183188.P17568360898630000309.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A183188

/-! ## A183188.P17568360898630000309

`3*a(n-1)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=6`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183188

/-- `3*a(n-1)+a(n-3)` -/
def P17568360898630000309.Spec : Prop :=
  ∀ n, (P17568360898630000309.a n : ℤ) = A183188 n

theorem P17568360898630000309.correct : P17568360898630000309.Spec := by
  intro n
  simp only [A183188]

end A183188

/-! ## A183188.P212288373628159250

`4*a(n-1)-(a(n-1)-a(n-3))` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A183188.P212288373628159250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  4 * a (n - 1) - (a (n - 1) - a (n - 3))

end

end A183188.P212288373628159250

namespace A183188

/-- `4*a(n-1)-(a(n-1)-a(n-3))` -/
def P212288373628159250.Spec : Prop :=
  ∀ n, P212288373628159250.a n = A183188 n

/-- Found by the tactic `keepers_merged`. -/
theorem P212288373628159250.correct : P212288373628159250.Spec := by
  sequence_tactic Tactics.keepers_merged [A183188] [A183188.P212288373628159250.a, A183188.P17568360898630000309.a] []

end A183188

/-! ## A183188.P8633095513324555250

`a(n-1)+a(n-1)+a(n-1)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A183188.P8633095513324555250
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) + a (n - 3)))

end

end A183188.P8633095513324555250

namespace A183188

/-- `a(n-1)+a(n-1)+a(n-1)+a(n-3)` -/
def P8633095513324555250.Spec : Prop :=
  ∀ n, (P8633095513324555250.a n : ℤ) = A183188 n

/-- Found by the tactic `unfold_ring`. -/
theorem P8633095513324555250.correct : P8633095513324555250.Spec := by
  intro n
  simp only [A183188, Nat.add_sub_cancel, A183188.P8633095513324555250.a, A183188.P17568360898630000309.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A183188

/-! ## A183188.P4986601566831166017

`∑[A098183(n)]`
-/

namespace A183188.P4986601566831166017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098183 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183188.P4986601566831166017

namespace A183188

/-- `∑[A098183(n)]` -/
def P4986601566831166017.Spec : Prop :=
  ∀ n, P4986601566831166017.a n = A183188 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4986601566831166017.correct : P4986601566831166017.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183188] [A183188.P4986601566831166017.f1, A183188.P4986601566831166017.a, A183188.P17568360898630000309.a] [A098183, A098183.P6841517833286598056.a]

end A183188

/-! ## A183188.P4086715642461272721

`Δ[A052541(n+2)%A052541(n+1)]`
-/

namespace A183188.P4086715642461272721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A052541 (n + 2)) (A052541 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183188.P4086715642461272721

namespace A183188

/-- `Δ[A052541(n+2)%A052541(n+1)]` -/
def P4086715642461272721.Spec : Prop :=
  ∀ n, P4086715642461272721.a n = A183188 n

end A183188

/-!
# A183189: Triangle T(n,k), read by rows, given by (2, 1, 0, 0, 0, 0, 0, 0, 0, ...) DELTA (0, 1/2, -1/2, 0, 0, 0, 0, 0, 0, 0, ...) where DELTA is the operator defined in A084938.

The programs for A183189, the canonical program `A183189.P6982382598312524647` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183189 has offset 0).

The definition of A183189 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183189.P6982382598312524647

`3*T(n-1,k)+T(n-2,k-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183189

/-- `3*T(n-1,k)+T(n-2,k-1)` -/
def P6982382598312524647.Spec : Prop :=
  ∀ n, (P6982382598312524647.a n : ℤ) = A183189 n

theorem P6982382598312524647.correct : P6982382598312524647.Spec := by
  intro n
  simp only [A183189]

end A183189

/-!
# A183190: Triangle T(n,k), read by rows, given by (1, 1, 0, 0, 0, 0, 0, 0, 0, ...) DELTA (0, 1, 0, 0, 0, 0, 0, 0, 0, ...) where DELTA is the operator defined in A084938.

The programs for A183190, the canonical program `A183190.P1963320732204725572` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183190 has offset 0).

The definition of A183190 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183190.P1963320732204725572

`2*T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=0`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183190

/-- `2*T(n-1,k)+T(n-1,k-1)` -/
def P1963320732204725572.Spec : Prop :=
  ∀ n, (P1963320732204725572.a n : ℤ) = A183190 n

theorem P1963320732204725572.correct : P1963320732204725572.Spec := by
  intro n
  simp only [A183190]

end A183190

/-! ## A183190.P16944516037247146202

`T(n-1,k)+T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=0`
-/

namespace A183190.P16944516037247146202
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 0] fun n a =>
  SequenceMachineLib.triUp a n + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A183190.P16944516037247146202

namespace A183190

/-- `T(n-1,k)+T(n-1,k)+T(n-1,k-1)` -/
def P16944516037247146202.Spec : Prop :=
  ∀ n, (P16944516037247146202.a n : ℤ) = A183190 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16944516037247146202.correct : P16944516037247146202.Spec := by
  intro n
  simp only [A183190, Nat.add_sub_cancel, A183190.P16944516037247146202.a, A183190.P1963320732204725572.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A183190

/-! ## A183190.P2933377510627584919

`T(n-1,k-1)-2*(T(n-1,k)-2*T(n-1,k))` with `a(0)=1, a(1)=1, a(2)=0`
-/

namespace A183190.P2933377510627584919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0] fun n a =>
  SequenceMachineLib.triUpLeft a n - 2 * (SequenceMachineLib.triUp a n - 2 * SequenceMachineLib.triUp a n)

end

end A183190.P2933377510627584919

namespace A183190

/-- `T(n-1,k-1)-2*(T(n-1,k)-2*T(n-1,k))` -/
def P2933377510627584919.Spec : Prop :=
  ∀ n, P2933377510627584919.a n = A183190 n

end A183190

/-! ## A183190.P13737646597561395144

`A200139(n)-T(n,k-1)` with `a(0)=1`
-/

namespace A183190.P13737646597561395144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A200139 n - SequenceMachineLib.triLeft a n

end

end A183190.P13737646597561395144

namespace A183190

/-- `A200139(n)-T(n,k-1)` -/
def P13737646597561395144.Spec : Prop :=
  ∀ n, P13737646597561395144.a n = A183190 n

end A183190

/-! ## A183190.P8907372283527238934

`a(n-1)-A251636(n)` with `a(0)=1, a(1)=1`
-/

namespace A183190.P8907372283527238934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - A251636 n

end

end A183190.P8907372283527238934

namespace A183190

/-- `a(n-1)-A251636(n)` -/
def P8907372283527238934.Spec : Prop :=
  ∀ n, P8907372283527238934.a n = A183190 n

end A183190

/-! ## A183190.P18099552210737886461

`A193788(n)%A123966(n)`
-/

namespace A183190.P18099552210737886461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A193788 n) (A123966 n)

end

end A183190.P18099552210737886461

namespace A183190

/-- `A193788(n)%A123966(n)` -/
def P18099552210737886461.Spec : Prop :=
  ∀ n, P18099552210737886461.a n = A183190 n

end A183190

/-! ## A183190.P17487371871535679084

`lcm(A071919(n), A193788(n))`
-/

namespace A183190.P17487371871535679084
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A071919 n) (A193788 n)

end

end A183190.P17487371871535679084

namespace A183190

/-- `lcm(A071919(n), A193788(n))` -/
def P17487371871535679084.Spec : Prop :=
  ∀ n, (P17487371871535679084.a n : ℤ) = A183190 n

end A183190

/-! ## A183190.P10026488769609202842

`Δ[A089633(n)]*A071919(n)`
-/

namespace A183190.P10026488769609202842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089633 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A071919 n

end

end A183190.P10026488769609202842

namespace A183190

/-- `Δ[A089633(n)]*A071919(n)` -/
def P10026488769609202842.Spec : Prop :=
  ∀ n, P10026488769609202842.a n = A183190 n

end A183190

/-! ## A183190.P16746975090787694817

`A071919(n)*A155038(n+1)`
-/

namespace A183190.P16746975090787694817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071919 n * A155038 (n + 1)

end

end A183190.P16746975090787694817

namespace A183190

/-- `A071919(n)*A155038(n+1)` -/
def P16746975090787694817.Spec : Prop :=
  ∀ n, P16746975090787694817.a n = A183190 n

end A183190

/-! ## A183190.P13727504522975031149

`abs(A000007(n)+∑[A118800(n)]-1)`
-/

namespace A183190.P13727504522975031149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118800 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000007 n + (∑ j ∈ Finset.range (n + 1), f1 j - 1)|

end

end A183190.P13727504522975031149

namespace A183190

/-- `abs(A000007(n)+∑[A118800(n)]-1)` -/
def P13727504522975031149.Spec : Prop :=
  ∀ n, P13727504522975031149.a n = A183190 n

end A183190

/-! ## A183190.P10656119589328879045

`A011782(A025581(n))*A071919(n)`
-/

namespace A183190.P10656119589328879045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A025581 n).toNat * A071919 n

end

end A183190.P10656119589328879045

namespace A183190

/-- `A011782(A025581(n))*A071919(n)` -/
def P10656119589328879045.Spec : Prop :=
  ∀ n, P10656119589328879045.a n = A183190 n

end A183190

/-! ## A183190.P1002281898332572924

`A038207(A000007(n)+n)-A200139(n)`
-/

namespace A183190.P1002281898332572924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038207 (A000007 n + (n : ℤ)).toNat - A200139 n

end

end A183190.P1002281898332572924

namespace A183190

/-- `A038207(A000007(n)+n)-A200139(n)` -/
def P1002281898332572924.Spec : Prop :=
  ∀ n, P1002281898332572924.a n = A183190 n

end A183190

/-! ## A183190.P14474667307937831865

`A000007(n)-(A200139(n)-A038207(n))`
-/

namespace A183190.P14474667307937831865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n - (A200139 n - A038207 n)

end

end A183190.P14474667307937831865

namespace A183190

/-- `A000007(n)-(A200139(n)-A038207(n))` -/
def P14474667307937831865.Spec : Prop :=
  ∀ n, P14474667307937831865.a n = A183190 n

end A183190

/-! ## A183190.P17505973023336766425

`A038207(n)-A057427(n)*A200139(n)`
-/

namespace A183190.P17505973023336766425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038207 n - A057427 n * A200139 n

end

end A183190.P17505973023336766425

namespace A183190

/-- `A038207(n)-A057427(n)*A200139(n)` -/
def P17505973023336766425.Spec : Prop :=
  ∀ n, P17505973023336766425.a n = A183190 n

end A183190

/-! ## A183190.P15608116508582805077

`A057728(n+2)*A071919(n)`
-/

namespace A183190.P15608116508582805077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057728 (n + 2) * A071919 n

end

end A183190.P15608116508582805077

namespace A183190

/-- `A057728(n+2)*A071919(n)` -/
def P15608116508582805077.Spec : Prop :=
  ∀ n, P15608116508582805077.a n = A183190 n

end A183190

/-! ## A183190.P12794323911960715391

`A000010(A130321(n))*A071919(n)`
-/

namespace A183190.P12794323911960715391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A130321 n).toNat * A071919 n

end

end A183190.P12794323911960715391

namespace A183190

/-- `A000010(A130321(n))*A071919(n)` -/
def P12794323911960715391.Spec : Prop :=
  ∀ n, P12794323911960715391.a n = A183190 n

end A183190

/-! ## A183190.P2366400676830008915

`A029635(∑[n])-∑[A251636(n)]`
-/

namespace A183190.P2366400676830008915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251636 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 (∑ j ∈ Finset.range (n + 1), f1 j) - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A183190.P2366400676830008915

namespace A183190

/-- `A029635(∑[n])-∑[A251636(n)]` -/
def P2366400676830008915.Spec : Prop :=
  ∀ n, P2366400676830008915.a n = A183190 n

end A183190

/-!
# A183191: Triangle T(n,m) = coefficient of x^n in expansion of [x/(1-x-x^2-x^3-x^4-2*x^5)]^m = sum(n>=m, T(n,m) x^n).

The programs for A183191, there is no canonical definition to state claims against.
-/

/-! ## A183191.P4719714187595056735

`or(A003849(A281526(n+1)), A105306(n+1))`
-/

namespace A183191.P4719714187595056735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003849 (A281526 (n + 1)).toNat) (A105306 (n + 1))

end

end A183191.P4719714187595056735

/-! ## A183191.P10529161284737478869

`A105306(n+1)+A016389(A119502(n))`
-/

namespace A183191.P10529161284737478869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105306 (n + 1) + A016389 (A119502 n).toNat

end

end A183191.P10529161284737478869

/-! ## A183191.P12725891500241390264

`A185284(A055248(n))+A105306(n+1)`
-/

namespace A183191.P12725891500241390264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A055248 n).toNat + A105306 (n + 1)

end

end A183191.P12725891500241390264

/-! ## A183191.P11230377606314616972

`A185284(A109435(n))+A105306(n+1)`
-/

namespace A183191.P11230377606314616972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A109435 n).toNat + A105306 (n + 1)

end

end A183191.P11230377606314616972

/-! ## A183191.P8680966905455964309

`or(A105306(n+1), A112609(A324170(n+1)))`
-/

namespace A183191.P8680966905455964309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A105306 (n + 1)) (A112609 (A324170 (n + 1)).toNat)

end

end A183191.P8680966905455964309

/-!
# A183194: Final prime of first member of A019518 that is divisible by 3^n.

The programs for A183194, there is no canonical definition to state claims against.
-/

/-! ## A183194.P12548412662425918941

`A000040(A183195(n+1))`
-/

namespace A183194.P12548412662425918941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A183195 (n + 1)).toNat

end

end A183194.P12548412662425918941

/-! ## A183194.P4445263078050672842

`A008578(A183195(n+1)+1)`
-/

namespace A183194.P4445263078050672842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A183195 (n + 1) + 1).toNat

end

end A183194.P4445263078050672842

/-! ## A183194.P4496670013896353807

`A064555(A183195(n+1)+1)`
-/

namespace A183194.P4496670013896353807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064555 (A183195 (n + 1) + 1).toNat

end

end A183194.P4496670013896353807

/-! ## A183194.P9895327592476913376

`A182986(A183195(n+1)+1)`
-/

namespace A183194.P9895327592476913376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A183195 (n + 1) + 1).toNat

end

end A183194.P9895327592476913376

/-! ## A183194.P11797774910056284833

`A045319(A183195(n+1)-1)`
-/

namespace A183194.P11797774910056284833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A183195 (n + 1) - 1).toNat

end

end A183194.P11797774910056284833

/-!
# A183195: Pi function of the primes given in A183194.

The programs for A183195, there is no canonical definition to state claims against.
-/

/-! ## A183195.P2823288388272277219

`A000720(A183194(n+1))`
-/

namespace A183195.P2823288388272277219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A183194 (n + 1)).toNat

end

end A183195.P2823288388272277219

/-! ## A183195.P258600605455958708

`A061395(or(1, A183194(n+1)))`
-/

namespace A183195.P258600605455958708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (Int.lor 1 (A183194 (n + 1))).toNat

end

end A183195.P258600605455958708

/-!
# A183198: Least integer k such that Floor(k*(n+1)^(2/3))<k*n^(2/3).

The programs for A183198, there is no canonical definition to state claims against.
-/

/-! ## A183198.P4777999040687972550

`A001221(A118818(n+1)+A000081(n+3))`
-/

namespace A183198.P4777999040687972550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A118818 (n + 1) + A000081 (n + 3)).toNat

end

end A183198.P4777999040687972550

/-! ## A183198.P12026686538121477727

`A318277(A056040(n))+A081603(2*(n+1))`
-/

namespace A183198.P12026686538121477727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318277 (A056040 n).toNat + A081603 (2 * (n + 1))

end

end A183198.P12026686538121477727

/-! ## A183198.P7655412699952384231

`A005681(A368151(3*n+2)-A280161(n+1))`
-/

namespace A183198.P7655412699952384231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005681 (A368151 (3 * n + 2) - A280161 (n + 1)).toNat

end

end A183198.P7655412699952384231

/-! ## A183198.P5195468914486226232

`A177025(A231037(2*n+5)+A052905(3*n+2))`
-/

namespace A183198.P5195468914486226232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177025 (A231037 (2 * n + 5) + A052905 (3 * n + 2)).toNat

end

end A183198.P5195468914486226232

/-! ## A183198.P7068265415377892930

`A375001(∑[A325325(n)])`
-/

namespace A183198.P7068265415377892930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325325 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375001 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A183198.P7068265415377892930

/-!
# A183199: Least integer k such that Floor(k*f(n+1))>k*f(n), where f(n)=(n^2)/(1+n^2).

The programs for A183199, the canonical program `A183199.P3979631176222440767` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183199 has offset 1).

The definition of A183199 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183199.P3979631176222440767

`(1+n)²+2`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183199

/-- `(1+n)²+2` -/
def P3979631176222440767.Spec : Prop :=
  ∀ n, (P3979631176222440767.a n : ℤ) = A183199 (n + 1)

theorem P3979631176222440767.correct : P3979631176222440767.Spec := by
  intro n
  simp only [A183199, Nat.add_sub_cancel]

end A183199

/-! ## A183199.P532504666575306106

`or(2, xor(n, -1)²)`
-/

namespace A183199.P532504666575306106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (Int.xor (n : ℤ) (-1) ^ 2)

end

end A183199.P532504666575306106

namespace A183199

/-- `or(2, xor(n, -1)²)` -/
def P532504666575306106.Spec : Prop :=
  ∀ n, P532504666575306106.a n = A183199 (n + 1)

end A183199

/-! ## A183199.P10263958608789294852

`xor(2, xor(n, -1)²)`
-/

namespace A183199.P10263958608789294852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (Int.xor (n : ℤ) (-1) ^ 2)

end

end A183199.P10263958608789294852

namespace A183199

/-- `xor(2, xor(n, -1)²)` -/
def P10263958608789294852.Spec : Prop :=
  ∀ n, P10263958608789294852.a n = A183199 (n + 1)

end A183199

/-! ## A183199.P8000356158197200822

`or(2, (1+n)^2)`
-/

namespace A183199.P8000356158197200822
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 ((1 + n) ^ 2)

end

end A183199.P8000356158197200822

namespace A183199

/-- `or(2, (1+n)^2)` -/
def P8000356158197200822.Spec : Prop :=
  ∀ n, (P8000356158197200822.a n : ℤ) = A183199 (n + 1)

end A183199

/-! ## A183199.P9784710688382622033

`xor(2, (1+n)^2)`
-/

namespace A183199.P9784710688382622033
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 ((1 + n) ^ 2)

end

end A183199.P9784710688382622033

namespace A183199

/-- `xor(2, (1+n)^2)` -/
def P9784710688382622033.Spec : Prop :=
  ∀ n, (P9784710688382622033.a n : ℤ) = A183199 (n + 1)

end A183199

/-! ## A183199.P12210082650865501107

`record[or(2, (1-n)²)]`
-/

namespace A183199.P12210082650865501107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 ((1 - (n : ℤ)) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183199.P12210082650865501107

namespace A183199

/-- `record[or(2, (1-n)²)]` -/
def P12210082650865501107.Spec : Prop :=
  ∀ n, P12210082650865501107.a n = A183199 (n + 1)

end A183199

/-! ## A183199.P5874732642905811828

`record[(1-n)^2+2]`
-/

namespace A183199.P5874732642905811828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2 + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183199.P5874732642905811828

namespace A183199

/-- `record[(1-n)^2+2]` -/
def P5874732642905811828.Spec : Prop :=
  ∀ n, P5874732642905811828.a n = A183199 (n + 1)

end A183199

/-! ## A183199.P10843335358558988004

`∑[2+a(n-1)]` with `a(0)=3, a(1)=3`
-/

namespace A183199.P10843335358558988004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 3] fun n f1 =>
  2 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183199.P10843335358558988004

namespace A183199

/-- `∑[2+a(n-1)]` -/
def P10843335358558988004.Spec : Prop :=
  ∀ n, (P10843335358558988004.a n : ℤ) = A183199 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10843335358558988004.correct : P10843335358558988004.Spec := by
  sequence_tactic Tactics.keepers_merged [A183199] [A183199.P10843335358558988004.f1, A183199.P10843335358558988004.a, A183199.P3979631176222440767.a] []

end A183199

/-! ## A183199.P854296899941004524

`∑[ogf((3-3x+2x^2)/(1-2x+x^2))]`
-/

namespace A183199.P854296899941004524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -3, 2] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183199.P854296899941004524

namespace A183199

/-- `∑[ogf((3-3x+2x^2)/(1-2x+x^2))]` -/
def P854296899941004524.Spec : Prop :=
  ∀ n, P854296899941004524.a n = A183199 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P854296899941004524.correct : P854296899941004524.Spec := by
  sequence_tactic Tactics.keepers_merged [A183199] [A183199.P854296899941004524.f1, A183199.P854296899941004524.a, A183199.P3979631176222440767.a] []

end A183199

/-! ## A183199.P6301662605645029634

`ogf((3-3x+2x^2)/(1-3x+3x^2-x^3))`
-/

namespace A183199.P6301662605645029634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -3, 2] [1, -3, 3, -1] n

end

end A183199.P6301662605645029634

namespace A183199

/-- `ogf((3-3x+2x^2)/(1-3x+3x^2-x^3))` -/
def P6301662605645029634.Spec : Prop :=
  ∀ n, P6301662605645029634.a n = A183199 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6301662605645029634.correct : P6301662605645029634.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183199, Nat.add_sub_cancel, A183199.P6301662605645029634.a, A183199.P3979631176222440767.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A183199

/-! ## A183199.P8090024680197251429

`a(n-2)+4*n` with `a(0)=3, a(1)=6`
-/

namespace A183199.P8090024680197251429
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 6] fun n a =>
  a (n - 2) + 4 * n

end

end A183199.P8090024680197251429

namespace A183199

/-- `a(n-2)+4*n` -/
def P8090024680197251429.Spec : Prop :=
  ∀ n, (P8090024680197251429.a n : ℤ) = A183199 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P8090024680197251429.correct : P8090024680197251429.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A183199, Nat.add_sub_cancel, A183199.P8090024680197251429.a, A183199.P3979631176222440767.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h2 := ih m (by omega)
      simp only [A183199, Nat.add_sub_cancel, A183199.P8090024680197251429.a, A183199.P3979631176222440767.a, SequenceMachineLib.memo_apply] at h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h2 ⊢
      rw [h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A183199

/-! ## A183199.P1402128389906480906

`abs(record[n²-(2*n-3)])`
-/

namespace A183199.P1402128389906480906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - ((2 * n : ℤ) - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A183199.P1402128389906480906

namespace A183199

/-- `abs(record[n²-(2*n-3)])` -/
def P1402128389906480906.Spec : Prop :=
  ∀ n, P1402128389906480906.a n = A183199 (n + 1)

end A183199

/-! ## A183199.P10175245630000088226

`ceil(record[3-(ϕ-(1-n)²)])`
-/

namespace A183199.P10175245630000088226
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  3 - (Real.goldenRatio - ((1 - (n : ℤ)) ^ 2 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌉

end

end A183199.P10175245630000088226

namespace A183199

/-- `ceil(record[3-(ϕ-(1-n)²)])` -/
def P10175245630000088226.Spec : Prop :=
  ∀ n, P10175245630000088226.a n = A183199 (n + 1)

end A183199

/-! ## A183199.P2799219829820253482

`floor(record[4-(ϕ-(1-n)²)])`
-/

namespace A183199.P2799219829820253482
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  4 - (Real.goldenRatio - ((1 - (n : ℤ)) ^ 2 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌋

end

end A183199.P2799219829820253482

namespace A183199

/-- `floor(record[4-(ϕ-(1-n)²)])` -/
def P2799219829820253482.Spec : Prop :=
  ∀ n, P2799219829820253482.a n = A183199 (n + 1)

end A183199

/-! ## A183199.P4892235670966558241

`round(record[4-(ϕ-(1-n)²)])`
-/

namespace A183199.P4892235670966558241
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  4 - (Real.goldenRatio - ((1 - (n : ℤ)) ^ 2 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A183199.P4892235670966558241

namespace A183199

/-- `round(record[4-(ϕ-(1-n)²)])` -/
def P4892235670966558241.Spec : Prop :=
  ∀ n, P4892235670966558241.a n = A183199 (n + 1)

end A183199

/-! ## A183199.P12830332882636185681

`Δ[∑[∑[n+1]]+C(n, 3)]`
-/

namespace A183199.P12830332882636185681
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + Nat.choose n 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A183199.P12830332882636185681

namespace A183199

/-- `Δ[∑[∑[n+1]]+C(n, 3)]` -/
def P12830332882636185681.Spec : Prop :=
  ∀ n, P12830332882636185681.a n = A183199 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12830332882636185681.correct : P12830332882636185681.Spec := by
  sequence_tactic Tactics.offset_window_closers [A183199] [A183199.P12830332882636185681.f3, A183199.P12830332882636185681.f2, A183199.P12830332882636185681.f1, A183199.P12830332882636185681.a, A183199.P3979631176222440767.a] []

end A183199

/-! ## A183199.P14701434780619595132

`ceil(2/acot(∑[n+1])-n)`
-/

namespace A183199.P14701434780619595132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) - (n : ℝ)⌉

end

end A183199.P14701434780619595132

namespace A183199

/-- `ceil(2/acot(∑[n+1])-n)` -/
def P14701434780619595132.Spec : Prop :=
  ∀ n, P14701434780619595132.a n = A183199 (n + 1)

end A183199

/-! ## A183199.P14822880459084051273

`∑[or(2*n+1, ceil(acot(n)))]`
-/

namespace A183199.P14822880459084051273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 * n + 1 : ℤ) ⌈SequenceMachineLib.acot (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183199.P14822880459084051273

namespace A183199

/-- `∑[or(2*n+1, ceil(acot(n)))]` -/
def P14822880459084051273.Spec : Prop :=
  ∀ n, P14822880459084051273.a n = A183199 (n + 1)

end A183199

/-! ## A183199.P2284206691948624918

`∑[or(2*n+1, round(acot(n)))]`
-/

namespace A183199.P2284206691948624918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 * n + 1 : ℤ) (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183199.P2284206691948624918

namespace A183199

/-- `∑[or(2*n+1, round(acot(n)))]` -/
def P2284206691948624918.Spec : Prop :=
  ∀ n, P2284206691948624918.a n = A183199 (n + 1)

end A183199

/-! ## A183199.P4127770441295171355

`2-∑[a(n-1)-2]` with `a(0)=-1`
-/

namespace A183199.P4127770441295171355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f1 =>
  f1 (n - 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183199.P4127770441295171355

namespace A183199

/-- `2-∑[a(n-1)-2]` -/
def P4127770441295171355.Spec : Prop :=
  ∀ n, P4127770441295171355.a n = A183199 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4127770441295171355.correct : P4127770441295171355.Spec := by
  sequence_tactic Tactics.keepers_merged [A183199] [A183199.P4127770441295171355.f1, A183199.P4127770441295171355.a, A183199.P3979631176222440767.a] []

end A183199

