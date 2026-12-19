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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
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
import Seq.B001.C010
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C002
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
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A081300: Diagonal of square array A081297.

The programs for A081300, the canonical program `A081300.P6213025300963142357` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081300 has offset 0).

The definition of A081300 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081300.P6213025300963142357

`((n+1)^(n+3)-(-n)^(n+3))/(2*n+1)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081300

/-- `((n+1)^(n+3)-(-n)^(n+3))/(2*n+1)` -/
def P6213025300963142357.Spec : Prop :=
  ∀ n, P6213025300963142357.a n = (A081300 n : ℚ)

end A081300

/-! ## A081300.P1431003075080025472

`A081297((n+1)²+(n+2)²)`
-/

namespace A081300.P1431003075080025472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081297 ((n + 1) ^ 2 + (n + 2) ^ 2)

end

end A081300.P1431003075080025472

namespace A081300

/-- `A081297((n+1)²+(n+2)²)` -/
def P1431003075080025472.Spec : Prop :=
  ∀ n, P1431003075080025472.a n = A081300 n

end A081300

/-! ## A081300.P17734948748925293823

`A072024(2*(n+1)*(n+3))`
-/

namespace A081300.P17734948748925293823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072024 (2 * ((n + 1) * (n + 3)))

end

end A081300.P17734948748925293823

namespace A081300

/-- `A072024(2*(n+1)*(n+3))` -/
def P17734948748925293823.Spec : Prop :=
  ∀ n, P17734948748925293823.a n = A081300 n

end A081300

/-! ## A081300.P17550006953977205888

`record[A081297(A001844(val(n+1, 2)+1))]`
-/

namespace A081300.P17550006953977205888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081297 (A001844 (SequenceMachineLib.valuation (n + 1) 2 + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081300.P17550006953977205888

namespace A081300

/-- `record[A081297(A001844(val(n+1, 2)+1))]` -/
def P17550006953977205888.Spec : Prop :=
  ∀ n, P17550006953977205888.a n = A081300 n

end A081300

/-! ## A081300.P2577281146548489119

`record[A081297(A001844(val(n+1, 2)))]`
-/

namespace A081300.P2577281146548489119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081297 (A001844 (SequenceMachineLib.valuation (n + 1) 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081300.P2577281146548489119

namespace A081300

/-- `record[A081297(A001844(val(n+1, 2)))]` -/
def P2577281146548489119.Spec : Prop :=
  ∀ n, P2577281146548489119.a n = A081300 n

end A081300

/-!
# A081301: Subdiagonal of square array A081297.

The programs for A081301, the canonical program `A081301.P3050353578826340272` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081301 has offset 0).

The definition of A081301 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081301.P3050353578826340272

`((n+2)^(n+1)-(-(n+1))^(n+1))/(2*n+3)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081301

/-- `((n+2)^(n+1)-(-(n+1))^(n+1))/(2*n+3)` -/
def P3050353578826340272.Spec : Prop :=
  ∀ n, P3050353578826340272.a n = (A081301 n : ℚ)

end A081301

/-! ## A081301.P15245278931372786745

`A072024(∑[4*(n+1)])`
-/

namespace A081301.P15245278931372786745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072024 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081301.P15245278931372786745

namespace A081301

/-- `A072024(∑[4*(n+1)])` -/
def P15245278931372786745.Spec : Prop :=
  ∀ n, P15245278931372786745.a n = A081301 n

end A081301

/-! ## A081301.P17442676138907695968

`A081297(A056220(n+1))`
-/

namespace A081301.P17442676138907695968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081297 (A056220 (n + 1)).toNat

end

end A081301.P17442676138907695968

namespace A081301

/-- `A081297(A056220(n+1))` -/
def P17442676138907695968.Spec : Prop :=
  ∀ n, P17442676138907695968.a n = A081301 n

end A081301

/-!
# A081302: Subdiagonal of square array A081297.

The programs for A081302, the canonical program `A081302.P10863052184940106966` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081302 has offset 0).

The definition of A081302 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081302.P10863052184940106966

`((n+3)^(n+1)-(-(n+2))^(n+1))/(2*n+5)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081302

/-- `((n+3)^(n+1)-(-(n+2))^(n+1))/(2*n+5)` -/
def P10863052184940106966.Spec : Prop :=
  ∀ n, P10863052184940106966.a n = (A081302 n : ℚ)

end A081302

/-! ## A081302.P1603101621670418177

`A081297(A132209(n+1))`
-/

namespace A081302.P1603101621670418177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081297 (A132209 (n + 1)).toNat

end

end A081302.P1603101621670418177

namespace A081302

/-- `A081297(A132209(n+1))` -/
def P1603101621670418177.Spec : Prop :=
  ∀ n, P1603101621670418177.a n = A081302 n

end A081302

/-! ## A081302.P7582010474808557

`A072024(A184636(n+2))`
-/

namespace A081302.P7582010474808557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072024 (A184636 (n + 2)).toNat

end

end A081302.P7582010474808557

namespace A081302

/-- `A072024(A184636(n+2))` -/
def P7582010474808557.Spec : Prop :=
  ∀ n, P7582010474808557.a n = A081302 n

end A081302

/-!
# A081303: a(n) = gpf(n) - 2*lpf(n), where gpf(n) is the greatest and lpf(n) is the least prime factor of n (A006530, A020639).

The programs for A081303, the canonical program `A081303.P11212155109171024427` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081303 has offset 1).

The definition of A081303 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A006530(n+1)-2*A020639(n+1)` (program `A081303.P11212155109171024427`, by `A081303.P11212155109171024427.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081303.P11212155109171024427

`A006530(n+1)-2*A020639(n+1)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A081303

/-- `A006530(n+1)-2*A020639(n+1)` -/
def P11212155109171024427.Spec : Prop :=
  ∀ n, P11212155109171024427.a n = A081303 (n + 1)

theorem P11212155109171024427.correct : P11212155109171024427.Spec := by
  intro n
  simp only [A081303, Nat.add_sub_cancel]

end A081303

/-! ## A081303.P5076026946131660881

`A046665(1+n)-A020639(n+1)`
-/

namespace A081303.P5076026946131660881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046665 (1 + n) - A020639 (n + 1)

end

end A081303.P5076026946131660881

namespace A081303

/-- `A046665(1+n)-A020639(n+1)` -/
def P5076026946131660881.Spec : Prop :=
  ∀ n, P5076026946131660881.a n = A081303 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5076026946131660881.correct : P5076026946131660881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081303] [A081303.P5076026946131660881.a, A081303.P11212155109171024427.a] [A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A046665, A046665.P1080562192971006030.a]

end A081303

/-! ## A081303.P18432657517418310482

`A046665(n+1)-sqrt(A088377(n+1))`
-/

namespace A081303.P18432657517418310482
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A046665 (n + 1) : ℝ) - Real.sqrt (A088377 (n + 1) : ℝ)

end

end A081303.P18432657517418310482

namespace A081303

/-- `A046665(n+1)-sqrt(A088377(n+1))` -/
def P18432657517418310482.Spec : Prop :=
  ∀ n, P18432657517418310482.a n = (A081303 (n + 1) : ℝ)

end A081303

/-! ## A081303.P7121176332671933195

`2*A046665(n+1)-A006530(n+1)`
-/

namespace A081303.P7121176332671933195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A046665 (n + 1) - A006530 (n + 1)

end

end A081303.P7121176332671933195

namespace A081303

/-- `2*A046665(n+1)-A006530(n+1)` -/
def P7121176332671933195.Spec : Prop :=
  ∀ n, P7121176332671933195.a n = A081303 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7121176332671933195.correct : P7121176332671933195.Spec := by
  intro n
  simp only [A081303, Nat.add_sub_cancel, A081303.P7121176332671933195.a, A081303.P11212155109171024427.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A046665, A046665.P1080562192971006030.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081303

/-! ## A081303.P2614270506512960995

`A006530(n+1)-A005843(A020639(n+1))`
-/

namespace A081303.P2614270506512960995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) - A005843 (A020639 (n + 1)).toNat

end

end A081303.P2614270506512960995

namespace A081303

/-- `A006530(n+1)-A005843(A020639(n+1))` -/
def P2614270506512960995.Spec : Prop :=
  ∀ n, P2614270506512960995.a n = A081303 (n + 1)

end A081303

/-! ## A081303.P15724120020147953705

`A005843(A046665(n+1))-A006530(n+1)`
-/

namespace A081303.P15724120020147953705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A046665 (n + 1)).toNat - A006530 (n + 1)

end

end A081303.P15724120020147953705

namespace A081303

/-- `A005843(A046665(n+1))-A006530(n+1)` -/
def P15724120020147953705.Spec : Prop :=
  ∀ n, P15724120020147953705.a n = A081303 (n + 1)

end A081303

/-! ## A081303.P8385908850243858728

`A006530(n+1)+A046665(n+1)-A074320(n+1)`
-/

namespace A081303.P8385908850243858728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) + (A046665 (n + 1) - A074320 (n + 1))

end

end A081303.P8385908850243858728

namespace A081303

/-- `A006530(n+1)+A046665(n+1)-A074320(n+1)` -/
def P8385908850243858728.Spec : Prop :=
  ∀ n, P8385908850243858728.a n = A081303 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8385908850243858728.correct : P8385908850243858728.Spec := by
  intro n
  simp only [A081303, Nat.add_sub_cancel, A081303.P8385908850243858728.a, A081303.P11212155109171024427.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A046665, A046665.P1080562192971006030.a, A074320, A074320.P9286289642036818430.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081303

/-! ## A081303.P10918609260719237430

`A070229(n+1)-(A061228(n+1)+A020639(n+1))`
-/

namespace A081303.P10918609260719237430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070229 (n + 1) - (A061228 (n + 1) + A020639 (n + 1))

end

end A081303.P10918609260719237430

namespace A081303

/-- `A070229(n+1)-(A061228(n+1)+A020639(n+1))` -/
def P10918609260719237430.Spec : Prop :=
  ∀ n, P10918609260719237430.a n = A081303 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10918609260719237430.correct : P10918609260719237430.Spec := by
  intro n
  simp only [A081303, Nat.add_sub_cancel, A081303.P10918609260719237430.a, A081303.P11212155109171024427.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A061228, A061228.P15642375842617063633.a, A070229, A070229.P11682460205273147938.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081303

/-! ## A081303.P2023673312674264355

`A085392(n+1)-(A107286(n+1)+A020639(n+1))`
-/

namespace A081303.P2023673312674264355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085392 (n + 1) - (A107286 (n + 1) + A020639 (n + 1))

end

end A081303.P2023673312674264355

namespace A081303

/-- `A085392(n+1)-(A107286(n+1)+A020639(n+1))` -/
def P2023673312674264355.Spec : Prop :=
  ∀ n, P2023673312674264355.a n = A081303 (n + 1)

end A081303

/-! ## A081303.P17577569919062960495

`A046665(n+1)-A066048(n+1)/A006530(n+1)`
-/

namespace A081303.P17577569919062960495
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046665 (n + 1) : ℚ) - (A066048 (n + 1) : ℚ) / (A006530 (n + 1) : ℚ)

end

end A081303.P17577569919062960495

namespace A081303

/-- `A046665(n+1)-A066048(n+1)/A006530(n+1)` -/
def P17577569919062960495.Spec : Prop :=
  ∀ n, P17577569919062960495.a n = (A081303 (n + 1) : ℚ)

end A081303

/-! ## A081303.P13555027691369922101

`A085393(2*(n+1))-A014673(2*(n+1))`
-/

namespace A081303.P13555027691369922101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085393 (2 * (n + 1)) - A014673 (2 * (n + 1))

end

end A081303.P13555027691369922101

namespace A081303

/-- `A085393(2*(n+1))-A014673(2*(n+1))` -/
def P13555027691369922101.Spec : Prop :=
  ∀ n, P13555027691369922101.a n = A081303 (n + 1)

end A081303

/-! ## A081303.P15814836065178003862

`A085393((n+1)²)-A020639(n+1)`
-/

namespace A081303.P15814836065178003862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085393 ((n + 1) ^ 2) - A020639 (n + 1)

end

end A081303.P15814836065178003862

namespace A081303

/-- `A085393((n+1)²)-A020639(n+1)` -/
def P15814836065178003862.Spec : Prop :=
  ∀ n, P15814836065178003862.a n = A081303 (n + 1)

end A081303

/-! ## A081303.P1783173040989571107

`A006530(n+1)-2*A014673((n+1)²)`
-/

namespace A081303.P1783173040989571107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) - 2 * A014673 ((n + 1) ^ 2)

end

end A081303.P1783173040989571107

namespace A081303

/-- `A006530(n+1)-2*A014673((n+1)²)` -/
def P1783173040989571107.Spec : Prop :=
  ∀ n, P1783173040989571107.a n = A081303 (n + 1)

end A081303

/-! ## A081303.P15330919015909788752

`A046665(n+1)-A052126(A066048(n+1))`
-/

namespace A081303.P15330919015909788752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046665 (n + 1) - A052126 (A066048 (n + 1)).toNat

end

end A081303.P15330919015909788752

namespace A081303

/-- `A046665(n+1)-A052126(A066048(n+1))` -/
def P15330919015909788752.Spec : Prop :=
  ∀ n, P15330919015909788752.a n = A081303 (n + 1)

end A081303

/-!
# A081304: Number of numbers m <= n with prime factors less than 2*lpf(m), where lpf(m) is the least prime factor of m (A020639).

The programs for A081304, the canonical program `A081304.P2095021547290071431` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081304 has offset 1).

The definition of A081304 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A081305, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A081304.P2095021547290071431

`n+1-A081305(n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A081304

/-- `n+1-A081305(n+1)` -/
def P2095021547290071431.Spec : Prop :=
  ∀ n, P2095021547290071431.a n = A081304 (n + 1)

theorem P2095021547290071431.correct : P2095021547290071431.Spec := by
  intro n
  simp only [A081304, Nat.add_sub_cancel]

end A081304

/-! ## A081304.P148993533703187027

`fp[A081306(n+1)-1]`
-/

namespace A081304.P148993533703187027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081306 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A081304.P148993533703187027

namespace A081304

/-- `fp[A081306(n+1)-1]` -/
def P148993533703187027.Spec : Prop :=
  ∀ n, (P148993533703187027.a n : ℤ) = A081304 (n + 1)

end A081304

/-! ## A081304.P333793636005260930

`∑[round(acot(A069897(n+1)))]`
-/

namespace A081304.P333793636005260930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (A069897 (n + 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081304.P333793636005260930

namespace A081304

/-- `∑[round(acot(A069897(n+1)))]` -/
def P333793636005260930.Spec : Prop :=
  ∀ n, P333793636005260930.a n = A081304 (n + 1)

end A081304

/-! ## A081304.P9292972794968556816

`1-A081305(1+n)+n`
-/

namespace A081304.P9292972794968556816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A081305 (1 + n) + (n : ℤ)

end

end A081304.P9292972794968556816

namespace A081304

/-- `1-A081305(1+n)+n` -/
def P9292972794968556816.Spec : Prop :=
  ∀ n, P9292972794968556816.a n = A081304 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P9292972794968556816.correct : P9292972794968556816.Spec := by
  intro n
  simp only [A081304, Nat.add_sub_cancel, A081304.P9292972794968556816.a, A081304.P2095021547290071431.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A081304

/-! ## A081304.P15400610480631474554

`∑[round(1/A120454(n+1))]`
-/

namespace A081304.P15400610480631474554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / (A120454 (n + 1) : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081304.P15400610480631474554

namespace A081304

/-- `∑[round(1/A120454(n+1))]` -/
def P15400610480631474554.Spec : Prop :=
  ∀ n, P15400610480631474554.a n = A081304 (n + 1)

end A081304

/-! ## A081304.P1541773178474377416

`∑[char[A081306(1+n)-1]]`
-/

namespace A081304.P1541773178474377416
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081306 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081304.P1541773178474377416

namespace A081304

/-- `∑[char[A081306(1+n)-1]]` -/
def P1541773178474377416.Spec : Prop :=
  ∀ n, (P1541773178474377416.a n : ℤ) = A081304 (n + 1)

end A081304

/-! ## A081304.P1102201751135012834

`fp[A069899(n+1)-1]+1`
-/

namespace A081304.P1102201751135012834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069899 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A081304.P1102201751135012834

namespace A081304

/-- `fp[A069899(n+1)-1]+1` -/
def P1102201751135012834.Spec : Prop :=
  ∀ n, (P1102201751135012834.a n : ℤ) = A081304 (n + 1)

end A081304

/-! ## A081304.P11826268209571147352

`∑[A008683(A069897(n+1)²)]`
-/

namespace A081304.P11826268209571147352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A069897 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081304.P11826268209571147352

namespace A081304

/-- `∑[A008683(A069897(n+1)²)]` -/
def P11826268209571147352.Spec : Prop :=
  ∀ n, P11826268209571147352.a n = A081304 (n + 1)

end A081304

/-! ## A081304.P5428896342728698042

`∑[1-A348327(A066048(n+1))]`
-/

namespace A081304.P5428896342728698042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A348327 (A066048 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081304.P5428896342728698042

namespace A081304

/-- `∑[1-A348327(A066048(n+1))]` -/
def P5428896342728698042.Spec : Prop :=
  ∀ n, P5428896342728698042.a n = A081304 (n + 1)

end A081304

/-!
# A081305: Number of numbers m <= n with at least one prime factor greater than 2*lpf(m), where lpf(m) is the least prime factor of m (A020639).

The programs for A081305, the canonical program `A081305.P8895389300606647927` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081305 has offset 1).

The definition of A081305 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081305.P4801946775420717554

`n+1-A081304(n+1)`
-/

namespace A081305.P4801946775420717554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A081304 (n + 1)

end

end A081305.P4801946775420717554

namespace A081305

/-- `n+1-A081304(n+1)` -/
def P4801946775420717554.Spec : Prop :=
  ∀ n, P4801946775420717554.a n = A081305 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4801946775420717554.correct : P4801946775420717554.Spec := by
  intro n
  simp only [A081305, Nat.add_sub_cancel, A081305.P4801946775420717554.a, A081305.P8895389300606647927.f1, A081305.P8895389300606647927.a, A069900, A069900.P8700201620562638565.f1, A069900.P8700201620562638565.f2, A069900.P8700201620562638565.a, A081304, A081304.P2095021547290071431.a, A069897, A069897.P4691380075408580993.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081305

/-! ## A081305.P8895389300606647927

`fp[A069900(n+1)-1]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A081305

/-- `fp[A069900(n+1)-1]` -/
def P8895389300606647927.Spec : Prop :=
  ∀ n, (P8895389300606647927.a n : ℤ) = A081305 (n + 1)

theorem P8895389300606647927.correct : P8895389300606647927.Spec := by
  intro n
  simp only [A081305, Nat.add_sub_cancel]

end A081305

/-! ## A081305.P6690550777995954933

`1-A081304(1+n)+n`
-/

namespace A081305.P6690550777995954933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A081304 (1 + n) + (n : ℤ)

end

end A081305.P6690550777995954933

namespace A081305

/-- `1-A081304(1+n)+n` -/
def P6690550777995954933.Spec : Prop :=
  ∀ n, P6690550777995954933.a n = A081305 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6690550777995954933.correct : P6690550777995954933.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081305] [A081305.P6690550777995954933.a, A081305.P8895389300606647927.f1, A081305.P8895389300606647927.a] [A069900, A069900.P8700201620562638565.f1, A069900.P8700201620562638565.f2, A069900.P8700201620562638565.a, A081304, A081304.P2095021547290071431.a, A069897, A069897.P4691380075408580993.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A081305

/-! ## A081305.P11164758974236187992

`∑[A060576(A069897(n+1))]`
-/

namespace A081305.P11164758974236187992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 (A069897 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081305.P11164758974236187992

namespace A081305

/-- `∑[A060576(A069897(n+1))]` -/
def P11164758974236187992.Spec : Prop :=
  ∀ n, P11164758974236187992.a n = A081305 (n + 1)

end A081305

/-! ## A081305.P9618436766911541700

`∑[A091247(2*A069897(n+1))]`
-/

namespace A081305.P9618436766911541700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091247 (2 * A069897 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081305.P9618436766911541700

namespace A081305

/-- `∑[A091247(2*A069897(n+1))]` -/
def P9618436766911541700.Spec : Prop :=
  ∀ n, P9618436766911541700.a n = A081305 (n + 1)

end A081305

/-! ## A081305.P7625657060580344612

`∑[A057979(A002322(A120454(n+1)))]`
-/

namespace A081305.P7625657060580344612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (A002322 (A120454 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081305.P7625657060580344612

namespace A081305

/-- `∑[A057979(A002322(A120454(n+1)))]` -/
def P7625657060580344612.Spec : Prop :=
  ∀ n, P7625657060580344612.a n = A081305 (n + 1)

end A081305

/-! ## A081305.P8082389277061594247

`∑[A001222(A027746(A069897(n+1)²))]`
-/

namespace A081305.P8082389277061594247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A027746 (A069897 (n + 1) ^ 2).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081305.P8082389277061594247

namespace A081305

/-- `∑[A001222(A027746(A069897(n+1)²))]` -/
def P8082389277061594247.Spec : Prop :=
  ∀ n, P8082389277061594247.a n = A081305 (n + 1)

end A081305

/-! ## A081305.P12780596560992662430

`∑[A001222(A027748(A069897(n+1)²))]`
-/

namespace A081305.P12780596560992662430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A027748 (A069897 (n + 1) ^ 2).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081305.P12780596560992662430

namespace A081305

/-- `∑[A001222(A027748(A069897(n+1)²))]` -/
def P12780596560992662430.Spec : Prop :=
  ∀ n, P12780596560992662430.a n = A081305 (n + 1)

end A081305

/-! ## A081305.P16276720793324857551

`∑[A000035(A077099(A069897(n+1)²))]`
-/

namespace A081305.P16276720793324857551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A077099 (A069897 (n + 1) ^ 2).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081305.P16276720793324857551

namespace A081305

/-- `∑[A000035(A077099(A069897(n+1)²))]` -/
def P16276720793324857551.Spec : Prop :=
  ∀ n, P16276720793324857551.a n = A081305 (n + 1)

end A081305

/-! ## A081305.P15792778044320097812

`∑[A001222(A008578(A069897(n+1)²))]`
-/

namespace A081305.P15792778044320097812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A008578 (A069897 (n + 1) ^ 2).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081305.P15792778044320097812

namespace A081305

/-- `∑[A001222(A008578(A069897(n+1)²))]` -/
def P15792778044320097812.Spec : Prop :=
  ∀ n, P15792778044320097812.a n = A081305 (n + 1)

end A081305

/-! ## A081305.P13214860738928843379

`∑[A348327(A066048(n+1))]`
-/

namespace A081305.P13214860738928843379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348327 (A066048 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081305.P13214860738928843379

namespace A081305

/-- `∑[A348327(A066048(n+1))]` -/
def P13214860738928843379.Spec : Prop :=
  ∀ n, P13214860738928843379.a n = A081305 (n + 1)

end A081305

/-!
# A081306: Numbers k with prime factors less than 2*lpf(k), where lpf(k) is the least prime factor of k (A020639).

The programs for A081306, the canonical program `A081306.P15448358506094143309` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081306 has offset 1).

The definition of A081306 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6073 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081306.P1574372630279267129

`∪[2^n, A069899(n+1)]`
-/

namespace A081306.P1574372630279267129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069899 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081306.P1574372630279267129

namespace A081306

/-- `∪[2^n, A069899(n+1)]` -/
def P1574372630279267129.Spec : Prop :=
  ∀ n, (P1574372630279267129.a n : ℤ) = A081306 (n + 1)

end A081306

/-! ## A081306.P743344803535353972

`∪[A069899(n+1), A017284(n)]`
-/

namespace A081306.P743344803535353972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069899 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017284 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081306.P743344803535353972

namespace A081306

/-- `∪[A069899(n+1), A017284(n)]` -/
def P743344803535353972.Spec : Prop :=
  ∀ n, (P743344803535353972.a n : ℤ) = A081306 (n + 1)

end A081306

/-! ## A081306.P9463701356673560290

`record[(n+1)/A069897(n+1)]`
-/

namespace A081306.P9463701356673560290
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A069897 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081306.P9463701356673560290

namespace A081306

/-- `record[(n+1)/A069897(n+1)]` -/
def P9463701356673560290.Spec : Prop :=
  ∀ n, P9463701356673560290.a n = (A081306 (n + 1) : ℚ)

end A081306

/-! ## A081306.P15448358506094143309

`eq[1, A069897(n+1)]+1`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A081306

/-- `eq[1, A069897(n+1)]+1` -/
def P15448358506094143309.Spec : Prop :=
  ∀ n, (P15448358506094143309.a n : ℤ) = A081306 (n + 1)

theorem P15448358506094143309.correct : P15448358506094143309.Spec := by
  intro n
  simp only [A081306, Nat.add_sub_cancel]

end A081306

/-! ## A081306.P3906598173454168361

`lt[A120454(n+1), 3]+1`
-/

namespace A081306.P3906598173454168361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120454 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A081306.P3906598173454168361

namespace A081306

/-- `lt[A120454(n+1), 3]+1` -/
def P3906598173454168361.Spec : Prop :=
  ∀ n, (P3906598173454168361.a n : ℤ) = A081306 (n + 1)

end A081306

/-! ## A081306.P16054859451752126592

`comp[A069900(n+1)-1]+1`
-/

namespace A081306.P16054859451752126592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069900 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A081306.P16054859451752126592

namespace A081306

/-- `comp[A069900(n+1)-1]+1` -/
def P16054859451752126592.Spec : Prop :=
  ∀ n, (P16054859451752126592.a n : ℤ) = A081306 (n + 1)

end A081306

/-! ## A081306.P16242533792520195590

`fp[A081304(n+1)]+1`
-/

namespace A081306.P16242533792520195590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081304 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A081306.P16242533792520195590

namespace A081306

/-- `fp[A081304(n+1)]+1` -/
def P16242533792520195590.Spec : Prop :=
  ∀ n, (P16242533792520195590.a n : ℤ) = A081306 (n + 1)

end A081306

/-! ## A081306.P12835962455624393177

`lt[A081303(n+1), 1]+1`
-/

namespace A081306.P12835962455624393177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081303 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A081306.P12835962455624393177

namespace A081306

/-- `lt[A081303(n+1), 1]+1` -/
def P12835962455624393177.Spec : Prop :=
  ∀ n, (P12835962455624393177.a n : ℤ) = A081306 (n + 1)

end A081306

/-! ## A081306.P11419344164915391847

`lt[n, 2*A130065(n+1)]+1`
-/

namespace A081306.P11419344164915391847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A130065 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A081306.P11419344164915391847

namespace A081306

/-- `lt[n, 2*A130065(n+1)]+1` -/
def P11419344164915391847.Spec : Prop :=
  ∀ n, (P11419344164915391847.a n : ℤ) = A081306 (n + 1)

end A081306

/-! ## A081306.P1692919432301757767

`lt[-4, xor(-1, ceil(A130064(n+1)/(n+1)))]+1`
-/

namespace A081306.P1692919432301757767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-1) ⌈(A130064 (n + 1) : ℚ) / (n + 1 : ℚ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A081306.P1692919432301757767

namespace A081306

/-- `lt[-4, xor(-1, ceil(A130064(n+1)/(n+1)))]+1` -/
def P1692919432301757767.Spec : Prop :=
  ∀ n, (P1692919432301757767.a n : ℤ) = A081306 (n + 1)

end A081306

/-! ## A081306.P9542901320267660087

`lt[A130064(A028310(n)), 2*n]`
-/

namespace A081306.P9542901320267660087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130064 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A081306.P9542901320267660087

namespace A081306

/-- `lt[A130064(A028310(n)), 2*n]` -/
def P9542901320267660087.Spec : Prop :=
  ∀ n, (P9542901320267660087.a n : ℤ) = A081306 (n + 1)

end A081306

/-! ## A081306.P5059820374257024416

`eq[A046665(n+1), A069859(n+1)]+1`
-/

namespace A081306.P5059820374257024416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046665 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069859 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A081306.P5059820374257024416

namespace A081306

/-- `eq[A046665(n+1), A069859(n+1)]+1` -/
def P5059820374257024416.Spec : Prop :=
  ∀ n, (P5059820374257024416.a n : ℤ) = A081306 (n + 1)

end A081306

/-! ## A081306.P3008618685625181983

`lt[A046665(n+1), A020639(n+1)]+1`
-/

namespace A081306.P3008618685625181983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046665 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A081306.P3008618685625181983

namespace A081306

/-- `lt[A046665(n+1), A020639(n+1)]+1` -/
def P3008618685625181983.Spec : Prop :=
  ∀ n, (P3008618685625181983.a n : ℤ) = A081306 (n + 1)

end A081306

/-!
# A081307: a(n) = (n+1)*tau(n) - sigma(n).

The programs for A081307, the canonical program `A081307.P10355889230247830920` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081307 has offset 1).

The definition of A081307 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+2)*A000005(n+1)-A000203(n+1)` (program `A081307.P10355889230247830920`, by `A081307.P10355889230247830920.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081307.P10355889230247830920

`(n+2)*A000005(n+1)-A000203(n+1)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A081307

/-- `(n+2)*A000005(n+1)-A000203(n+1)` -/
def P10355889230247830920.Spec : Prop :=
  ∀ n, P10355889230247830920.a n = A081307 (n + 1)

theorem P10355889230247830920.correct : P10355889230247830920.Spec := by
  intro n
  simp only [A081307, Nat.add_sub_cancel]

end A081307

/-! ## A081307.P10257456965105981979

`∑{#}[n, (#+1)*A113998(C(n+1, 2)+#+1)]`
-/

namespace A081307.P10257456965105981979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1 : ℤ) * A113998 (Nat.choose (n + 1) 2 + (k + 1))

end

end A081307.P10257456965105981979

namespace A081307

/-- `∑{#}[n, (#+1)*A113998(C(n+1, 2)+#+1)]` -/
def P10257456965105981979.Spec : Prop :=
  ∀ n, P10257456965105981979.a n = A081307 (n + 1)

end A081307

/-! ## A081307.P1931255253718009604

`∑{d}[1+n, n+2-#]`
-/

namespace A081307.P1931255253718009604
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((n + 2 : ℤ) - (d : ℤ))

end

end A081307.P1931255253718009604

namespace A081307

/-- `∑{d}[1+n, n+2-#]` -/
def P1931255253718009604.Spec : Prop :=
  ∀ n, P1931255253718009604.a n = A081307 (n + 1)

end A081307

/-! ## A081307.P14859074302556115284

`-∑{d}[n+1, xor(n+1, -1)+#]`
-/

namespace A081307.P14859074302556115284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ d ∈ Nat.divisors (f1 n), (Int.xor (n + 1 : ℤ) (-1) + (d : ℤ)))

end

end A081307.P14859074302556115284

namespace A081307

/-- `-∑{d}[n+1, xor(n+1, -1)+#]` -/
def P14859074302556115284.Spec : Prop :=
  ∀ n, P14859074302556115284.a n = A081307 (n + 1)

end A081307

/-! ## A081307.P4222090230784191277

`A374969(n+1)+∑{d}[n+1, #]`
-/

namespace A081307.P4222090230784191277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374969 (n + 1) + ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)

end

end A081307.P4222090230784191277

namespace A081307

/-- `A374969(n+1)+∑{d}[n+1, #]` -/
def P4222090230784191277.Spec : Prop :=
  ∀ n, P4222090230784191277.a n = A081307 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4222090230784191277.correct : P4222090230784191277.Spec := by
  intro n
  simp only [A081307, Nat.add_sub_cancel, A081307.P4222090230784191277.f1, A081307.P4222090230784191277.a, A081307.P10355889230247830920.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A374969, A374969.P4381911814034986725.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081307

/-! ## A081307.P1450990319771357949

`A094471(n+1)+∏{e}[n+1, #+1]`
-/

namespace A081307.P1450990319771357949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094471 (n + 1) + ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ)

end

end A081307.P1450990319771357949

namespace A081307

/-- `A094471(n+1)+∏{e}[n+1, #+1]` -/
def P1450990319771357949.Spec : Prop :=
  ∀ n, P1450990319771357949.a n = A081307 (n + 1)

end A081307

/-! ## A081307.P6047594289068474186

`A094471(n+1)+Δ[A054519(n)]`
-/

namespace A081307.P6047594289068474186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094471 (n + 1) + (f1 (n + 1) - f1 n)

end

end A081307.P6047594289068474186

namespace A081307

/-- `A094471(n+1)+Δ[A054519(n)]` -/
def P6047594289068474186.Spec : Prop :=
  ∀ n, P6047594289068474186.a n = A081307 (n + 1)

end A081307

/-! ## A081307.P3150524083892872142

`A094471(n+1)+A000005(n+1)`
-/

namespace A081307.P3150524083892872142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094471 (n + 1) + A000005 (n + 1)

end

end A081307.P3150524083892872142

namespace A081307

/-- `A094471(n+1)+A000005(n+1)` -/
def P3150524083892872142.Spec : Prop :=
  ∀ n, P3150524083892872142.a n = A081307 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3150524083892872142.correct : P3150524083892872142.Spec := by
  intro n
  simp only [A081307, Nat.add_sub_cancel, A081307.P3150524083892872142.a, A081307.P10355889230247830920.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A094471, A094471.P10880822235094612413.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A038040, A038040.P16512896840577774730.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081307

/-! ## A081307.P5699693988490676172

`A094472(n+1)+A061468(n+1)`
-/

namespace A081307.P5699693988490676172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094472 (n + 1) + A061468 (n + 1)

end

end A081307.P5699693988490676172

namespace A081307

/-- `A094472(n+1)+A061468(n+1)` -/
def P5699693988490676172.Spec : Prop :=
  ∀ n, P5699693988490676172.a n = A081307 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5699693988490676172.correct : P5699693988490676172.Spec := by
  intro n
  simp only [A081307, Nat.add_sub_cancel, A081307.P5699693988490676172.a, A081307.P10355889230247830920.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A061468, A061468.P5735709615131522244.a, A094472, A094472.P13859718929151834946.a, A000010, A000010.P4673923239450215316.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A003557, A003557.P6364735403900941810.a, A051731, A051731.P11318043630102858095.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A000007, A000007.P6599383543502402472.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081307

/-! ## A081307.P16961152317631348051

`A374969(n+1)+A000203(n+1)`
-/

namespace A081307.P16961152317631348051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374969 (n + 1) + A000203 (n + 1)

end

end A081307.P16961152317631348051

namespace A081307

/-- `A374969(n+1)+A000203(n+1)` -/
def P16961152317631348051.Spec : Prop :=
  ∀ n, P16961152317631348051.a n = A081307 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16961152317631348051.correct : P16961152317631348051.Spec := by
  intro n
  simp only [A081307, Nat.add_sub_cancel, A081307.P16961152317631348051.a, A081307.P10355889230247830920.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A374969, A374969.P4381911814034986725.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081307

/-! ## A081307.P441741694375840312

`A349680(n+1)+A134156(n+1)`
-/

namespace A081307.P441741694375840312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349680 (n + 1) + A134156 (n + 1)

end

end A081307.P441741694375840312

namespace A081307

/-- `A349680(n+1)+A134156(n+1)` -/
def P441741694375840312.Spec : Prop :=
  ∀ n, P441741694375840312.a n = A081307 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P441741694375840312.correct : P441741694375840312.Spec := by
  intro n
  simp only [A081307, Nat.add_sub_cancel, A081307.P441741694375840312.a, A081307.P10355889230247830920.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A134156, A134156.P11875869690967924309.a, A349680, A349680.P840987634916672054.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081307

/-! ## A081307.P5057063314408276431

`A038040(n+1)-A065608(n+1)`
-/

namespace A081307.P5057063314408276431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038040 (n + 1) - A065608 (n + 1)

end

end A081307.P5057063314408276431

namespace A081307

/-- `A038040(n+1)-A065608(n+1)` -/
def P5057063314408276431.Spec : Prop :=
  ∀ n, P5057063314408276431.a n = A081307 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5057063314408276431.correct : P5057063314408276431.Spec := by
  intro n
  simp only [A081307, Nat.add_sub_cancel, A081307.P5057063314408276431.a, A081307.P10355889230247830920.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A038040, A038040.P16512896840577774730.a, A065608, A065608.P12445239359989980431.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081307

/-! ## A081307.P13369446659563057797

`A083271(n+1)-A158901(n+1)`
-/

namespace A081307.P13369446659563057797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083271 (n + 1) - A158901 (n + 1)

end

end A081307.P13369446659563057797

namespace A081307

/-- `A083271(n+1)-A158901(n+1)` -/
def P13369446659563057797.Spec : Prop :=
  ∀ n, P13369446659563057797.a n = A081307 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13369446659563057797.correct : P13369446659563057797.Spec := by
  intro n
  simp only [A081307, Nat.add_sub_cancel, A081307.P13369446659563057797.a, A081307.P10355889230247830920.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A083271, A083271.P13992173363591196257.a, A158901, A158901.P2411227311583190290.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A065608, A065608.P12445239359989980431.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081307

/-! ## A081307.P6983431243996397218

`A152211(n+1)-A129235(n+1)`
-/

namespace A081307.P6983431243996397218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152211 (n + 1) - A129235 (n + 1)

end

end A081307.P6983431243996397218

namespace A081307

/-- `A152211(n+1)-A129235(n+1)` -/
def P6983431243996397218.Spec : Prop :=
  ∀ n, P6983431243996397218.a n = A081307 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6983431243996397218.correct : P6983431243996397218.Spec := by
  intro n
  simp only [A081307, Nat.add_sub_cancel, A081307.P6983431243996397218.a, A081307.P10355889230247830920.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A129235, A129235.P483503928581819009.a, A152211, A152211.P8934016512484736310.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081307

/-! ## A081307.P10519573886553021825

`(n+2)*Δ[A006218(n)]-A000203(n+1)`
-/

namespace A081307.P10519573886553021825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * (f1 (n + 1) - f1 n) - A000203 (n + 1)

end

end A081307.P10519573886553021825

namespace A081307

/-- `(n+2)*Δ[A006218(n)]-A000203(n+1)` -/
def P10519573886553021825.Spec : Prop :=
  ∀ n, P10519573886553021825.a n = A081307 (n + 1)

end A081307

/-! ## A081307.P10980567852892135452

`A355947(n+1)-(A355947(n)+A006218(n))`
-/

namespace A081307.P10980567852892135452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355947 (n + 1) - (A355947 n + A006218 n)

end

end A081307.P10980567852892135452

namespace A081307

/-- `A355947(n+1)-(A355947(n)+A006218(n))` -/
def P10980567852892135452.Spec : Prop :=
  ∀ n, P10980567852892135452.a n = A081307 (n + 1)

end A081307

/-! ## A081307.P10088396176587848490

`A000005(n+1)+A094472(n+1)+A000010(n+1)`
-/

namespace A081307.P10088396176587848490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (A094472 (n + 1) + A000010 (n + 1))

end

end A081307.P10088396176587848490

namespace A081307

/-- `A000005(n+1)+A094472(n+1)+A000010(n+1)` -/
def P10088396176587848490.Spec : Prop :=
  ∀ n, P10088396176587848490.a n = A081307 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10088396176587848490.correct : P10088396176587848490.Spec := by
  intro n
  simp only [A081307, Nat.add_sub_cancel, A081307.P10088396176587848490.a, A081307.P10355889230247830920.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A094472, A094472.P13859718929151834946.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081307

/-! ## A081307.P3776177692793382990

`A000005(n+1)+A038040(n+1)-A000203(n+1)`
-/

namespace A081307.P3776177692793382990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (A038040 (n + 1) - A000203 (n + 1))

end

end A081307.P3776177692793382990

namespace A081307

/-- `A000005(n+1)+A038040(n+1)-A000203(n+1)` -/
def P3776177692793382990.Spec : Prop :=
  ∀ n, P3776177692793382990.a n = A081307 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3776177692793382990.correct : P3776177692793382990.Spec := by
  intro n
  simp only [A081307, Nat.add_sub_cancel, A081307.P3776177692793382990.a, A081307.P10355889230247830920.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A038040, A038040.P16512896840577774730.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081307

/-! ## A081307.P15614437627176420308

`A000005(n+1)+A161680(n+1)-A362625(n+1)`
-/

namespace A081307.P15614437627176420308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (A161680 (n + 1) - A362625 (n + 1))

end

end A081307.P15614437627176420308

namespace A081307

/-- `A000005(n+1)+A161680(n+1)-A362625(n+1)` -/
def P15614437627176420308.Spec : Prop :=
  ∀ n, P15614437627176420308.a n = A081307 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15614437627176420308.correct : P15614437627176420308.Spec := by
  intro n
  simp only [A081307, Nat.add_sub_cancel, A081307.P15614437627176420308.a, A081307.P10355889230247830920.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A161680, A161680.P17206074215489759881.a, A362625, A362625.P11895608257886230771.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A094471, A094471.P10880822235094612413.a, A038040, A038040.P16512896840577774730.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081307

/-!
# A081308: Number of ways to write n as sum of a prime and an 3-smooth number.

The programs for A081308, there is no canonical definition to state claims against.
-/

/-! ## A081308.P10577752862594863673

`A319443(A238010(n)+A001970(n))`
-/

namespace A081308.P10577752862594863673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319443 (A238010 n + A001970 n).toNat

end

end A081308.P10577752862594863673

/-! ## A081308.P14898255207235941197

`A001221(lcm(A025784(n), A091601(n)))`
-/

namespace A081308.P14898255207235941197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Int.lcm (A025784 n) (A091601 n))

end

end A081308.P14898255207235941197

/-! ## A081308.P4197102562857725439

`A115623(A000071(n+1)*A084127(n+1))`
-/

namespace A081308.P4197102562857725439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115623 (A000071 (n + 1) * A084127 (n + 1)).toNat

end

end A081308.P4197102562857725439

/-! ## A081308.P5611693142603096118

`A001221(gcd(n!, A008694(n)))`
-/

namespace A081308.P5611693142603096118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Int.gcd (Nat.factorial n : ℤ) (A008694 n))

end

end A081308.P5611693142603096118

/-!
# A081309: Smallest prime p such that n-p is a 3-smooth number, a(n)=0 if no such prime exists.

The programs for A081309, there is no canonical definition to state claims against.
-/

/-! ## A081309.P3602423698127262381

`A304465(A047304(A146305(n))*A146305(n))`
-/

namespace A081309.P3602423698127262381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304465 (A047304 (A146305 n).toNat * A146305 n).toNat

end

end A081309.P3602423698127262381

/-!
# A081310: Numbers having no representation as sum of a prime and an 3-smooth number.

The programs for A081310, there is no canonical definition to state claims against.
-/

/-! ## A081310.P6273372920150559869

`eq[0, A081308(n+1)]+1`
-/

namespace A081310.P6273372920150559869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081310.P6273372920150559869

/-! ## A081310.P11126113599907758608

`eq[0, A081309(n+1)]+1`
-/

namespace A081310.P11126113599907758608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081309 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081310.P11126113599907758608

/-! ## A081310.P6947256740966375314

`lt[n*A081308(A028310(n)), n]`
-/

namespace A081310.P6947256740966375314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A081308 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A081310.P6947256740966375314

/-! ## A081310.P6155459674650041799

`eq[A000007(n), A081308(A028310(n))]`
-/

namespace A081310.P6155459674650041799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081310.P6155459674650041799

/-! ## A081310.P12747457087777193705

`eq[A000038(n), A081308(A028310(n))]`
-/

namespace A081310.P12747457087777193705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081310.P12747457087777193705

/-! ## A081310.P12800182549448534685

`eq[A008458(n)%2, A081308(A028310(n))]`
-/

namespace A081310.P12800182549448534685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008458 n) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081310.P12800182549448534685

/-!
# A081311: Numbers that can be written as sum of a prime and an 3-smooth number.

The programs for A081311, there is no canonical definition to state claims against.
-/

/-! ## A081311.P10220392487218409418

`comp[A081310(1+n)-1]+1`
-/

namespace A081311.P10220392487218409418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081310 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A081311.P10220392487218409418

/-! ## A081311.P12225871445017155845

`∪[A081312(n+1), A081313(n+1)]`
-/

namespace A081311.P12225871445017155845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081312 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081313 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081311.P12225871445017155845

/-! ## A081311.P11943081147335833424

`comp[eq[0, A081308(n+1)]]+1`
-/

namespace A081311.P11943081147335833424
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A081311.P11943081147335833424

/-! ## A081311.P13811289495158196903

`comp[A010879(n)*A260991(3*(n+1))]+2`
-/

namespace A081311.P13811289495158196903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 n * A260991 (3 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A081311.P13811289495158196903

/-! ## A081311.P15502521738274365887

`record[(n+3)/A290695(A290695(n+1))]`
-/

namespace A081311.P15502521738274365887
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) / (A290695 (A290695 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081311.P15502521738274365887

/-! ## A081311.P5226161210183833642

`comp[A342193(A136826(n+1)+A380248(n+1))]+3`
-/

namespace A081311.P5226161210183833642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342193 (A136826 (n + 1) + A380248 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 3

end

end A081311.P5226161210183833642

/-! ## A081311.P18118464869425396804

`comp[A007953(n)*A260991(3*(n+1))]+2`
-/

namespace A081311.P18118464869425396804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n * A260991 (3 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A081311.P18118464869425396804

/-! ## A081311.P1347729157621762140

`comp[C(A341439(2*n+3), A273294(n))]`
-/

namespace A081311.P1347729157621762140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A341439 (2 * n + 3)).toNat (A273294 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A081311.P1347729157621762140

/-! ## A081311.P15533812721602258538

`comp[A383513(a(n-1))-1]+2` with `a(0)=0, a(1)=34, a(2)=76`
-/

namespace A081311.P15533812721602258538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 34, 76] fun n f1 =>
  A383513 (f1 (n - 1)).toNat - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A081311.P15533812721602258538

/-! ## A081311.P17764187206850089397

`comp[A178112(∑[A000041(n)])]`
-/

namespace A081311.P17764187206850089397
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178112 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A081311.P17764187206850089397

/-!
# A081312: Numbers having a unique representation as sum of a prime and an 3-smooth number.

The programs for A081312, there is no canonical definition to state claims against.
-/

/-! ## A081312.P7789029551718723034

`eq[1, A081308(n+1)]+1`
-/

namespace A081312.P7789029551718723034
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081312.P7789029551718723034

/-! ## A081312.P6283503598533230689

`eq[1, A081308(A028310(n))]`
-/

namespace A081312.P6283503598533230689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081312.P6283503598533230689

/-! ## A081312.P17495901239278766143

`A153152(eq[1, A081308(n+1)])`
-/

namespace A081312.P17495901239278766143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A081312.P17495901239278766143

/-! ## A081312.P4963473115530920712

`eq[1, A081308(A000038(n)+n)]`
-/

namespace A081312.P4963473115530920712
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081312.P4963473115530920712

/-! ## A081312.P17412314905850423500

`eq[1, A081308(A000007(n)+n)]`
-/

namespace A081312.P17412314905850423500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081312.P17412314905850423500

/-! ## A081312.P2962202793448525538

`eq[1, A081308(A065033(2*n))]`
-/

namespace A081312.P2962202793448525538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081312.P2962202793448525538

/-! ## A081312.P860216575226189767

`A000720(p?[A000040(n+1)*A081308(n+1)])`
-/

namespace A081312.P860216575226189767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A081308 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A081312.P860216575226189767

/-! ## A081312.P8729963167208859165

`eq[1, A081308(A233583(n+1))]`
-/

namespace A081312.P8729963167208859165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081312.P8729963167208859165

/-!
# A081313: Numbers having more than one representation as sum of a prime and a 3-smooth number.

The programs for A081313, there is no canonical definition to state claims against.
-/

/-! ## A081313.P17935340835279888544

`∩[A081311(n+1), comp[A081312(n+1)]]`
-/

namespace A081313.P17935340835279888544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081311 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081312 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A081313.P17935340835279888544

/-! ## A081313.P8255698477585788009

`lt[1, A081308(1+n)]+1`
-/

namespace A081313.P8255698477585788009
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A081313.P8255698477585788009

/-! ## A081313.P448682775963891561

`lt[1, A081308(A028310(n))]`
-/

namespace A081313.P448682775963891561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A081313.P448682775963891561

/-! ## A081313.P10294677623550805004

`lt[1, A081308(A000007(n)+n)]`
-/

namespace A081313.P10294677623550805004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A081313.P10294677623550805004

/-! ## A081313.P5326581614276546819

`lt[1, A081308(A233583(n+1))]`
-/

namespace A081313.P5326581614276546819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081308 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A081313.P5326581614276546819

/-!
# A081315: Lexicographically earliest sequence of positive integers such that n occurs a(n)-1 times, starting at n=0.

The programs for A081315, there is no canonical definition to state claims against.
-/

/-! ## A081315.P2553880153217873951

`A175087(A014818(n+1)+1)+A054846(n)`
-/

namespace A081315.P2553880153217873951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175087 (A014818 (n + 1) + 1).toNat + A054846 n

end

end A081315.P2553880153217873951

/-! ## A081315.P4131468514315590066

`A267871(A008638(n))+A054846(n)`
-/

namespace A081315.P4131468514315590066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267871 (A008638 n).toNat + A054846 n

end

end A081315.P4131468514315590066

/-! ## A081315.P3531462034142904125

`A267871(A010785(n))+A054846(n)`
-/

namespace A081315.P3531462034142904125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267871 (A010785 n).toNat + A054846 n

end

end A081315.P3531462034142904125

/-! ## A081315.P12944053221455600250

`A005041(n+2)-A080995((3*n+1)²)`
-/

namespace A081315.P12944053221455600250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005041 (n + 2) - A080995 ((3 * n + 1) ^ 2)

end

end A081315.P12944053221455600250

/-! ## A081315.P8301995882786473846

`A267871(A000041(n))+A054846(n)`
-/

namespace A081315.P8301995882786473846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267871 (A000041 n).toNat + A054846 n

end

end A081315.P8301995882786473846

/-!
# A081316: Lexicographically earliest sequence of positive integers such that n occurs a(n)-1 times, starting at n=1.

The programs for A081316, there is no canonical definition to state claims against.
-/

/-! ## A081316.P9343974168684119181

`A109167(n)+1`
-/

namespace A081316.P9343974168684119181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109167 n + 1

end

end A081316.P9343974168684119181

/-! ## A081316.P12558646140553607814

`A008619(2*A109167(n))`
-/

namespace A081316.P12558646140553607814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A109167 n).toNat

end

end A081316.P12558646140553607814

/-! ## A081316.P17559589873166775947

`A027656(2*A109167(n))`
-/

namespace A081316.P17559589873166775947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 (2 * A109167 n).toNat

end

end A081316.P17559589873166775947

/-! ## A081316.P7263624073406602040

`A028242(2*A109167(n))`
-/

namespace A081316.P7263624073406602040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (2 * A109167 n).toNat

end

end A081316.P7263624073406602040

/-! ## A081316.P17384666501623452158

`A008611(3*A109167(n))`
-/

namespace A081316.P17384666501623452158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (3 * A109167 n).toNat

end

end A081316.P17384666501623452158

/-! ## A081316.P18264516325439654348

`A008621(4*A109167(n))`
-/

namespace A081316.P18264516325439654348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (4 * A109167 n).toNat

end

end A081316.P18264516325439654348

/-! ## A081316.P6383922141370889136

`A008612(6*A109167(n))`
-/

namespace A081316.P6383922141370889136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (6 * A109167 n).toNat

end

end A081316.P6383922141370889136

/-! ## A081316.P17032912033239246086

`A000124(n)-(∑[n]-A109167(n))`
-/

namespace A081316.P17032912033239246086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A109167 n)

end

end A081316.P17032912033239246086

/-!
# A081317: Primes p such that p divides 10^n-1, p is the largest prime producing decimal fraction period n and p is not the largest prime dividing 10^n-1.

The programs for A081317, there is no canonical definition to state claims against.
-/

/-! ## A081317.P7759526030358799097

`A061075(A081318(n+1))`
-/

namespace A081317.P7759526030358799097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061075 (A081318 (n + 1)).toNat

end

end A081317.P7759526030358799097

/-!
# A081319: Smallest squarefree integer k such that Q(sqrt(-k)) has class number n, or 0 if no such k exists.

The programs for A081319, there is no canonical definition to state claims against.
-/

/-! ## A081319.P83910286748161508

`fo[A202084(n+1)-1]+1`
-/

namespace A081319.P83910286748161508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202084 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A081319.P83910286748161508

/-!
# A081320: Largest 3-smooth divisor of n-th Fibonacci number.

The programs for A081320, the canonical program `A081320.P2919973011229880739` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081320 has offset 1).

The definition of A081320 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081320.P2919973011229880739

`A065331(A000045(n+1))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A081320

/-- `A065331(A000045(n+1))` -/
def P2919973011229880739.Spec : Prop :=
  ∀ n, P2919973011229880739.a n = A081320 (n + 1)

theorem P2919973011229880739.correct : P2919973011229880739.Spec := by
  intro n
  simp only [A081320, Nat.add_sub_cancel]

end A081320

/-! ## A081320.P8623539179415587777

`A060865(n+1)*A060901(n+1)`
-/

namespace A081320.P8623539179415587777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060865 (n + 1) * A060901 (n + 1)

end

end A081320.P8623539179415587777

namespace A081320

/-- `A060865(n+1)*A060901(n+1)` -/
def P8623539179415587777.Spec : Prop :=
  ∀ n, P8623539179415587777.a n = A081320 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8623539179415587777.correct : P8623539179415587777.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081320] [A081320.P8623539179415587777.a, A081320.P2919973011229880739.a] [A000045, A000045.P11838749114346432762.a, A060865, A060865.P5933490346264711898.a, A060901, A060901.P2200091392654414110.a, A065331, A065331.P8774004989157438008.a, A006519, A006519.P10435570611646570274.a, A038500, A038500.P18314557775098268376.a, A171977, A171977.P14092944863121073856.a, A038712, A038712.P3404197303190209645.a]

end A081320

/-! ## A081320.P10585830496538669794

`lcm(A060865(n+1), A060901(A132739(n+1)))`
-/

namespace A081320.P10585830496538669794
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A060865 (n + 1)) (A060901 (A132739 (n + 1)).toNat)

end

end A081320.P10585830496538669794

namespace A081320

/-- `lcm(A060865(n+1), A060901(A132739(n+1)))` -/
def P10585830496538669794.Spec : Prop :=
  ∀ n, (P10585830496538669794.a n : ℤ) = A081320 (n + 1)

end A081320

/-! ## A081320.P6504078605896576119

`gcd(A247193(n+1), A385553(n))`
-/

namespace A081320.P6504078605896576119
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A247193 (n + 1)) (A385553 n)

end

end A081320.P6504078605896576119

namespace A081320

/-- `gcd(A247193(n+1), A385553(n))` -/
def P6504078605896576119.Spec : Prop :=
  ∀ n, (P6504078605896576119.a n : ℤ) = A081320 (n + 1)

end A081320

/-! ## A081320.P9101929371178868351

`gcd(A000045(n+1), A165845(n+1))`
-/

namespace A081320.P9101929371178868351
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000045 (n + 1)) (A165845 (n + 1))

end

end A081320.P9101929371178868351

namespace A081320

/-- `gcd(A000045(n+1), A165845(n+1))` -/
def P9101929371178868351.Spec : Prop :=
  ∀ n, (P9101929371178868351.a n : ℤ) = A081320 (n + 1)

end A081320

/-! ## A081320.P5547143596338296658

`gcd(A208131(n), A247193(n+1))`
-/

namespace A081320.P5547143596338296658
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A208131 n) (A247193 (n + 1))

end

end A081320.P5547143596338296658

namespace A081320

/-- `gcd(A208131(n), A247193(n+1))` -/
def P5547143596338296658.Spec : Prop :=
  ∀ n, (P5547143596338296658.a n : ℤ) = A081320 (n + 1)

end A081320

/-! ## A081320.P8328321049693952269

`gcd(A064497(n+1), A309016(n+1))`
-/

namespace A081320.P8328321049693952269
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A064497 (n + 1)) (A309016 (n + 1))

end

end A081320.P8328321049693952269

namespace A081320

/-- `gcd(A064497(n+1), A309016(n+1))` -/
def P8328321049693952269.Spec : Prop :=
  ∀ n, (P8328321049693952269.a n : ℤ) = A081320 (n + 1)

end A081320

/-! ## A081320.P749400758989766500

`gcd(A026549(n), A064497(n+1))`
-/

namespace A081320.P749400758989766500
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026549 n) (A064497 (n + 1))

end

end A081320.P749400758989766500

namespace A081320

/-- `gcd(A026549(n), A064497(n+1))` -/
def P749400758989766500.Spec : Prop :=
  ∀ n, (P749400758989766500.a n : ℤ) = A081320 (n + 1)

end A081320

/-! ## A081320.P4012963984445579573

`gcd(A056452(n), A247193(n+1))`
-/

namespace A081320.P4012963984445579573
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A056452 n) (A247193 (n + 1))

end

end A081320.P4012963984445579573

namespace A081320

/-- `gcd(A056452(n), A247193(n+1))` -/
def P4012963984445579573.Spec : Prop :=
  ∀ n, (P4012963984445579573.a n : ℤ) = A081320 (n + 1)

end A081320

/-! ## A081320.P11610890746703896237

`gcd(∏[A010693(n)], A212804(n+2))`
-/

namespace A081320.P11610890746703896237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010693 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∏ j ∈ Finset.range (n + 1), f1 j) (A212804 (n + 2))

end

end A081320.P11610890746703896237

namespace A081320

/-- `gcd(∏[A010693(n)], A212804(n+2))` -/
def P11610890746703896237.Spec : Prop :=
  ∀ n, (P11610890746703896237.a n : ℤ) = A081320 (n + 1)

end A081320

/-! ## A081320.P3133833969118829078

`gcd(A076506(n+1), A246554(n+1))`
-/

namespace A081320.P3133833969118829078
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A076506 (n + 1)) (A246554 (n + 1))

end

end A081320.P3133833969118829078

namespace A081320

/-- `gcd(A076506(n+1), A246554(n+1))` -/
def P3133833969118829078.Spec : Prop :=
  ∀ n, (P3133833969118829078.a n : ℤ) = A081320 (n + 1)

end A081320

/-! ## A081320.P4394177925523655261

`gcd(A107904(n), A246554(n+1))`
-/

namespace A081320.P4394177925523655261
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A107904 n) (A246554 (n + 1))

end

end A081320.P4394177925523655261

namespace A081320

/-- `gcd(A107904(n), A246554(n+1))` -/
def P4394177925523655261.Spec : Prop :=
  ∀ n, (P4394177925523655261.a n : ℤ) = A081320 (n + 1)

end A081320

/-! ## A081320.P10266795164402347793

`gcd(A090989(n+1)²², ∑[A212804(n)])`
-/

namespace A081320.P10266795164402347793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((A090989 (n + 1) ^ 2) ^ 2) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081320.P10266795164402347793

namespace A081320

/-- `gcd(A090989(n+1)²², ∑[A212804(n)])` -/
def P10266795164402347793.Spec : Prop :=
  ∀ n, (P10266795164402347793.a n : ℤ) = A081320 (n + 1)

end A081320

/-!
# A081321: a(n) = (2/3)*(2*n+1)*(2*n-1)!*binomial(3*n,2*n).

The programs for A081321, the canonical program `A081321.P16549867842881788196` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081321 has offset 1).

The definition of A081321 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081321.P5812800330040737671

`2/3*(2*(n+1)+1)*(2*(n+1)-1)!*C(3*(n+1), 2*(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081321.P5812800330040737671
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * (2 * (n + 1) + 1 : ℚ) * (Nat.factorial ((2 * (n + 1) : ℤ) - 1).toNat : ℚ) * (Nat.choose (3 * (n + 1)) (2 * (n + 1)) : ℚ)

end

end A081321.P5812800330040737671

namespace A081321

/-- `2/3*(2*(n+1)+1)*(2*(n+1)-1)!*C(3*(n+1), 2*(n+1))` -/
def P5812800330040737671.Spec : Prop :=
  ∀ n, P5812800330040737671.a n = (A081321 (n + 1) : ℚ)

end A081321

/-! ## A081321.P16549867842881788196

`(2*(n+1)+1)*(3*(n+1)-1)!/(n+1)!`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081321

/-- `(2*(n+1)+1)*(3*(n+1)-1)!/(n+1)!` -/
def P16549867842881788196.Spec : Prop :=
  ∀ n, P16549867842881788196.a n = (A081321 (n + 1) : ℚ)

end A081321

/-! ## A081321.P13033019470677606978

`(2*(n+2)-1)*A082787(n+1)`
-/

namespace A081321.P13033019470677606978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 2) : ℤ) - 1) * A082787 (n + 1)

end

end A081321.P13033019470677606978

namespace A081321

/-- `(2*(n+2)-1)*A082787(n+1)` -/
def P13033019470677606978.Spec : Prop :=
  ∀ n, P13033019470677606978.a n = A081321 (n + 1)

end A081321

/-! ## A081321.P11455057560226468034

`A082787(n+1)*A317439(n+2)`
-/

namespace A081321.P11455057560226468034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082787 (n + 1) * A317439 (n + 2)

end

end A081321.P11455057560226468034

namespace A081321

/-- `A082787(n+1)*A317439(n+2)` -/
def P11455057560226468034.Spec : Prop :=
  ∀ n, P11455057560226468034.a n = A081321 (n + 1)

end A081321

/-! ## A081321.P12196547823209860645

`A001048(2*(n+1))*A165817(n+1)`
-/

namespace A081321.P12196547823209860645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001048 (2 * (n + 1)) * A165817 (n + 1)

end

end A081321.P12196547823209860645

namespace A081321

/-- `A001048(2*(n+1))*A165817(n+1)` -/
def P12196547823209860645.Spec : Prop :=
  ∀ n, P12196547823209860645.a n = A081321 (n + 1)

end A081321

/-!
# A081322: a(n) = F(P(n)), where F(n) = Fibonacci numbers A000045, P(n) = Pell numbers A000129.

The programs for A081322, there is no canonical definition to state claims against.
-/

/-! ## A081322.P8174431915975935873

`A103609(A052542(n))`
-/

namespace A081322.P8174431915975935873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (A052542 n).toNat

end

end A081322.P8174431915975935873

/-! ## A081322.P11556142950024228564

`A108362(A111954(n))`
-/

namespace A081322.P11556142950024228564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108362 (A111954 n).toNat

end

end A081322.P11556142950024228564

/-! ## A081322.P12112788922669995311

`A212804(A174191(n))`
-/

namespace A081322.P12112788922669995311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (A174191 n).toNat

end

end A081322.P12112788922669995311

/-! ## A081322.P16914025309329884811

`A053602(A163271(n+1))`
-/

namespace A081322.P16914025309329884811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (A163271 (n + 1)).toNat

end

end A081322.P16914025309329884811

/-!
# A081323: a(n) = L(P(n)), where L = Lucas numbers A000032, P = Pell numbers A000129.

The programs for A081323, there is no canonical definition to state claims against.
-/

/-! ## A081323.P4060138831104575982

`A000032(∑{#}[n, C(n, 2*#+1)*2^#])`
-/

namespace A081323.P4060138831104575982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (∑ k ∈ Finset.range (f1 n + 1), Nat.choose n (2 * k + 1) * 2 ^ k)

end

end A081323.P4060138831104575982

/-! ## A081323.P15441518844405387597

`A001612(∑{#}[n, C(n, 2*#+1)*2^#])-1`
-/

namespace A081323.P15441518844405387597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001612 (∑ k ∈ Finset.range (f1 n + 1), Nat.choose n (2 * k + 1) * 2 ^ k) - 1

end

end A081323.P15441518844405387597

/-! ## A081323.P13838670888690793788

`A329723(∑{#}[n, C(n, 2*#+1)*2^#]+2)`
-/

namespace A081323.P13838670888690793788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329723 (∑ k ∈ Finset.range (f1 n + 1), Nat.choose n (2 * k + 1) * 2 ^ k + 2)

end

end A081323.P13838670888690793788

/-! ## A081323.P10473058689579758796

`A000211(∑{#}[n, C(n, 2*#+1)*2^#])-2`
-/

namespace A081323.P10473058689579758796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000211 (∑ k ∈ Finset.range (f1 n + 1), Nat.choose n (2 * k + 1) * 2 ^ k) - 2

end

end A081323.P10473058689579758796

/-! ## A081323.P1508675001816826725

`A127218(A052542(n))`
-/

namespace A081323.P1508675001816826725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127218 (A052542 n).toNat

end

end A081323.P1508675001816826725

/-!
# A081324: Twice a square but not the sum of 2 distinct squares.

The programs for A081324, the canonical program `A081324.P12063373289040437378` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081324 has offset 1).

The definition of A081324 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3552 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081324.P12063373289040437378

`2*eq[1, A063014(n)]²`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A081324

/-- `2*eq[1, A063014(n)]²` -/
def P12063373289040437378.Spec : Prop :=
  ∀ n, (P12063373289040437378.a n : ℤ) = A081324 (n + 1)

theorem P12063373289040437378.correct : P12063373289040437378.Spec := by
  intro n
  simp only [A081324, Nat.add_sub_cancel]

end A081324

/-! ## A081324.P16274842651336720783

`A001105(eq[1, A063014(n)])`
-/

namespace A081324.P16274842651336720783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063014 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001105 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A081324.P16274842651336720783

namespace A081324

/-- `A001105(eq[1, A063014(n)])` -/
def P16274842651336720783.Spec : Prop :=
  ∀ n, P16274842651336720783.a n = A081324 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16274842651336720783.correct : P16274842651336720783.Spec := by
  intro n
  simp only [A081324, Nat.add_sub_cancel, A081324.P16274842651336720783.f1, A081324.P16274842651336720783.f2, A081324.P16274842651336720783.a, A081324.P12063373289040437378.f1, A081324.P12063373289040437378.f2, A081324.P12063373289040437378.a, A001105, A001105.P6098599260439307493.a, A063014, A063014.P2435970929241132637.a, A000161, A000161.P12733227588245460575.f1, A000161.P12733227588245460575.f2, A000161.P12733227588245460575.a, A063725, A063725.P16120519344882003695.a, A000122, A000122.P3320260168237709222.f1, A000122.P3320260168237709222.f2, A000122.P3320260168237709222.a, A000925, A000925.P5258766593392703248.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081324

/-! ## A081324.P8784196902951750986

`record[A139098(n)/A046109(n)]`
-/

namespace A081324.P8784196902951750986
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139098 n : ℚ) / (A046109 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081324.P8784196902951750986

namespace A081324

/-- `record[A139098(n)/A046109(n)]` -/
def P8784196902951750986.Spec : Prop :=
  ∀ n, P8784196902951750986.a n = (A081324 (n + 1) : ℚ)

end A081324

/-! ## A081324.P4091322732773543337

`record[A000290(n)*A014963(A046109(n))]`
-/

namespace A081324.P4091322732773543337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n * A014963 (A046109 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081324.P4091322732773543337

namespace A081324

/-- `record[A000290(n)*A014963(A046109(n))]` -/
def P4091322732773543337.Spec : Prop :=
  ∀ n, P4091322732773543337.a n = A081324 (n + 1)

end A081324

/-! ## A081324.P13044460108022260513

`record[A001057(n)*A072438(n+1)]`
-/

namespace A081324.P13044460108022260513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n * A072438 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081324.P13044460108022260513

namespace A081324

/-- `record[A001057(n)*A072438(n+1)]` -/
def P13044460108022260513.Spec : Prop :=
  ∀ n, P13044460108022260513.a n = A081324 (n + 1)

end A081324

/-! ## A081324.P9125461715551422638

`record[A072438(n+1)*A260437(n+1)]`
-/

namespace A081324.P9125461715551422638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072438 (n + 1) * A260437 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081324.P9125461715551422638

namespace A081324

/-- `record[A072438(n+1)*A260437(n+1)]` -/
def P9125461715551422638.Spec : Prop :=
  ∀ n, P9125461715551422638.a n = A081324 (n + 1)

end A081324

/-! ## A081324.P6968453919767337752

`record[A072438(n+1)*A278529(n+1)]`
-/

namespace A081324.P6968453919767337752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072438 (n + 1) * A278529 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081324.P6968453919767337752

namespace A081324

/-- `record[A072438(n+1)*A278529(n+1)]` -/
def P6968453919767337752.Spec : Prop :=
  ∀ n, P6968453919767337752.a n = A081324 (n + 1)

end A081324

/-! ## A081324.P13850022781978060486

`2*comp[A057100(n+1)]²`
-/

namespace A081324.P13850022781978060486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057100 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n ^ 2

end

end A081324.P13850022781978060486

namespace A081324

/-- `2*comp[A057100(n+1)]²` -/
def P13850022781978060486.Spec : Prop :=
  ∀ n, (P13850022781978060486.a n : ℤ) = A081324 (n + 1)

end A081324

/-! ## A081324.P13868319458115831992

`2*∩[A124982(n+1), n²]`
-/

namespace A081324.P13868319458115831992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124982 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A081324.P13868319458115831992

namespace A081324

/-- `2*∩[A124982(n+1), n²]` -/
def P13868319458115831992.Spec : Prop :=
  ∀ n, (P13868319458115831992.a n : ℤ) = A081324 (n + 1)

end A081324

/-! ## A081324.P15294114804645923355

`∩[2*n², A125021(n+1)]`
-/

namespace A081324.P15294114804645923355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125021 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081324.P15294114804645923355

namespace A081324

/-- `∩[2*n², A125021(n+1)]` -/
def P15294114804645923355.Spec : Prop :=
  ∀ n, (P15294114804645923355.a n : ℤ) = A081324 (n + 1)

end A081324

/-! ## A081324.P13050459226402516111

`2*∩[A125022(n+1), n²]`
-/

namespace A081324.P13050459226402516111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125022 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A081324.P13050459226402516111

namespace A081324

/-- `2*∩[A125022(n+1), n²]` -/
def P13050459226402516111.Spec : Prop :=
  ∀ n, (P13050459226402516111.a n : ℤ) = A081324 (n + 1)

end A081324

/-! ## A081324.P9670045596597277002

`2*∩[A143575(n+1), n²]`
-/

namespace A081324.P9670045596597277002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143575 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A081324.P9670045596597277002

namespace A081324

/-- `2*∩[A143575(n+1), n²]` -/
def P9670045596597277002.Spec : Prop :=
  ∀ n, (P9670045596597277002.a n : ℤ) = A081324 (n + 1)

end A081324

/-! ## A081324.P16369282681415206327

`∩[A125021(n+1), A000982(n)]`
-/

namespace A081324.P16369282681415206327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125021 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081324.P16369282681415206327

namespace A081324

/-- `∩[A125021(n+1), A000982(n)]` -/
def P16369282681415206327.Spec : Prop :=
  ∀ n, (P16369282681415206327.a n : ℤ) = A081324 (n + 1)

end A081324

/-! ## A081324.P2676075811683835395

`∩[A125021(n+1), A001105(n)]`
-/

namespace A081324.P2676075811683835395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125021 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001105 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081324.P2676075811683835395

namespace A081324

/-- `∩[A125021(n+1), A001105(n)]` -/
def P2676075811683835395.Spec : Prop :=
  ∀ n, (P2676075811683835395.a n : ℤ) = A081324 (n + 1)

end A081324

/-! ## A081324.P6884167496565991550

`∩[A125021(n+1), A213037(n)]`
-/

namespace A081324.P6884167496565991550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125021 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213037 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081324.P6884167496565991550

namespace A081324

/-- `∩[A125021(n+1), A213037(n)]` -/
def P6884167496565991550.Spec : Prop :=
  ∀ n, (P6884167496565991550.a n : ℤ) = A081324 (n + 1)

end A081324

/-! ## A081324.P14501980219096072903

`∩[A125021(n+1), A247375(n)]`
-/

namespace A081324.P14501980219096072903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125021 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247375 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081324.P14501980219096072903

namespace A081324

/-- `∩[A125021(n+1), A247375(n)]` -/
def P14501980219096072903.Spec : Prop :=
  ∀ n, (P14501980219096072903.a n : ℤ) = A081324 (n + 1)

end A081324

/-! ## A081324.P5911390663979858808

`∩[2*A125022(n+1), A001105(n)]`
-/

namespace A081324.P5911390663979858808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A125022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001105 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081324.P5911390663979858808

namespace A081324

/-- `∩[2*A125022(n+1), A001105(n)]` -/
def P5911390663979858808.Spec : Prop :=
  ∀ n, (P5911390663979858808.a n : ℤ) = A081324 (n + 1)

end A081324

/-! ## A081324.P11599830244786768876

`filter[A125021(n+1), A379480(#)]`
-/

namespace A081324.P11599830244786768876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125021 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379480 (f1 j).toNat = 1) n)

end

end A081324.P11599830244786768876

namespace A081324

/-- `filter[A125021(n+1), A379480(#)]` -/
def P11599830244786768876.Spec : Prop :=
  ∀ n, P11599830244786768876.a n = A081324 (n + 1)

end A081324

/-! ## A081324.P14063193565943461589

`filter[A125022(n+1), A379480(#)]`
-/

namespace A081324.P14063193565943461589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125022 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379480 (f1 j).toNat = 1) n)

end

end A081324.P14063193565943461589

namespace A081324

/-- `filter[A125022(n+1), A379480(#)]` -/
def P14063193565943461589.Spec : Prop :=
  ∀ n, P14063193565943461589.a n = A081324 (n + 1)

end A081324

/-! ## A081324.P7684534875434605794

`∩[A001105(n), A125022(n+1)]`
-/

namespace A081324.P7684534875434605794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001105 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081324.P7684534875434605794

namespace A081324

/-- `∩[A001105(n), A125022(n+1)]` -/
def P7684534875434605794.Spec : Prop :=
  ∀ n, (P7684534875434605794.a n : ℤ) = A081324 (n + 1)

end A081324

/-!
# A081325: a(n) = sigma(n^2) modulo 4.

The programs for A081325, the canonical program `A081325.P13882741182874275986` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081325 has offset 1).

The definition of A081325 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081325.P15232345060603528155

`A000203((n+1)²)%4`
-/

namespace A081325.P15232345060603528155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000203 ((n + 1) ^ 2)) 4

end

end A081325.P15232345060603528155

namespace A081325

/-- `A000203((n+1)²)%4` -/
def P15232345060603528155.Spec : Prop :=
  ∀ n, P15232345060603528155.a n = A081325 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15232345060603528155.correct : P15232345060603528155.Spec := by
  sequence_tactic Tactics.offset_window_closers [A081325] [A081325.P15232345060603528155.a, A081325.P13882741182874275986.a] []

end A081325

/-! ## A081325.P13882741182874275986

`A010873(A065764(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A081325

/-- `A010873(A065764(n+1))` -/
def P13882741182874275986.Spec : Prop :=
  ∀ n, P13882741182874275986.a n = A081325 (n + 1)

theorem P13882741182874275986.correct : P13882741182874275986.Spec := by
  intro n
  simp only [A081325, Nat.add_sub_cancel]

end A081325

/-! ## A081325.P6580377278693370752

`A065764(n+1)%4`
-/

namespace A081325.P6580377278693370752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065764 (n + 1)) 4

end

end A081325.P6580377278693370752

namespace A081325

/-- `A065764(n+1)%4` -/
def P6580377278693370752.Spec : Prop :=
  ∀ n, P6580377278693370752.a n = A081325 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P6580377278693370752.correct : P6580377278693370752.Spec := by
  sequence_tactic Tactics.offset_window_closers [A081325] [A081325.P6580377278693370752.a, A081325.P13882741182874275986.a] []

end A081325

/-! ## A081325.P4859940485445039669

`A397620(n+1)%4`
-/

namespace A081325.P4859940485445039669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A397620 (n + 1)) 4

end

end A081325.P4859940485445039669

namespace A081325

/-- `A397620(n+1)%4` -/
def P4859940485445039669.Spec : Prop :=
  ∀ n, P4859940485445039669.a n = A081325 (n + 1)

end A081325

/-! ## A081325.P7517535371622536684

`A288762(2*A378999(n+1))`
-/

namespace A081325.P7517535371622536684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288762 (2 * A378999 (n + 1)).toNat

end

end A081325.P7517535371622536684

namespace A081325

/-- `A288762(2*A378999(n+1))` -/
def P7517535371622536684.Spec : Prop :=
  ∀ n, P7517535371622536684.a n = A081325 (n + 1)

end A081325

/-! ## A081325.P5180802534484669294

`and(A065764(n+1), A122553(n))`
-/

namespace A081325.P5180802534484669294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A065764 (n + 1)) (A122553 n)

end

end A081325.P5180802534484669294

namespace A081325

/-- `and(A065764(n+1), A122553(n))` -/
def P5180802534484669294.Spec : Prop :=
  ∀ n, P5180802534484669294.a n = A081325 (n + 1)

end A081325

/-! ## A081325.P17384265336556532589

`and(A122553(n), A397620(n+1))`
-/

namespace A081325.P17384265336556532589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A122553 n) (A397620 (n + 1))

end

end A081325.P17384265336556532589

namespace A081325

/-- `and(A122553(n), A397620(n+1))` -/
def P17384265336556532589.Spec : Prop :=
  ∀ n, P17384265336556532589.a n = A081325 (n + 1)

end A081325

/-! ## A081325.P4208613163630806734

`A309335(A309324(n+1))%4`
-/

namespace A081325.P4208613163630806734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A309335 (A309324 (n + 1)).toNat) 4

end

end A081325.P4208613163630806734

namespace A081325

/-- `A309335(A309324(n+1))%4` -/
def P4208613163630806734.Spec : Prop :=
  ∀ n, P4208613163630806734.a n = A081325 (n + 1)

end A081325

/-! ## A081325.P10781602319979194694

`A081334(A091574(n))`
-/

namespace A081325.P10781602319979194694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081334 (A091574 n).toNat

end

end A081325.P10781602319979194694

namespace A081325

/-- `A081334(A091574(n))` -/
def P10781602319979194694.Spec : Prop :=
  ∀ n, P10781602319979194694.a n = A081325 (n + 1)

end A081325

/-! ## A081325.P9978274846385346655

`∑{d}[(n+1)², #]%4`
-/

namespace A081325.P9978274846385346655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), d) % 4

end

end A081325.P9978274846385346655

namespace A081325

/-- `∑{d}[(n+1)², #]%4` -/
def P9978274846385346655.Spec : Prop :=
  ∀ n, (P9978274846385346655.a n : ℤ) = A081325 (n + 1)

end A081325

/-! ## A081325.P2274584155050305893

`and(3, ∑{d}[(1+n)², #])`
-/

namespace A081325.P2274584155050305893
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 3 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A081325.P2274584155050305893

namespace A081325

/-- `and(3, ∑{d}[(1+n)², #])` -/
def P2274584155050305893.Spec : Prop :=
  ∀ n, (P2274584155050305893.a n : ℤ) = A081325 (n + 1)

end A081325

/-! ## A081325.P6188474654481237915

`3-and(2, ∑{d}[n*(n+2)+1, #]+2)`
-/

namespace A081325.P6188474654481237915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - (Nat.land 2 (∑ d ∈ Nat.divisors (f1 n), d + 2) : ℤ)

end

end A081325.P6188474654481237915

namespace A081325

/-- `3-and(2, ∑{d}[n*(n+2)+1, #]+2)` -/
def P6188474654481237915.Spec : Prop :=
  ∀ n, P6188474654481237915.a n = A081325 (n + 1)

end A081325

/-! ## A081325.P13958452047996320585

`(7*(∑{d}[∑[2*n+1], #]+2)%4)%4`
-/

namespace A081325.P13958452047996320585
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * ((∑ d ∈ Nat.divisors (f1 n), d + 2) % 4) % 4

end

end A081325.P13958452047996320585

namespace A081325

/-- `(7*(∑{d}[∑[2*n+1], #]+2)%4)%4` -/
def P13958452047996320585.Spec : Prop :=
  ∀ n, (P13958452047996320585.a n : ℤ) = A081325 (n + 1)

end A081325

/-! ## A081325.P5911429768199412836

`and(3, A000203((n+1)^2))`
-/

namespace A081325.P5911429768199412836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (A000203 ((n + 1) ^ 2))

end

end A081325.P5911429768199412836

namespace A081325

/-- `and(3, A000203((n+1)^2))` -/
def P5911429768199412836.Spec : Prop :=
  ∀ n, P5911429768199412836.a n = A081325 (n + 1)

end A081325

/-! ## A081325.P1116957903087790621

`and(2, A000203(record[(n-1)²]))+1`
-/

namespace A081325.P1116957903087790621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A000203 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat) + 1

end

end A081325.P1116957903087790621

namespace A081325

/-- `and(2, A000203(record[(n-1)²]))+1` -/
def P1116957903087790621.Spec : Prop :=
  ∀ n, P1116957903087790621.a n = A081325 (n + 1)

end A081325

/-! ## A081325.P8533342234254925619

`and(2, A000203(C(n+1, n)²))+1`
-/

namespace A081325.P8533342234254925619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A000203 (Nat.choose (n + 1) n ^ 2)) + 1

end

end A081325.P8533342234254925619

namespace A081325

/-- `and(2, A000203(C(n+1, n)²))+1` -/
def P8533342234254925619.Spec : Prop :=
  ∀ n, P8533342234254925619.a n = A081325 (n + 1)

end A081325

/-! ## A081325.P11904296516191633263

`and(2, A000203(∑[n+1+n]))+1`
-/

namespace A081325.P11904296516191633263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A000203 (∑ j ∈ Finset.range (n + 1), f1 j)) + 1

end

end A081325.P11904296516191633263

namespace A081325

/-- `and(2, A000203(∑[n+1+n]))+1` -/
def P11904296516191633263.Spec : Prop :=
  ∀ n, P11904296516191633263.a n = A081325 (n + 1)

end A081325

/-! ## A081325.P5712831923279207357

`gcd(3, A379495((n+1)²))`
-/

namespace A081325.P5712831923279207357
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 3 (A379495 ((n + 1) ^ 2))

end

end A081325.P5712831923279207357

namespace A081325

/-- `gcd(3, A379495((n+1)²))` -/
def P5712831923279207357.Spec : Prop :=
  ∀ n, (P5712831923279207357.a n : ℤ) = A081325 (n + 1)

end A081325

/-! ## A081325.P8029259496528800552

`and(A065764(n+1), A188161(n))`
-/

namespace A081325.P8029259496528800552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A065764 (n + 1)) (A188161 n)

end

end A081325.P8029259496528800552

namespace A081325

/-- `and(A065764(n+1), A188161(n))` -/
def P8029259496528800552.Spec : Prop :=
  ∀ n, P8029259496528800552.a n = A081325 (n + 1)

end A081325

/-! ## A081325.P6289714743619430278

`and(A065764(n+1), A191341(n+1))`
-/

namespace A081325.P6289714743619430278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A065764 (n + 1)) (A191341 (n + 1))

end

end A081325.P6289714743619430278

namespace A081325

/-- `and(A065764(n+1), A191341(n+1))` -/
def P6289714743619430278.Spec : Prop :=
  ∀ n, P6289714743619430278.a n = A081325 (n + 1)

end A081325

/-!
# A081326: Number of partitions of n into two 3-smooth numbers.

The programs for A081326, there is no canonical definition to state claims against.
-/

/-! ## A081326.P16019554023109593866

`A072491(lcm(n, A039867(n+1)))`
-/

namespace A081326.P16019554023109593866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072491 (Int.lcm (n : ℤ) (A039867 (n + 1)))

end

end A081326.P16019554023109593866

/-! ## A081326.P143778883219211521

`A334028(A190079(n+1)+n-2)`
-/

namespace A081326.P143778883219211521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334028 (A190079 (n + 1) + ((n : ℤ) - 2)).toNat

end

end A081326.P143778883219211521

/-! ## A081326.P1452377630299003102

`A244145(∑[A278223(A002061(n))])`
-/

namespace A081326.P1452377630299003102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278223 (A002061 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244145 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A081326.P1452377630299003102

/-! ## A081326.P18031051136636107158

`A306446(n+1)+A188044(A003500(A046925(n)))`
-/

namespace A081326.P18031051136636107158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306446 (n + 1) + A188044 (A003500 (A046925 n).toNat).toNat

end

end A081326.P18031051136636107158

/-!
# A081327: Smallest 3-smooth number m such that n-m is also 3-smooth, a(n)=0 if no such 3-smooth number exists.

The programs for A081327, there is no canonical definition to state claims against.
-/

/-! ## A081327.P5825935726332412266

`(n+2)%(A081328(n+1)+1)`
-/

namespace A081327.P5825935726332412266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 2 : ℤ) (A081328 (n + 1) + 1)

end

end A081327.P5825935726332412266

/-! ## A081327.P8500149154187312635

`A002260(∑[n+1]-A081328(n+1)+1)-1`
-/

namespace A081327.P8500149154187312635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A081328 (n + 1) + 1).toNat - 1

end

end A081327.P8500149154187312635

/-! ## A081327.P16895493421089130719

`A002262(∑[n+1]-A081328(n+1))`
-/

namespace A081327.P16895493421089130719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A081328 (n + 1)).toNat

end

end A081327.P16895493421089130719

/-! ## A081327.P16942371808898426610

`A204016(A081328(n+1)+A001844(n))`
-/

namespace A081327.P16942371808898426610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204016 (A081328 (n + 1) + A001844 n).toNat

end

end A081327.P16942371808898426610

/-! ## A081327.P4345687033845601933

`A035218(n^a(n-1))` with `a(0)=0`
-/

namespace A081327.P4345687033845601933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A035218 (SequenceMachineLib.roundAway ((n : ℚ) ^ (a (n - 1) : ℤ))).toNat

end

end A081327.P4345687033845601933

/-!
# A081328: Greatest 3-smooth number m such that n-m is also 3-smooth, a(n)=0 if no such 3-smooth number exists.

The programs for A081328, there is no canonical definition to state claims against.
-/

/-! ## A081328.P6562013264010547777

`(n*A081327(1+n))%(n+1)`
-/

namespace A081328.P6562013264010547777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * A081327 (1 + n)) (n + 1 : ℤ)

end

end A081328.P6562013264010547777

/-! ## A081328.P15969812991143207263

`(A027445(n)-A081327(n+1))%(n+1)`
-/

namespace A081328.P15969812991143207263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027445 n - A081327 (n + 1)) (n + 1 : ℤ)

end

end A081328.P15969812991143207263

/-! ## A081328.P95058392910094412

`(A028896(n)-A081327(n+1))%(n+1)`
-/

namespace A081328.P95058392910094412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028896 n - A081327 (n + 1)) (n + 1 : ℤ)

end

end A081328.P95058392910094412

/-! ## A081328.P12266372837780550970

`(n+1-A081327(n+1))%A000027(n+1)`
-/

namespace A081328.P12266372837780550970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n + 1 : ℤ) - A081327 (n + 1)) (A000027 (n + 1))

end

end A081328.P12266372837780550970

/-! ## A081328.P15553368395814627095

`A004275(n+2)%(A081327(n+1)+n+1)`
-/

namespace A081328.P15553368395814627095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004275 (n + 2)) (A081327 (n + 1) + (n + 1 : ℤ))

end

end A081328.P15553368395814627095

/-! ## A081328.P8445510208166828690

`(A008458(n+1)-A081327(n+1))%(n+1)`
-/

namespace A081328.P8445510208166828690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008458 (n + 1) - A081327 (n + 1)) (n + 1 : ℤ)

end

end A081328.P8445510208166828690

/-! ## A081328.P2079459884752708916

`(A008574(n+1)-A081327(n+1))%(n+1)`
-/

namespace A081328.P2079459884752708916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008574 (n + 1) - A081327 (n + 1)) (n + 1 : ℤ)

end

end A081328.P2079459884752708916

/-! ## A081328.P7673082310292678231

`(A027444(n+1)-A081327(n+1))%(n+1)`
-/

namespace A081328.P7673082310292678231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027444 (n + 1) - A081327 (n + 1)) (n + 1 : ℤ)

end

end A081328.P7673082310292678231

/-! ## A081328.P8440802934617249535

`(A008592(∑[n])-A081327(n+1))%(n+1)`
-/

namespace A081328.P8440802934617249535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008592 (∑ j ∈ Finset.range (n + 1), f1 j) - A081327 (n + 1)) (n + 1 : ℤ)

end

end A081328.P8440802934617249535

/-! ## A081328.P9320650501661234107

`A002262(∑[n+1]-A081327(n+1))`
-/

namespace A081328.P9320650501661234107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A081327 (n + 1)).toNat

end

end A081328.P9320650501661234107

/-!
# A081329: Numbers having no representation as sum of two 3-smooth numbers.

The programs for A081329, there is no canonical definition to state claims against.
-/

/-! ## A081329.P10973105043742765474

`comp[A081330(n+1)-1]+1`
-/

namespace A081329.P10973105043742765474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081330 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A081329.P10973105043742765474

/-! ## A081329.P9557007677000085658

`A323046(gcd(n, lcm(n, 1-a(n-1))+n))` with `a(0)=1`
-/

namespace A081329.P9557007677000085658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A323046 (Nat.gcd n (Int.lcm (n : ℤ) (1 - a (n - 1)) + n))

end

end A081329.P9557007677000085658

/-! ## A081329.P14342064816281959537

`∪[A323046(n+1), A008349(n)]`
-/

namespace A081329.P14342064816281959537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008349 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P14342064816281959537

/-! ## A081329.P3124934167845069577

`∪[A323046(n+1), A008358(n)]`
-/

namespace A081329.P3124934167845069577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008358 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P3124934167845069577

/-! ## A081329.P777128363031132521

`∪[A008379(n), A323046(n+1)]`
-/

namespace A081329.P777128363031132521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008379 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P777128363031132521

/-! ## A081329.P16138211596643197614

`∪[A323046(n+1), A008398(n)]`
-/

namespace A081329.P16138211596643197614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008398 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P16138211596643197614

/-! ## A081329.P8162960950515744718

`∪[A010975(n), A323046(n+1)]`
-/

namespace A081329.P8162960950515744718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010975 (n + 22)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P8162960950515744718

/-! ## A081329.P14503545328783654240

`∪[A323046(n+1), A014795(n)]`
-/

namespace A081329.P14503545328783654240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014795 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P14503545328783654240

/-! ## A081329.P1344984490877732011

`∪[A323046(n+1), A014799(n)]`
-/

namespace A081329.P1344984490877732011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014799 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P1344984490877732011

/-! ## A081329.P12593521333019967187

`∪[A016761(n), A323046(n+1)]`
-/

namespace A081329.P12593521333019967187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016761 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P12593521333019967187

/-! ## A081329.P11472704233905921400

`∪[A323046(n+1), A016783(n)]`
-/

namespace A081329.P11472704233905921400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016783 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P11472704233905921400

/-! ## A081329.P16337438818931091568

`∪[A323046(n+1), A016817(n)]`
-/

namespace A081329.P16337438818931091568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016817 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P16337438818931091568

/-! ## A081329.P2066569065337186841

`∪[A323046(n+1), A016923(n)]`
-/

namespace A081329.P2066569065337186841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016923 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P2066569065337186841

/-! ## A081329.P6887689502080867034

`∪[A323046(n+1), A016924(n)]`
-/

namespace A081329.P6887689502080867034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016924 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P6887689502080867034

/-! ## A081329.P14245408327006970339

`∪[A323046(n+1), A016997(n)]`
-/

namespace A081329.P14245408327006970339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016997 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P14245408327006970339

/-! ## A081329.P11571133724250093226

`∪[A323046(n+1), A017177(n)]`
-/

namespace A081329.P11571133724250093226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017177 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P11571133724250093226

/-! ## A081329.P6589747194478038789

`∪[A017537(n), A323046(n+1)]`
-/

namespace A081329.P6589747194478038789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017537 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P6589747194478038789

/-! ## A081329.P12445910069227903417

`∪[A134155(n), A323046(n+1)]`
-/

namespace A081329.P12445910069227903417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134155 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323046 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081329.P12445910069227903417

/-! ## A081329.P1757092645767652960

`eq[0, A081326(1+n)]+1`
-/

namespace A081329.P1757092645767652960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081329.P1757092645767652960

/-! ## A081329.P6553563456945578083

`eq[0, A081327(n+1)]+1`
-/

namespace A081329.P6553563456945578083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081327 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081329.P6553563456945578083

/-!
# A081330: Numbers that can be written as sum of two 3-smooth numbers.

The programs for A081330, there is no canonical definition to state claims against.
-/

/-! ## A081330.P1677202517424293370

`∪[A081332(n+1), A081333(n+1)]`
-/

namespace A081330.P1677202517424293370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081332 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081333 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081330.P1677202517424293370

/-! ## A081330.P4490390876852922995

`fp[A081331(n+1)]+1`
-/

namespace A081330.P4490390876852922995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081331 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A081330.P4490390876852922995

/-! ## A081330.P16004969192454027205

`lt[0, A081326(n+1)]+1`
-/

namespace A081330.P16004969192454027205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A081330.P16004969192454027205

/-! ## A081330.P3789449164457171275

`lt[0, A081327(n+1)]+1`
-/

namespace A081330.P3789449164457171275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081327 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A081330.P3789449164457171275

/-! ## A081330.P6690056244047337367

`lt[A237442(n+2), 3]+2`
-/

namespace A081330.P6690056244047337367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237442 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A081330.P6690056244047337367

/-! ## A081330.P5073953560129700858

`lt[A196941(n+2), 4]+2`
-/

namespace A081330.P5073953560129700858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196941 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A081330.P5073953560129700858

/-! ## A081330.P6990598265144701118

`lt[1, A081328(n+1)+1]+1`
-/

namespace A081330.P6990598265144701118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081328 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A081330.P6990598265144701118

/-! ## A081330.P2930707520015989475

`lt[0, A081326(A028310(n))]`
-/

namespace A081330.P2930707520015989475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A081330.P2930707520015989475

/-! ## A081330.P16443101944902966805

`A020725(lt[0, A081326(n+1)])`
-/

namespace A081330.P16443101944902966805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A081330.P16443101944902966805

/-! ## A081330.P16097251385732771280

`eq[1, ceil(A081326(n+1)/A127336(n+2))]+1`
-/

namespace A081330.P16097251385732771280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A081326 (n + 1) : ℚ) / (A127336 (n + 2) : ℚ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081330.P16097251385732771280

/-!
# A081331: Number of numbers <= n that can be written as sum of two 3-smooth numbers.

The programs for A081331, there is no canonical definition to state claims against.
-/

/-! ## A081331.P9371339075628354825

`fp[A081330(n+1)-1]`
-/

namespace A081331.P9371339075628354825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081330 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A081331.P9371339075628354825

/-! ## A081331.P3254469025076807815

`∑[round(atan(A081326(n+1)))]`
-/

namespace A081331.P3254469025076807815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.arctan (A081326 (n + 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081331.P3254469025076807815

/-! ## A081331.P935739193532796118

`∑[char[A081330(1+n)-1]]`
-/

namespace A081331.P935739193532796118
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081330 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081331.P935739193532796118

/-! ## A081331.P3475101220930869781

`∑[A011558(A081327(n+1))]`
-/

namespace A081331.P3475101220930869781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011558 (A081327 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081331.P3475101220930869781

/-! ## A081331.P4758216946626948908

`∑[A081327(A081327(n+1)+1)]`
-/

namespace A081331.P4758216946626948908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081327 (A081327 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081331.P4758216946626948908

/-! ## A081331.P6345922979289723344

`∑[A000045(a(A081326(n+1)))]` with `a(0)=0, a(1)=1`
-/

namespace A081331.P6345922979289723344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  A000045 (f1 (A081326 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081331.P6345922979289723344

/-! ## A081331.P13036321663358135640

`∑[ceil(A081326(n+1)/A000040(n+1))]`
-/

namespace A081331.P13036321663358135640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A081326 (n + 1) : ℚ) / (A000040 (n + 1) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081331.P13036321663358135640

/-! ## A081331.P17505675470644952418

`∑[ceil(A081326(n+1)/A020639(n+1)²)]`
-/

namespace A081331.P17505675470644952418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A081326 (n + 1) : ℚ) / (A020639 (n + 1) ^ 2 : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081331.P17505675470644952418

/-! ## A081331.P18318491379623419422

`∑[char[lt[A196941(n+2), 4]+1]]`
-/

namespace A081331.P18318491379623419422
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196941 (n + 2)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j < (f4 j : ℤ)) n + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081331.P18318491379623419422

/-!
# A081332: Numbers having a unique partition into two 3-smooth numbers.

The programs for A081332, there is no canonical definition to state claims against.
-/

/-! ## A081332.P5473711189526150027

`eq[1, A081326(1+n)]+1`
-/

namespace A081332.P5473711189526150027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081332.P5473711189526150027

/-! ## A081332.P5287544661654189592

`eq[1, A081326(A028310(n))]`
-/

namespace A081332.P5287544661654189592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081332.P5287544661654189592

/-! ## A081332.P5114154128280588633

`A020725(eq[1, A081326(1+n)])`
-/

namespace A081332.P5114154128280588633
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A081332.P5114154128280588633

/-! ## A081332.P12956496619081571938

`A262564(eq[1, A081326(n+1)])`
-/

namespace A081332.P12956496619081571938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262564 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A081332.P12956496619081571938

/-! ## A081332.P12824501214506639399

`eq[1, A081326(A000007(n)+n)]`
-/

namespace A081332.P12824501214506639399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081332.P12824501214506639399

/-! ## A081332.P6828652357378503558

`A000720(p?[A000040(n+1)*A081326(n+1)])`
-/

namespace A081332.P6828652357378503558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A081326 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A081332.P6828652357378503558

/-! ## A081332.P6679750293821521345

`eq[1, A081326(A065033(2*n))]`
-/

namespace A081332.P6679750293821521345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081332.P6679750293821521345

/-! ## A081332.P5152586149416564305

`eq[1, A081326(A123108(2*n))]`
-/

namespace A081332.P5152586149416564305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081332.P5152586149416564305

/-!
# A081333: Numbers having more than one partition into two 3-smooth numbers.

The programs for A081333, there is no canonical definition to state claims against.
-/

/-! ## A081333.P7425000578415530565

`lt[1, A081326(n+1)]+1`
-/

namespace A081333.P7425000578415530565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A081333.P7425000578415530565

/-! ## A081333.P12275172105735653056

`lt[1, A081326(A028310(n))]`
-/

namespace A081333.P12275172105735653056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A081333.P12275172105735653056

/-! ## A081333.P16397615699659171815

`A020725(lt[1, A081326(n+1)])`
-/

namespace A081333.P16397615699659171815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A081333.P16397615699659171815

/-! ## A081333.P13358266624682417285

`lt[1, A081326(A289207(n)+2)]`
-/

namespace A081333.P13358266624682417285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (A289207 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A081333.P13358266624682417285

/-! ## A081333.P17767054377151963962

`lt[1, A081326(A000007(n)+n)]`
-/

namespace A081333.P17767054377151963962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A081333.P17767054377151963962

/-! ## A081333.P14306251468461593155

`lt[1, A081326(A233583(n+1))]`
-/

namespace A081333.P14306251468461593155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081326 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A081333.P14306251468461593155

/-!
# A081334: a(n) = sigma(2*n^2) modulo 4.

The programs for A081334, the canonical program `A081334.P8314980247781492951` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081334 has offset 1).

The definition of A081334 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081334.P750834401231033589

`A000203(2*(n+1)²)%4`
-/

namespace A081334.P750834401231033589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000203 (2 * (n + 1) ^ 2)) 4

end

end A081334.P750834401231033589

namespace A081334

/-- `A000203(2*(n+1)²)%4` -/
def P750834401231033589.Spec : Prop :=
  ∀ n, P750834401231033589.a n = A081334 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P750834401231033589.correct : P750834401231033589.Spec := by
  sequence_tactic Tactics.offset_window_closers [A081334] [A081334.P750834401231033589.a, A081334.P8314980247781492951.a] []

end A081334

/-! ## A081334.P8314980247781492951

`A010873(A065765(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A081334

/-- `A010873(A065765(n+1))` -/
def P8314980247781492951.Spec : Prop :=
  ∀ n, P8314980247781492951.a n = A081334 (n + 1)

theorem P8314980247781492951.correct : P8314980247781492951.Spec := by
  intro n
  simp only [A081334, Nat.add_sub_cancel]

end A081334

/-! ## A081334.P1730264111622119263

`Δ[A401408(n)]+2`
-/

namespace A081334.P1730264111622119263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401408 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A081334.P1730264111622119263

namespace A081334

/-- `Δ[A401408(n)]+2` -/
def P1730264111622119263.Spec : Prop :=
  ∀ n, P1730264111622119263.a n = A081334 (n + 1)

end A081334

/-! ## A081334.P11425184586865664008

`A209661(n+1)+2`
-/

namespace A081334.P11425184586865664008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209661 (n + 1) + 2

end

end A081334.P11425184586865664008

namespace A081334

/-- `A209661(n+1)+2` -/
def P11425184586865664008.Spec : Prop :=
  ∀ n, P11425184586865664008.a n = A081334 (n + 1)

end A081334

/-! ## A081334.P11848966489036601062

`A065765(n+1)%4`
-/

namespace A081334.P11848966489036601062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065765 (n + 1)) 4

end

end A081334.P11848966489036601062

namespace A081334

/-- `A065765(n+1)%4` -/
def P11848966489036601062.Spec : Prop :=
  ∀ n, P11848966489036601062.a n = A081334 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P11848966489036601062.correct : P11848966489036601062.Spec := by
  sequence_tactic Tactics.offset_window_closers [A081334] [A081334.P11848966489036601062.a, A081334.P8314980247781492951.a] []

end A081334

/-! ## A081334.P15716229844008624907

`or(1, gcd(2, A046080(n+1)))`
-/

namespace A081334.P15716229844008624907
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (Int.gcd 2 (A046080 (n + 1)))

end

end A081334.P15716229844008624907

namespace A081334

/-- `or(1, gcd(2, A046080(n+1)))` -/
def P15716229844008624907.Spec : Prop :=
  ∀ n, (P15716229844008624907.a n : ℤ) = A081334 (n + 1)

end A081334

/-! ## A081334.P15677344318918206087

`(n+1)/A209662(n+1)+2`
-/

namespace A081334.P15677344318918206087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A209662 (n + 1) : ℚ) + 2

end

end A081334.P15677344318918206087

namespace A081334

/-- `(n+1)/A209662(n+1)+2` -/
def P15677344318918206087.Spec : Prop :=
  ∀ n, P15677344318918206087.a n = (A081334 (n + 1) : ℚ)

end A081334

/-! ## A081334.P11802411455917527242

`A004200(A046109(n+1))`
-/

namespace A081334.P11802411455917527242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004200 (A046109 (n + 1)).toNat

end

end A081334.P11802411455917527242

namespace A081334

/-- `A004200(A046109(n+1))` -/
def P11802411455917527242.Spec : Prop :=
  ∀ n, P11802411455917527242.a n = A081334 (n + 1)

end A081334

/-! ## A081334.P6588674665939325538

`A176040(A078909(n+1))`
-/

namespace A081334.P6588674665939325538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176040 (A078909 (n + 1)).toNat

end

end A081334.P6588674665939325538

namespace A081334

/-- `A176040(A078909(n+1))` -/
def P6588674665939325538.Spec : Prop :=
  ∀ n, P6588674665939325538.a n = A081334 (n + 1)

end A081334

/-! ## A081334.P9472852964867271047

`A081325(2*(n+1))`
-/

namespace A081334.P9472852964867271047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081325 (2 * (n + 1))

end

end A081334.P9472852964867271047

namespace A081334

/-- `A081325(2*(n+1))` -/
def P9472852964867271047.Spec : Prop :=
  ∀ n, P9472852964867271047.a n = A081334 (n + 1)

end A081334

/-! ## A081334.P10721799656284853219

`A065764(2*(n+1))%4`
-/

namespace A081334.P10721799656284853219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065764 (2 * (n + 1))) 4

end

end A081334.P10721799656284853219

namespace A081334

/-- `A065764(2*(n+1))%4` -/
def P10721799656284853219.Spec : Prop :=
  ∀ n, P10721799656284853219.a n = A081334 (n + 1)

end A081334

/-! ## A081334.P2299381038390364114

`and(2, A065764(2*n+2))+1`
-/

namespace A081334.P2299381038390364114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A065764 (2 * n + 2)) + 1

end

end A081334.P2299381038390364114

namespace A081334

/-- `and(2, A065764(2*n+2))+1` -/
def P2299381038390364114.Spec : Prop :=
  ∀ n, P2299381038390364114.a n = A081334 (n + 1)

end A081334

/-! ## A081334.P11008176460726176259

`A084101(A035109(n+1))`
-/

namespace A081334.P11008176460726176259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084101 (A035109 (n + 1)).toNat

end

end A081334.P11008176460726176259

namespace A081334

/-- `A084101(A035109(n+1))` -/
def P11008176460726176259.Spec : Prop :=
  ∀ n, P11008176460726176259.a n = A081334 (n + 1)

end A081334

/-! ## A081334.P10808581958978666268

`and(3, 2-∑{d}[(n+1)², n-#+n])`
-/

namespace A081334.P10808581958978666268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (2 - ∑ d ∈ Nat.divisors (f1 n), ((n : ℤ) - (d : ℤ) + (n : ℤ)))

end

end A081334.P10808581958978666268

namespace A081334

/-- `and(3, 2-∑{d}[(n+1)², n-#+n])` -/
def P10808581958978666268.Spec : Prop :=
  ∀ n, P10808581958978666268.a n = A081334 (n + 1)

end A081334

/-! ## A081334.P50690145452357911

`(∑{d}[∑[2*(2*n+1)], #]/3+2)%4`
-/

namespace A081334.P50690145452357911
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / 3 + 2)) 4

end

end A081334.P50690145452357911

namespace A081334

/-- `(∑{d}[∑[2*(2*n+1)], #]/3+2)%4` -/
def P50690145452357911.Spec : Prop :=
  ∀ n, P50690145452357911.a n = A081334 (n + 1)

end A081334

/-! ## A081334.P5967128987803052460

`and(2, ∑{d}[∑[2*(2*n+1)], #]/3+1)+1`
-/

namespace A081334.P5967128987803052460
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (SequenceMachineLib.roundAway (((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / 3 + 1)) + 1

end

end A081334.P5967128987803052460

namespace A081334

/-- `and(2, ∑{d}[∑[2*(2*n+1)], #]/3+1)+1` -/
def P5967128987803052460.Spec : Prop :=
  ∀ n, P5967128987803052460.a n = A081334 (n + 1)

end A081334

/-! ## A081334.P17503642868570753324

`∑{d}[(2*(n+1))², #]%4`
-/

namespace A081334.P17503642868570753324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), d) % 4

end

end A081334.P17503642868570753324

namespace A081334

/-- `∑{d}[(2*(n+1))², #]%4` -/
def P17503642868570753324.Spec : Prop :=
  ∀ n, (P17503642868570753324.a n : ℤ) = A081334 (n + 1)

end A081334

/-! ## A081334.P14970519791675130181

`and(3, ∑{d}[(2*(n+1))², #])`
-/

namespace A081334.P14970519791675130181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 3 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A081334.P14970519791675130181

namespace A081334

/-- `and(3, ∑{d}[(2*(n+1))², #])` -/
def P14970519791675130181.Spec : Prop :=
  ∀ n, (P14970519791675130181.a n : ℤ) = A081334 (n + 1)

end A081334

/-! ## A081334.P5631316878752730208

`and(2, 2*n-A000203(∑[2*n+1]))+1`
-/

namespace A081334.P5631316878752730208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 ((2 * n : ℤ) - A000203 (∑ j ∈ Finset.range (n + 1), f1 j)) + 1

end

end A081334.P5631316878752730208

namespace A081334

/-- `and(2, 2*n-A000203(∑[2*n+1]))+1` -/
def P5631316878752730208.Spec : Prop :=
  ∀ n, P5631316878752730208.a n = A081334 (n + 1)

end A081334

/-! ## A081334.P17281870756083717873

`and(2, A000203(lcm(2, (n+1)²)))+1`
-/

namespace A081334.P17281870756083717873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A000203 (Nat.lcm 2 ((n + 1) ^ 2))) + 1

end

end A081334.P17281870756083717873

namespace A081334

/-- `and(2, A000203(lcm(2, (n+1)²)))+1` -/
def P17281870756083717873.Spec : Prop :=
  ∀ n, P17281870756083717873.a n = A081334 (n + 1)

end A081334

/-!
# A081335: a(n) = (6^n + 2^n)/2.

The programs for A081335, the canonical program `A081335.P912104034244107122` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081335 has offset 0).

The definition of A081335 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(6^n+2^n)/2` (program `A081335.P7228516450951102431`, by `A081335.P7228516450951102431.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081335.P1086634674945811634

`ogf((1-4x)/(1-8x+12x^2))`
-/

namespace A081335.P1086634674945811634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4] [1, -8, 12] n

end

end A081335.P1086634674945811634

namespace A081335

/-- `ogf((1-4x)/(1-8x+12x^2))` -/
def P1086634674945811634.Spec : Prop :=
  ∀ n, P1086634674945811634.a n = A081335 n

/-- Found by the tactic `generating_function`. -/
theorem P1086634674945811634.correct : P1086634674945811634.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081335, Nat.add_sub_cancel, A081335.P1086634674945811634.a, A081335.P912104034244107122.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081335

/-! ## A081335.P7228516450951102431

`(6^n+2^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081335.P7228516450951102431
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 ^ n + 2 ^ n : ℚ) / 2

end

end A081335.P7228516450951102431

namespace A081335

/-- `(6^n+2^n)/2` -/
def P7228516450951102431.Spec : Prop :=
  ∀ n, P7228516450951102431.a n = (A081335 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7228516450951102431.correct : P7228516450951102431.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081335, Nat.add_sub_cancel, A081335.P7228516450951102431.a, A081335.P912104034244107122.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081335, Nat.add_sub_cancel, A081335.P7228516450951102431.a, A081335.P912104034244107122.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081335

/-! ## A081335.P912104034244107122

`8*a(n-1)-12*a(n-2)` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081335

/-- `8*a(n-1)-12*a(n-2)` -/
def P912104034244107122.Spec : Prop :=
  ∀ n, P912104034244107122.a n = A081335 n

theorem P912104034244107122.correct : P912104034244107122.Spec := by
  intro n
  simp only [A081335]

end A081335

/-! ## A081335.P8136868256704733848

`∑{#}[floor(n/2), C(n, 2*#)*4^(n-#)]`
-/

namespace A081335.P8136868256704733848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose n (2 * k) : ℚ) * (4 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A081335.P8136868256704733848

namespace A081335

/-- `∑{#}[floor(n/2), C(n, 2*#)*4^(n-#)]` -/
def P8136868256704733848.Spec : Prop :=
  ∀ n, P8136868256704733848.a n = (A081335 n : ℚ)

end A081335

/-! ## A081335.P12240798257661665224

`∑{#}[n, 4^#*A098158(C(n+1, 2)+#)]`
-/

namespace A081335.P12240798257661665224
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (4 ^ k : ℤ) * A098158 (Nat.choose (n + 1) 2 + k)

end

end A081335.P12240798257661665224

namespace A081335

/-- `∑{#}[n, 4^#*A098158(C(n+1, 2)+#)]` -/
def P12240798257661665224.Spec : Prop :=
  ∀ n, P12240798257661665224.a n = A081335 n

end A081335

/-! ## A081335.P17972544418118455635

`6*a(n-1)-2^n` with `a(0)=1`
-/

namespace A081335.P17972544418118455635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  6 * a (n - 1) - (2 ^ n : ℤ)

end

end A081335.P17972544418118455635

namespace A081335

/-- `6*a(n-1)-2^n` -/
def P17972544418118455635.Spec : Prop :=
  ∀ n, P17972544418118455635.a n = A081335 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17972544418118455635.correct : P17972544418118455635.Spec := by
  sequence_tactic Tactics.keepers_merged [A081335] [A081335.P17972544418118455635.a, A081335.P912104034244107122.a] []

end A081335

/-! ## A081335.P10154777085747804288

`(2^n+6^n)*tan(acot(2))`
-/

namespace A081335.P10154777085747804288
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 ^ n + 6 ^ n : ℝ) * Real.tan (SequenceMachineLib.acot (2 : ℝ))

end

end A081335.P10154777085747804288

namespace A081335

/-- `(2^n+6^n)*tan(acot(2))` -/
def P10154777085747804288.Spec : Prop :=
  ∀ n, P10154777085747804288.a n = (A081335 n : ℝ)

end A081335

/-! ## A081335.P5617249909777148779

`lcm((2^ceil(n/2))², ∑[ceil(3^(n-1))])`
-/

namespace A081335.P5617249909777148779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway (((2 : ℚ) ^ (⌈(n : ℚ) / 2⌉ : ℤ)) ^ 2)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081335.P5617249909777148779

namespace A081335

/-- `lcm((2^ceil(n/2))², ∑[ceil(3^(n-1))])` -/
def P5617249909777148779.Spec : Prop :=
  ∀ n, (P5617249909777148779.a n : ℤ) = A081335 n

end A081335

/-! ## A081335.P14979055990579466216

`ceil(2^(n-1))*ceil(3^n+abs(sin(n)))`
-/

namespace A081335.P14979055990579466216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ * ⌈(3 ^ n : ℝ) + |Real.sin (n : ℝ)|⌉

end

end A081335.P14979055990579466216

namespace A081335

/-- `ceil(2^(n-1))*ceil(3^n+abs(sin(n)))` -/
def P14979055990579466216.Spec : Prop :=
  ∀ n, P14979055990579466216.a n = A081335 n

end A081335

/-! ## A081335.P11401208183369078793

`ceil(2^(n-1))*ceil(3^n+sin(n)²)`
-/

namespace A081335.P11401208183369078793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ * ⌈(3 ^ n : ℝ) + Real.sin (n : ℝ) ^ 2⌉

end

end A081335.P11401208183369078793

namespace A081335

/-- `ceil(2^(n-1))*ceil(3^n+sin(n)²)` -/
def P11401208183369078793.Spec : Prop :=
  ∀ n, P11401208183369078793.a n = A081335 n

end A081335

/-! ## A081335.P16387940029037564359

`(∑[floor(3^(n-1))]+(1-char[1])!)*2^n`
-/

namespace A081335.P16387940029037564359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + (Nat.factorial (1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)).toNat : ℤ)) * (2 ^ n : ℤ)

end

end A081335.P16387940029037564359

namespace A081335

/-- `(∑[floor(3^(n-1))]+(1-char[1])!)*2^n` -/
def P16387940029037564359.Spec : Prop :=
  ∀ n, P16387940029037564359.a n = A081335 n

end A081335

/-! ## A081335.P17561297805852939714

`record[(floor(3^(n-1))+1)*abs(ceil((-2)^(n-2)))]`
-/

namespace A081335.P17561297805852939714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ + 1) * |⌈(-2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)⌉|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081335.P17561297805852939714

namespace A081335

/-- `record[(floor(3^(n-1))+1)*abs(ceil((-2)^(n-2)))]` -/
def P17561297805852939714.Spec : Prop :=
  ∀ n, P17561297805852939714.a n = A081335 n

end A081335

/-! ## A081335.P2565582840269558832

`ceil(A155589(n)/2)`
-/

namespace A081335.P2565582840269558832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A155589 n : ℚ) / 2⌉

end

end A081335.P2565582840269558832

namespace A081335

/-- `ceil(A155589(n)/2)` -/
def P2565582840269558832.Spec : Prop :=
  ∀ n, P2565582840269558832.a n = A081335 n

end A081335

/-! ## A081335.P6855374709376657651

`1/2*A074601(n)`
-/

namespace A081335.P6855374709376657651
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A074601 n : ℚ)

end

end A081335.P6855374709376657651

namespace A081335

/-- `1/2*A074601(n)` -/
def P6855374709376657651.Spec : Prop :=
  ∀ n, P6855374709376657651.a n = (A081335 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P6855374709376657651.correct : P6855374709376657651.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081335, Nat.add_sub_cancel, A081335.P6855374709376657651.a, A081335.P912104034244107122.a, A074601, A074601.P15053699154710411113.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081335, Nat.add_sub_cancel, A081335.P6855374709376657651.a, A081335.P912104034244107122.a, A074601, A074601.P15053699154710411113.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A081335

/-! ## A081335.P5031316944933183314

`2^n*A007051(n)`
-/

namespace A081335.P5031316944933183314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A007051 n

end

end A081335.P5031316944933183314

namespace A081335

/-- `2^n*A007051(n)` -/
def P5031316944933183314.Spec : Prop :=
  ∀ n, P5031316944933183314.a n = A081335 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5031316944933183314.correct : P5031316944933183314.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081335] [A081335.P5031316944933183314.a, A081335.P912104034244107122.a] [A007051, A007051.P7538091996316338365.a]

end A081335

/-! ## A081335.P15645312118335079962

`Δ[∑[A092807(n)]/2]`
-/

namespace A081335.P15645312118335079962
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092807 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081335.P15645312118335079962

namespace A081335

/-- `Δ[∑[A092807(n)]/2]` -/
def P15645312118335079962.Spec : Prop :=
  ∀ n, P15645312118335079962.a n = (A081335 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15645312118335079962.correct : P15645312118335079962.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081335] [A081335.P15645312118335079962.f2, A081335.P15645312118335079962.f1, A081335.P15645312118335079962.a, A081335.P912104034244107122.a] [A092807, A092807.P7830710792441340514.a]

end A081335

/-! ## A081335.P9585032059890169016

`abs(2^n*A341463(n))`
-/

namespace A081335.P9585032059890169016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 ^ n : ℤ) * A341463 n|

end

end A081335.P9585032059890169016

namespace A081335

/-- `abs(2^n*A341463(n))` -/
def P9585032059890169016.Spec : Prop :=
  ∀ n, P9585032059890169016.a n = A081335 n

end A081335

/-! ## A081335.P791407570603001668

`2^n*A124302(n+1)`
-/

namespace A081335.P791407570603001668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A124302 (n + 1)

end

end A081335.P791407570603001668

namespace A081335

/-- `2^n*A124302(n+1)` -/
def P791407570603001668.Spec : Prop :=
  ∀ n, P791407570603001668.a n = A081335 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P791407570603001668.correct : P791407570603001668.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081335] [A081335.P791407570603001668.a, A081335.P912104034244107122.a] [A124302, A124302.P7197067930557024172.a]

end A081335

/-! ## A081335.P1457282564006975256

`2^(n-1)*A034472(n)`
-/

namespace A081335.P1457282564006975256
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A034472 n : ℚ)

end

end A081335.P1457282564006975256

namespace A081335

/-- `2^(n-1)*A034472(n)` -/
def P1457282564006975256.Spec : Prop :=
  ∀ n, P1457282564006975256.a n = (A081335 n : ℚ)

end A081335

/-! ## A081335.P11853296326816824136

`2^(n-2)*A115099(n)`
-/

namespace A081335.P11853296326816824136
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (A115099 n : ℚ)

end

end A081335.P11853296326816824136

namespace A081335

/-- `2^(n-2)*A115099(n)` -/
def P11853296326816824136.Spec : Prop :=
  ∀ n, P11853296326816824136.a n = (A081335 n : ℚ)

end A081335

/-!
# A081336: a(n) = (7^n + 3^n)/2.

The programs for A081336, the canonical program `A081336.P4785163197925752901` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081336 has offset 0).

The definition of A081336 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7^n+3^n)/2` (program `A081336.P13901501871941071515`, by `A081336.P13901501871941071515.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081336.P10744138870804316067

`ogf((1-5x)/(1-10x+21x^2))`
-/

namespace A081336.P10744138870804316067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5] [1, -10, 21] n

end

end A081336.P10744138870804316067

namespace A081336

/-- `ogf((1-5x)/(1-10x+21x^2))` -/
def P10744138870804316067.Spec : Prop :=
  ∀ n, P10744138870804316067.a n = A081336 n

/-- Found by the tactic `generating_function`. -/
theorem P10744138870804316067.correct : P10744138870804316067.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081336, Nat.add_sub_cancel, A081336.P10744138870804316067.a, A081336.P4785163197925752901.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081336

/-! ## A081336.P13901501871941071515

`(7^n+3^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081336.P13901501871941071515
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 ^ n + 3 ^ n : ℚ) / 2

end

end A081336.P13901501871941071515

namespace A081336

/-- `(7^n+3^n)/2` -/
def P13901501871941071515.Spec : Prop :=
  ∀ n, P13901501871941071515.a n = (A081336 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P13901501871941071515.correct : P13901501871941071515.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081336, Nat.add_sub_cancel, A081336.P13901501871941071515.a, A081336.P4785163197925752901.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081336, Nat.add_sub_cancel, A081336.P13901501871941071515.a, A081336.P4785163197925752901.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081336

/-! ## A081336.P4785163197925752901

`10*a(n-1)-21*a(n-2)` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081336

/-- `10*a(n-1)-21*a(n-2)` -/
def P4785163197925752901.Spec : Prop :=
  ∀ n, P4785163197925752901.a n = A081336 n

theorem P4785163197925752901.correct : P4785163197925752901.Spec := by
  intro n
  simp only [A081336]

end A081336

/-! ## A081336.P4464564579710225577

`ceil(A155605(n)/2)`
-/

namespace A081336.P4464564579710225577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A155605 n : ℚ) / 2⌉

end

end A081336.P4464564579710225577

namespace A081336

/-- `ceil(A155605(n)/2)` -/
def P4464564579710225577.Spec : Prop :=
  ∀ n, P4464564579710225577.a n = A081336 n

end A081336

/-! ## A081336.P12549951491816195597

`2*A193661(n)-1`
-/

namespace A081336.P12549951491816195597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A193661 n - 1

end

end A081336.P12549951491816195597

namespace A081336

/-- `2*A193661(n)-1` -/
def P12549951491816195597.Spec : Prop :=
  ∀ n, P12549951491816195597.a n = A081336 n

end A081336

/-! ## A081336.P15989358232523108409

`∑{#}[n, C(n, #)*A081335(#)]`
-/

namespace A081336.P15989358232523108409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081335 k

end

end A081336.P15989358232523108409

namespace A081336

/-- `∑{#}[n, C(n, #)*A081335(#)]` -/
def P15989358232523108409.Spec : Prop :=
  ∀ n, P15989358232523108409.a n = A081336 n

end A081336

/-! ## A081336.P20156619822522585

`A034494(n)+A003462(n)`
-/

namespace A081336.P20156619822522585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034494 n + A003462 n

end

end A081336.P20156619822522585

namespace A081336

/-- `A034494(n)+A003462(n)` -/
def P20156619822522585.Spec : Prop :=
  ∀ n, P20156619822522585.a n = A081336 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P20156619822522585.correct : P20156619822522585.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081336] [A081336.P20156619822522585.a, A081336.P4785163197925752901.a] [A003462, A003462.P13985754852886705544.a, A034494, A034494.P6152540667453221608.a]

end A081336

/-! ## A081336.P6554810031184587918

`A120741(n)+A007051(n)`
-/

namespace A081336.P6554810031184587918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120741 n + A007051 n

end

end A081336.P6554810031184587918

namespace A081336

/-- `A120741(n)+A007051(n)` -/
def P6554810031184587918.Spec : Prop :=
  ∀ n, P6554810031184587918.a n = A081336 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6554810031184587918.correct : P6554810031184587918.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081336] [A081336.P6554810031184587918.a, A081336.P4785163197925752901.a] [A007051, A007051.P7538091996316338365.a, A120741, A120741.P5110243079029674494.a]

end A081336

/-! ## A081336.P8302423445653174040

`A120741(n)+Δ[A164039(n)]`
-/

namespace A081336.P8302423445653174040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164039 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120741 n + (f1 (n + 1) - f1 n)

end

end A081336.P8302423445653174040

namespace A081336

/-- `A120741(n)+Δ[A164039(n)]` -/
def P8302423445653174040.Spec : Prop :=
  ∀ n, P8302423445653174040.a n = A081336 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8302423445653174040.correct : P8302423445653174040.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081336] [A081336.P8302423445653174040.f1, A081336.P8302423445653174040.a, A081336.P4785163197925752901.a] [A120741, A120741.P5110243079029674494.a, A164039, A164039.P1648318894588228818.a]

end A081336

/-! ## A081336.P12366445206696852342

`A007051(n)+A034494(n)-1`
-/

namespace A081336.P12366445206696852342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 n + (A034494 n - 1)

end

end A081336.P12366445206696852342

namespace A081336

/-- `A007051(n)+A034494(n)-1` -/
def P12366445206696852342.Spec : Prop :=
  ∀ n, P12366445206696852342.a n = A081336 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12366445206696852342.correct : P12366445206696852342.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081336] [A081336.P12366445206696852342.a, A081336.P4785163197925752901.a] [A007051, A007051.P7538091996316338365.a, A034494, A034494.P6152540667453221608.a]

end A081336

/-! ## A081336.P187943878378684183

`A000244(n)+A190541(n)/2`
-/

namespace A081336.P187943878378684183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000244 n : ℚ) + (A190541 n : ℚ) / 2

end

end A081336.P187943878378684183

namespace A081336

/-- `A000244(n)+A190541(n)/2` -/
def P187943878378684183.Spec : Prop :=
  ∀ n, P187943878378684183.a n = (A081336 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P187943878378684183.correct : P187943878378684183.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081336, Nat.add_sub_cancel, A081336.P187943878378684183.a, A081336.P4785163197925752901.a, A000244, A000244.P17162167222172810417.a, A190541, A190541.P13360383706899015187.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081336, Nat.add_sub_cancel, A081336.P187943878378684183.a, A081336.P4785163197925752901.a, A000244, A000244.P17162167222172810417.a, A190541, A190541.P13360383706899015187.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A081336

/-! ## A081336.P7301129427763550110

`A000420(n)-A190541(n)/2`
-/

namespace A081336.P7301129427763550110
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000420 n : ℚ) - (A190541 n : ℚ) / 2

end

end A081336.P7301129427763550110

namespace A081336

/-- `A000420(n)-A190541(n)/2` -/
def P7301129427763550110.Spec : Prop :=
  ∀ n, P7301129427763550110.a n = (A081336 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P7301129427763550110.correct : P7301129427763550110.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081336, Nat.add_sub_cancel, A081336.P7301129427763550110.a, A081336.P4785163197925752901.a, A000420, A000420.P3695589171832359676.a, A190541, A190541.P13360383706899015187.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081336, Nat.add_sub_cancel, A081336.P7301129427763550110.a, A081336.P4785163197925752901.a, A000420, A000420.P3695589171832359676.a, A190541, A190541.P13360383706899015187.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A081336

/-! ## A081336.P15971831710863364058

`∑[(A055272(n)+A025192(n))/2]`
-/

namespace A081336.P15971831710863364058
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055272 n + A025192 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081336.P15971831710863364058

namespace A081336

/-- `∑[(A055272(n)+A025192(n))/2]` -/
def P15971831710863364058.Spec : Prop :=
  ∀ n, P15971831710863364058.a n = (A081336 n : ℚ)

end A081336

/-! ## A081336.P13202636023505221346

`Δ[(A023000(n)+A003462(n))/2]`
-/

namespace A081336.P13202636023505221346
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023000 n + A003462 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081336.P13202636023505221346

namespace A081336

/-- `Δ[(A023000(n)+A003462(n))/2]` -/
def P13202636023505221346.Spec : Prop :=
  ∀ n, P13202636023505221346.a n = (A081336 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13202636023505221346.correct : P13202636023505221346.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081336] [A081336.P13202636023505221346.f1, A081336.P13202636023505221346.a, A081336.P4785163197925752901.a] [A003462, A003462.P13985754852886705544.a, A023000, A023000.P211291010459174643.a]

end A081336

/-! ## A081336.P12412428844819263066

`A000244(n)+Δ[A341590(n)/2]`
-/

namespace A081336.P12412428844819263066
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A341590 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000244 n : ℚ) + (f1 (n + 1) - f1 n)

end

end A081336.P12412428844819263066

namespace A081336

/-- `A000244(n)+Δ[A341590(n)/2]` -/
def P12412428844819263066.Spec : Prop :=
  ∀ n, P12412428844819263066.a n = (A081336 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12412428844819263066.correct : P12412428844819263066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081336] [A081336.P12412428844819263066.f1, A081336.P12412428844819263066.a, A081336.P4785163197925752901.a] [A000244, A000244.P17162167222172810417.a, A341590, A341590.P149932768795882205.a]

end A081336

/-! ## A081336.P16068333805641813088

`A034494(n)+record[A140313(n+1)]`
-/

namespace A081336.P16068333805641813088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140313 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034494 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081336.P16068333805641813088

namespace A081336

/-- `A034494(n)+record[A140313(n+1)]` -/
def P16068333805641813088.Spec : Prop :=
  ∀ n, P16068333805641813088.a n = A081336 n

end A081336

/-! ## A081336.P15609379534843775791

`(A024075(n)+A024023(n))/2+1`
-/

namespace A081336.P15609379534843775791
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024075 n + A024023 n : ℚ) / 2 + 1

end

end A081336.P15609379534843775791

namespace A081336

/-- `(A024075(n)+A024023(n))/2+1` -/
def P15609379534843775791.Spec : Prop :=
  ∀ n, P15609379534843775791.a n = (A081336 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P15609379534843775791.correct : P15609379534843775791.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081336, Nat.add_sub_cancel, A081336.P15609379534843775791.a, A081336.P4785163197925752901.a, A024023, A024023.P3457506902639293536.a, A024075, A024075.P909197775632093808.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081336, Nat.add_sub_cancel, A081336.P15609379534843775791.a, A081336.P4785163197925752901.a, A024023, A024023.P3457506902639293536.a, A024075, A024075.P909197775632093808.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A081336

/-! ## A081336.P13660028345054088934

`A000420(n)+A000420(n)-A165147(n)`
-/

namespace A081336.P13660028345054088934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 n + (A000420 n - A165147 n)

end

end A081336.P13660028345054088934

namespace A081336

/-- `A000420(n)+A000420(n)-A165147(n)` -/
def P13660028345054088934.Spec : Prop :=
  ∀ n, P13660028345054088934.a n = A081336 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13660028345054088934.correct : P13660028345054088934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081336] [A081336.P13660028345054088934.a, A081336.P4785163197925752901.a] [A000420, A000420.P3695589171832359676.a, A165147, A165147.P4868264087400839866.a]

end A081336

/-! ## A081336.P15266537442357454690

`2*A000420(n)-A165147(n)`
-/

namespace A081336.P15266537442357454690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000420 n - A165147 n

end

end A081336.P15266537442357454690

namespace A081336

/-- `2*A000420(n)-A165147(n)` -/
def P15266537442357454690.Spec : Prop :=
  ∀ n, P15266537442357454690.a n = A081336 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15266537442357454690.correct : P15266537442357454690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081336] [A081336.P15266537442357454690.a, A081336.P4785163197925752901.a] [A000420, A000420.P3695589171832359676.a, A165147, A165147.P4868264087400839866.a]

end A081336

/-!
# A081337: a(n) = (8^n + 4^n)/2.

The programs for A081337, the canonical program `A081337.P10664475885898837252` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081337 has offset 0).

The definition of A081337 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(8^n+4^n)/2` (program `A081337.P10361331285330946587`, by `A081337.P10361331285330946587.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081337.P13727506349820221995

`ogf((1-6x)/(1-12x+32x^2))`
-/

namespace A081337.P13727506349820221995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6] [1, -12, 32] n

end

end A081337.P13727506349820221995

namespace A081337

/-- `ogf((1-6x)/(1-12x+32x^2))` -/
def P13727506349820221995.Spec : Prop :=
  ∀ n, P13727506349820221995.a n = A081337 n

/-- Found by the tactic `generating_function`. -/
theorem P13727506349820221995.correct : P13727506349820221995.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081337, Nat.add_sub_cancel, A081337.P13727506349820221995.a, A081337.P10664475885898837252.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081337

/-! ## A081337.P10361331285330946587

`(8^n+4^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081337.P10361331285330946587
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 ^ n + 4 ^ n : ℚ) / 2

end

end A081337.P10361331285330946587

namespace A081337

/-- `(8^n+4^n)/2` -/
def P10361331285330946587.Spec : Prop :=
  ∀ n, P10361331285330946587.a n = (A081337 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10361331285330946587.correct : P10361331285330946587.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081337, Nat.add_sub_cancel, A081337.P10361331285330946587.a, A081337.P10664475885898837252.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081337, Nat.add_sub_cancel, A081337.P10361331285330946587.a, A081337.P10664475885898837252.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081337

/-! ## A081337.P10664475885898837252

`12*a(n-1)-32*a(n-2)` with `a(0)=1, a(1)=6`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081337

/-- `12*a(n-1)-32*a(n-2)` -/
def P10664475885898837252.Spec : Prop :=
  ∀ n, P10664475885898837252.a n = A081337 n

theorem P10664475885898837252.correct : P10664475885898837252.Spec := by
  intro n
  simp only [A081337]

end A081337

/-! ## A081337.P17491682347780108317

`2^n*C(1+2^n, 2)`
-/

namespace A081337.P17491682347780108317
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * Nat.choose (1 + 2 ^ n) 2

end

end A081337.P17491682347780108317

namespace A081337

/-- `2^n*C(1+2^n, 2)` -/
def P17491682347780108317.Spec : Prop :=
  ∀ n, (P17491682347780108317.a n : ℤ) = A081337 n

end A081337

/-! ## A081337.P4104959611439164178

`record[A098657(n)]`
-/

namespace A081337.P4104959611439164178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081337.P4104959611439164178

namespace A081337

/-- `record[A098657(n)]` -/
def P4104959611439164178.Spec : Prop :=
  ∀ n, P4104959611439164178.a n = A081337 n

end A081337

/-! ## A081337.P805722368447836137

`A098657(2*n)`
-/

namespace A081337.P805722368447836137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098657 (2 * n)

end

end A081337.P805722368447836137

namespace A081337

/-- `A098657(2*n)` -/
def P805722368447836137.Spec : Prop :=
  ∀ n, P805722368447836137.a n = A081337 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P805722368447836137.correct : P805722368447836137.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081337] [A081337.P805722368447836137.a, A081337.P10664475885898837252.a] [A098657, A098657.P5463414894226082357.a]

end A081337

/-! ## A081337.P11429852258590222457

`2^n*A007582(n)`
-/

namespace A081337.P11429852258590222457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A007582 n

end

end A081337.P11429852258590222457

namespace A081337

/-- `2^n*A007582(n)` -/
def P11429852258590222457.Spec : Prop :=
  ∀ n, P11429852258590222457.a n = A081337 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11429852258590222457.correct : P11429852258590222457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081337] [A081337.P11429852258590222457.a, A081337.P10664475885898837252.a] [A007582, A007582.P14418958717774849752.a]

end A081337

/-! ## A081337.P11579134077430765629

`record[lcm(2^n, A051437(n))]`
-/

namespace A081337.P11579134077430765629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 ^ n : ℤ) (A051437 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081337.P11579134077430765629

namespace A081337

/-- `record[lcm(2^n, A051437(n))]` -/
def P11579134077430765629.Spec : Prop :=
  ∀ n, (P11579134077430765629.a n : ℤ) = A081337 n

end A081337

/-! ## A081337.P8722609026675858716

`∑{#}[n, C(n, #)*A081336(#)]`
-/

namespace A081337.P8722609026675858716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A081336 k

end

end A081337.P8722609026675858716

namespace A081337

/-- `∑{#}[n, C(n, #)*A081336(#)]` -/
def P8722609026675858716.Spec : Prop :=
  ∀ n, P8722609026675858716.a n = A081337 n

end A081337

/-! ## A081337.P4213191262973657727

`8*a(n-1)-A081294(n)` with `a(0)=1`
-/

namespace A081337.P4213191262973657727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  8 * a (n - 1) - A081294 n

end

end A081337.P4213191262973657727

namespace A081337

/-- `8*a(n-1)-A081294(n)` -/
def P4213191262973657727.Spec : Prop :=
  ∀ n, P4213191262973657727.a n = A081337 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4213191262973657727.correct : P4213191262973657727.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081337] [A081337.P4213191262973657727.a, A081337.P10664475885898837252.a] [A081294, A081294.P14054507065107062197.a]

end A081337

/-! ## A081337.P11645793972131560830

`8*a(n-1)-A011782(2*n)` with `a(0)=1`
-/

namespace A081337.P11645793972131560830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  8 * a (n - 1) - A011782 (2 * n)

end

end A081337.P11645793972131560830

namespace A081337

/-- `8*a(n-1)-A011782(2*n)` -/
def P11645793972131560830.Spec : Prop :=
  ∀ n, P11645793972131560830.a n = A081337 n

end A081337

/-! ## A081337.P11843381106455905015

`A081294(n)*A083318(n)`
-/

namespace A081337.P11843381106455905015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081294 n * A083318 n

end

end A081337.P11843381106455905015

namespace A081337

/-- `A081294(n)*A083318(n)` -/
def P11843381106455905015.Spec : Prop :=
  ∀ n, P11843381106455905015.a n = A081337 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11843381106455905015.correct : P11843381106455905015.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081337] [A081337.P11843381106455905015.a, A081337.P10664475885898837252.a] [A081294, A081294.P14054507065107062197.a, A083318, A083318.P12261063635234226654.a]

end A081337

/-! ## A081337.P10739985246590402980

`lcm(A007582(n), A009117(n))`
-/

namespace A081337.P10739985246590402980
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A007582 n) (A009117 n)

end

end A081337.P10739985246590402980

namespace A081337

/-- `lcm(A007582(n), A009117(n))` -/
def P10739985246590402980.Spec : Prop :=
  ∀ n, (P10739985246590402980.a n : ℤ) = A081337 n

end A081337

/-! ## A081337.P13482573267390136715

`lcm(A081294(n), A134351(n))`
-/

namespace A081337.P13482573267390136715
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A081294 n) (A134351 n)

end

end A081337.P13482573267390136715

namespace A081337

/-- `lcm(A081294(n), A134351(n))` -/
def P13482573267390136715.Spec : Prop :=
  ∀ n, (P13482573267390136715.a n : ℤ) = A081337 n

end A081337

/-! ## A081337.P7245070161464165165

`A007582(n)*A011782(n+1)`
-/

namespace A081337.P7245070161464165165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007582 n * A011782 (n + 1)

end

end A081337.P7245070161464165165

namespace A081337

/-- `A007582(n)*A011782(n+1)` -/
def P7245070161464165165.Spec : Prop :=
  ∀ n, P7245070161464165165.a n = A081337 n

end A081337

/-! ## A081337.P15480865482726787163

`A007582(n)*A131577(n+1)`
-/

namespace A081337.P15480865482726787163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007582 n * A131577 (n + 1)

end

end A081337.P15480865482726787163

namespace A081337

/-- `A007582(n)*A131577(n+1)` -/
def P15480865482726787163.Spec : Prop :=
  ∀ n, P15480865482726787163.a n = A081337 n

end A081337

/-! ## A081337.P18305187585335785877

`A007582(n)*A016116(2*n)`
-/

namespace A081337.P18305187585335785877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007582 n * A016116 (2 * n)

end

end A081337.P18305187585335785877

namespace A081337

/-- `A007582(n)*A016116(2*n)` -/
def P18305187585335785877.Spec : Prop :=
  ∀ n, P18305187585335785877.a n = A081337 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18305187585335785877.correct : P18305187585335785877.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081337] [A081337.P18305187585335785877.a, A081337.P10664475885898837252.a] [A007582, A007582.P14418958717774849752.a, A016116, A016116.P661627231399665482.a]

end A081337

/-! ## A081337.P6105790930364817289

`A007582(n)*A077957(2*n)`
-/

namespace A081337.P6105790930364817289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007582 n * A077957 (2 * n)

end

end A081337.P6105790930364817289

namespace A081337

/-- `A007582(n)*A077957(2*n)` -/
def P6105790930364817289.Spec : Prop :=
  ∀ n, P6105790930364817289.a n = A081337 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6105790930364817289.correct : P6105790930364817289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081337] [A081337.P6105790930364817289.a, A081337.P10664475885898837252.a] [A007582, A007582.P14418958717774849752.a, A077957, A077957.P5207507075211113912.a]

end A081337

/-! ## A081337.P15748035594566267462

`A011782(2*n)*A083318(n)`
-/

namespace A081337.P15748035594566267462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (2 * n) * A083318 n

end

end A081337.P15748035594566267462

namespace A081337

/-- `A011782(2*n)*A083318(n)` -/
def P15748035594566267462.Spec : Prop :=
  ∀ n, P15748035594566267462.a n = A081337 n

end A081337

/-! ## A081337.P3823035295274858350

`A007582(n)*A152166(2*n)`
-/

namespace A081337.P3823035295274858350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007582 n * A152166 (2 * n)

end

end A081337.P3823035295274858350

namespace A081337

/-- `A007582(n)*A152166(2*n)` -/
def P3823035295274858350.Spec : Prop :=
  ∀ n, P3823035295274858350.a n = A081337 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3823035295274858350.correct : P3823035295274858350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081337] [A081337.P3823035295274858350.a, A081337.P10664475885898837252.a] [A007582, A007582.P14418958717774849752.a, A152166, A152166.P11103362206813854241.a]

end A081337

/-!
# A081338: a(n) = (9^n + 5^n)/2.

The programs for A081338, the canonical program `A081338.P5479926764631497293` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081338 has offset 0).

The definition of A081338 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(9^n+5^n)/2` (program `A081338.P763418463894251423`, by `A081338.P763418463894251423.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081338.P1704032678997234273

`ogf((1-7x)/(1-14x+45x^2))`
-/

namespace A081338.P1704032678997234273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7] [1, -14, 45] n

end

end A081338.P1704032678997234273

namespace A081338

/-- `ogf((1-7x)/(1-14x+45x^2))` -/
def P1704032678997234273.Spec : Prop :=
  ∀ n, P1704032678997234273.a n = A081338 n

/-- Found by the tactic `generating_function`. -/
theorem P1704032678997234273.correct : P1704032678997234273.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081338, Nat.add_sub_cancel, A081338.P1704032678997234273.a, A081338.P5479926764631497293.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081338

/-! ## A081338.P763418463894251423

`(9^n+5^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081338.P763418463894251423
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 ^ n + 5 ^ n : ℚ) / 2

end

end A081338.P763418463894251423

namespace A081338

/-- `(9^n+5^n)/2` -/
def P763418463894251423.Spec : Prop :=
  ∀ n, P763418463894251423.a n = (A081338 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P763418463894251423.correct : P763418463894251423.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081338, Nat.add_sub_cancel, A081338.P763418463894251423.a, A081338.P5479926764631497293.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081338, Nat.add_sub_cancel, A081338.P763418463894251423.a, A081338.P5479926764631497293.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081338

/-! ## A081338.P5479926764631497293

`14*a(n-1)-45*a(n-2)` with `a(0)=1, a(1)=7`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081338

/-- `14*a(n-1)-45*a(n-2)` -/
def P5479926764631497293.Spec : Prop :=
  ∀ n, P5479926764631497293.a n = A081338 n

theorem P5479926764631497293.correct : P5479926764631497293.Spec := by
  intro n
  simp only [A081338]

end A081338

/-! ## A081338.P7624573273502010965

`A081202(n)+A081188(n)`
-/

namespace A081338.P7624573273502010965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081202 n + A081188 n

end

end A081338.P7624573273502010965

namespace A081338

/-- `A081202(n)+A081188(n)` -/
def P7624573273502010965.Spec : Prop :=
  ∀ n, P7624573273502010965.a n = A081338 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7624573273502010965.correct : P7624573273502010965.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081338] [A081338.P7624573273502010965.a, A081338.P5479926764631497293.a] [A081188, A081188.P13598452653354748795.a, A081202, A081202.P8128029862768796515.a]

end A081338

/-! ## A081338.P17587702501880296967

`A191681(n)+A034478(n)`
-/

namespace A081338.P17587702501880296967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191681 n + A034478 n

end

end A081338.P17587702501880296967

namespace A081338

/-- `A191681(n)+A034478(n)` -/
def P17587702501880296967.Spec : Prop :=
  ∀ n, P17587702501880296967.a n = A081338 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17587702501880296967.correct : P17587702501880296967.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081338] [A081338.P17587702501880296967.a, A081338.P5479926764631497293.a] [A034478, A034478.P14299507060647208907.a, A191681, A191681.P8699073646742784318.a]

end A081338

/-! ## A081338.P2586271134829575120

`A081190(n)-A081200(n)`
-/

namespace A081338.P2586271134829575120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081190 n - A081200 n

end

end A081338.P2586271134829575120

namespace A081338

/-- `A081190(n)-A081200(n)` -/
def P2586271134829575120.Spec : Prop :=
  ∀ n, P2586271134829575120.a n = A081338 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2586271134829575120.correct : P2586271134829575120.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081338] [A081338.P2586271134829575120.a, A081338.P5479926764631497293.a] [A081190, A081190.P453273933665986565.a, A081200, A081200.P10632035818669258062.a]

end A081338

/-! ## A081338.P15105283626061977676

`A034478(n)+record[A076040(n)]`
-/

namespace A081338.P15105283626061977676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034478 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081338.P15105283626061977676

namespace A081338

/-- `A034478(n)+record[A076040(n)]` -/
def P15105283626061977676.Spec : Prop :=
  ∀ n, P15105283626061977676.a n = A081338 n

end A081338

/-! ## A081338.P10239298016091357513

`A034478(n)+A003462(2*n)`
-/

namespace A081338.P10239298016091357513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034478 n + A003462 (2 * n)

end

end A081338.P10239298016091357513

namespace A081338

/-- `A034478(n)+A003462(2*n)` -/
def P10239298016091357513.Spec : Prop :=
  ∀ n, P10239298016091357513.a n = A081338 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10239298016091357513.correct : P10239298016091357513.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081338] [A081338.P10239298016091357513.a, A081338.P5479926764631497293.a] [A003462, A003462.P13985754852886705544.a, A034478, A034478.P14299507060647208907.a]

end A081338

/-! ## A081338.P17356916370938804305

`A076040(2*n)+A034478(n)`
-/

namespace A081338.P17356916370938804305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076040 (2 * n) + A034478 n

end

end A081338.P17356916370938804305

namespace A081338

/-- `A076040(2*n)+A034478(n)` -/
def P17356916370938804305.Spec : Prop :=
  ∀ n, P17356916370938804305.a n = A081338 n

end A081338

/-! ## A081338.P9128615990736659458

`record[A294566(n+1)+A076040(n)]`
-/

namespace A081338.P9128615990736659458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294566 (n + 1) + A076040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081338.P9128615990736659458

namespace A081338

/-- `record[A294566(n+1)+A076040(n)]` -/
def P9128615990736659458.Spec : Prop :=
  ∀ n, P9128615990736659458.a n = A081338 n

end A081338

/-! ## A081338.P4093996607903981405

`A294566(2*n+1)+A003462(2*n)`
-/

namespace A081338.P4093996607903981405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294566 (2 * n + 1) + A003462 (2 * n)

end

end A081338.P4093996607903981405

namespace A081338

/-- `A294566(2*n+1)+A003462(2*n)` -/
def P4093996607903981405.Spec : Prop :=
  ∀ n, P4093996607903981405.a n = A081338 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4093996607903981405.correct : P4093996607903981405.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081338] [A081338.P4093996607903981405.a, A081338.P5479926764631497293.a] [A003462, A003462.P13985754852886705544.a, A294566, A294566.P5326316582338048329.a]

end A081338

/-! ## A081338.P12388454848183686099

`A294566(2*n+1)+A076040(2*n)`
-/

namespace A081338.P12388454848183686099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294566 (2 * n + 1) + A076040 (2 * n)

end

end A081338.P12388454848183686099

namespace A081338

/-- `A294566(2*n+1)+A076040(2*n)` -/
def P12388454848183686099.Spec : Prop :=
  ∀ n, P12388454848183686099.a n = A081338 n

end A081338

/-! ## A081338.P6546546603792023100

`A294566(2*n+1)+A007051(2*n)-1`
-/

namespace A081338.P6546546603792023100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294566 (2 * n + 1) + (A007051 (2 * n) - 1)

end

end A081338.P6546546603792023100

namespace A081338

/-- `A294566(2*n+1)+A007051(2*n)-1` -/
def P6546546603792023100.Spec : Prop :=
  ∀ n, P6546546603792023100.a n = A081338 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6546546603792023100.correct : P6546546603792023100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081338] [A081338.P6546546603792023100.a, A081338.P5479926764631497293.a] [A007051, A007051.P7538091996316338365.a, A294566, A294566.P5326316582338048329.a]

end A081338

/-! ## A081338.P1694273185582567898

`floor(A074519(n)/2)`
-/

namespace A081338.P1694273185582567898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A074519 n : ℚ) / 2⌋

end

end A081338.P1694273185582567898

namespace A081338

/-- `floor(A074519(n)/2)` -/
def P1694273185582567898.Spec : Prop :=
  ∀ n, P1694273185582567898.a n = A081338 n

end A081338

/-! ## A081338.P455407131629621006

`ceil(A155636(n)/2)`
-/

namespace A081338.P455407131629621006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A155636 n : ℚ) / 2⌉

end

end A081338.P455407131629621006

namespace A081338

/-- `ceil(A155636(n)/2)` -/
def P455407131629621006.Spec : Prop :=
  ∀ n, P455407131629621006.a n = A081338 n

end A081338

/-! ## A081338.P5918445612727068911

`∑[(A055275(n)+A005054(n))/2]`
-/

namespace A081338.P5918445612727068911
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055275 n + A005054 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081338.P5918445612727068911

namespace A081338

/-- `∑[(A055275(n)+A005054(n))/2]` -/
def P5918445612727068911.Spec : Prop :=
  ∀ n, P5918445612727068911.a n = (A081338 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5918445612727068911.correct : P5918445612727068911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081338] [A081338.P5918445612727068911.f1, A081338.P5918445612727068911.a, A081338.P5479926764631497293.a] [A005054, A005054.P4823834915544348338.a, A055275, A055275.P11138119028232895077.a]

end A081338

/-! ## A081338.P8495510938390408529

`Δ[(A003463(n)+A002452(n))/2]`
-/

namespace A081338.P8495510938390408529
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003463 n + A002452 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081338.P8495510938390408529

namespace A081338

/-- `Δ[(A003463(n)+A002452(n))/2]` -/
def P8495510938390408529.Spec : Prop :=
  ∀ n, P8495510938390408529.a n = (A081338 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8495510938390408529.correct : P8495510938390408529.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081338] [A081338.P8495510938390408529.f1, A081338.P8495510938390408529.a, A081338.P5479926764631497293.a] [A002452, A002452.P5938841596421156250.a, A003463, A003463.P9179413395597355560.a]

end A081338

/-! ## A081338.P12115112075773372589

`A191681(n)+record[A191705(n+1)]`
-/

namespace A081338.P12115112075773372589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191705 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191681 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081338.P12115112075773372589

namespace A081338

/-- `A191681(n)+record[A191705(n+1)]` -/
def P12115112075773372589.Spec : Prop :=
  ∀ n, P12115112075773372589.a n = A081338 n

end A081338

/-!
# A081339: Numbers n such that sigma(n^2) modulo 4 = 1.

The programs for A081339, the canonical program `A081339.P17060263749649900377` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081339 has offset 1).

The definition of A081339 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9945 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081339.P17060263749649900377

`eq[1, A378999(n+1)]+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A081339

/-- `eq[1, A378999(n+1)]+1` -/
def P17060263749649900377.Spec : Prop :=
  ∀ n, (P17060263749649900377.a n : ℤ) = A081339 (n + 1)

theorem P17060263749649900377.correct : P17060263749649900377.Spec := by
  intro n
  simp only [A081339, Nat.add_sub_cancel]

end A081339

/-! ## A081339.P5836061262329282756

`lt[A378999(1+n), 2]+1`
-/

namespace A081339.P5836061262329282756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378999 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A081339.P5836061262329282756

namespace A081339

/-- `lt[A378999(1+n), 2]+1` -/
def P5836061262329282756.Spec : Prop :=
  ∀ n, (P5836061262329282756.a n : ℤ) = A081339 (n + 1)

end A081339

/-! ## A081339.P15843445383107691352

`eq[1, A081325(n+1)]+1`
-/

namespace A081339.P15843445383107691352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081325 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081339.P15843445383107691352

namespace A081339

/-- `eq[1, A081325(n+1)]+1` -/
def P15843445383107691352.Spec : Prop :=
  ∀ n, (P15843445383107691352.a n : ℤ) = A081339 (n + 1)

end A081339

/-! ## A081339.P3218349587009796627

`lt[A081325(1+n), 2]+1`
-/

namespace A081339.P3218349587009796627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081325 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A081339.P3218349587009796627

namespace A081339

/-- `lt[A081325(1+n), 2]+1` -/
def P3218349587009796627.Spec : Prop :=
  ∀ n, (P3218349587009796627.a n : ℤ) = A081339 (n + 1)

end A081339

/-! ## A081339.P4767860085658148149

`eq[1, A065764(1+n)%4]+1`
-/

namespace A081339.P4767860085658148149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065764 (1 + n)) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081339.P4767860085658148149

namespace A081339

/-- `eq[1, A065764(1+n)%4]+1` -/
def P4767860085658148149.Spec : Prop :=
  ∀ n, (P4767860085658148149.a n : ℤ) = A081339 (n + 1)

end A081339

/-! ## A081339.P2073777587392284185

`lt[2, A102457(n+A063014(n)+2)]`
-/

namespace A081339.P2073777587392284185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102457 ((n : ℤ) + A063014 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A081339.P2073777587392284185

namespace A081339

/-- `lt[2, A102457(n+A063014(n)+2)]` -/
def P2073777587392284185.Spec : Prop :=
  ∀ n, (P2073777587392284185.a n : ℤ) = A081339 (n + 1)

end A081339

/-! ## A081339.P3481417550654167351

`record[(n+1)/A001511(A083025(n+1)+n+1)]`
-/

namespace A081339.P3481417550654167351
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A001511 (A083025 (n + 1) + (n + 1 : ℤ)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081339.P3481417550654167351

namespace A081339

/-- `record[(n+1)/A001511(A083025(n+1)+n+1)]` -/
def P3481417550654167351.Spec : Prop :=
  ∀ n, P3481417550654167351.a n = (A081339 (n + 1) : ℚ)

end A081339

/-! ## A081339.P9960440061111258333

`eq[A010170(n), A010170(A063014(n))]`
-/

namespace A081339.P9960440061111258333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010170 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010170 (A063014 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081339.P9960440061111258333

namespace A081339

/-- `eq[A010170(n), A010170(A063014(n))]` -/
def P9960440061111258333.Spec : Prop :=
  ∀ n, (P9960440061111258333.a n : ℤ) = A081339 (n + 1)

end A081339

/-! ## A081339.P11945593731816427135

`eq[A040048(n), A040048(A063014(n))]`
-/

namespace A081339.P11945593731816427135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040048 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040048 (A063014 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081339.P11945593731816427135

namespace A081339

/-- `eq[A040048(n), A040048(A063014(n))]` -/
def P11945593731816427135.Spec : Prop :=
  ∀ n, (P11945593731816427135.a n : ℤ) = A081339 (n + 1)

end A081339

/-! ## A081339.P17107503659005414984

`eq[A040080(n), A040080(A063014(n))]`
-/

namespace A081339.P17107503659005414984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040080 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040080 (A063014 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081339.P17107503659005414984

namespace A081339

/-- `eq[A040080(n), A040080(A063014(n))]` -/
def P17107503659005414984.Spec : Prop :=
  ∀ n, (P17107503659005414984.a n : ℤ) = A081339 (n + 1)

end A081339

/-! ## A081339.P9368119110602583164

`eq[A040120(n), A040120(A063014(n))]`
-/

namespace A081339.P9368119110602583164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040120 (A063014 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081339.P9368119110602583164

namespace A081339

/-- `eq[A040120(n), A040120(A063014(n))]` -/
def P9368119110602583164.Spec : Prop :=
  ∀ n, (P9368119110602583164.a n : ℤ) = A081339 (n + 1)

end A081339

/-! ## A081339.P3940085925780051240

`eq[A040168(n), A040168(A063014(n))]`
-/

namespace A081339.P3940085925780051240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040168 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040168 (A063014 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081339.P3940085925780051240

namespace A081339

/-- `eq[A040168(n), A040168(A063014(n))]` -/
def P3940085925780051240.Spec : Prop :=
  ∀ n, (P3940085925780051240.a n : ℤ) = A081339 (n + 1)

end A081339

/-! ## A081339.P9272671964544914571

`eq[A038189(A046109(n)), A059841(n)]`
-/

namespace A081339.P9272671964544914571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038189 (A046109 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081339.P9272671964544914571

namespace A081339

/-- `eq[A038189(A046109(n)), A059841(n)]` -/
def P9272671964544914571.Spec : Prop :=
  ∀ n, (P9272671964544914571.a n : ℤ) = A081339 (n + 1)

end A081339

/-! ## A081339.P375512075730326627

`record[A009531(2*n+1)*A209662(n+1)]`
-/

namespace A081339.P375512075730326627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 (2 * n + 1) * A209662 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081339.P375512075730326627

namespace A081339

/-- `record[A009531(2*n+1)*A209662(n+1)]` -/
def P375512075730326627.Spec : Prop :=
  ∀ n, P375512075730326627.a n = A081339 (n + 1)

end A081339

/-! ## A081339.P5222936549254873814

`eq[A009531(2*n+1), A209661(n+1)]+1`
-/

namespace A081339.P5222936549254873814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209661 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A081339.P5222936549254873814

namespace A081339

/-- `eq[A009531(2*n+1), A209661(n+1)]+1` -/
def P5222936549254873814.Spec : Prop :=
  ∀ n, (P5222936549254873814.a n : ℤ) = A081339 (n + 1)

end A081339

/-! ## A081339.P6904685740359695712

`record[(n+1)/A378999(3*(n+1))]`
-/

namespace A081339.P6904685740359695712
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A378999 (3 * (n + 1)) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081339.P6904685740359695712

namespace A081339

/-- `record[(n+1)/A378999(3*(n+1))]` -/
def P6904685740359695712.Spec : Prop :=
  ∀ n, P6904685740359695712.a n = (A081339 (n + 1) : ℚ)

end A081339

/-! ## A081339.P86446579848639619

`A135020(eq[A009531(n), A209661(n+1)])`
-/

namespace A081339.P86446579848639619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209661 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135020 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A081339.P86446579848639619

namespace A081339

/-- `A135020(eq[A009531(n), A209661(n+1)])` -/
def P86446579848639619.Spec : Prop :=
  ∀ n, P86446579848639619.a n = A081339 (n + 1)

end A081339

/-! ## A081339.P14030196155421454443

`eq[1, A065764(a(n-1)*n)%4]` with `a(0)=0, a(1)=1`
-/

namespace A081339.P14030196155421454443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  Int.tmod (A065764 (f2 (n - 1) * (n : ℤ)).toNat) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081339.P14030196155421454443

namespace A081339

/-- `eq[1, A065764(a(n-1)*n)%4]` -/
def P14030196155421454443.Spec : Prop :=
  ∀ n, (P14030196155421454443.a n : ℤ) = A081339 (n + 1)

end A081339

/-! ## A081339.P12468562967428796793

`lt[2, (∑{d}[n², #]+2)%4]`
-/

namespace A081339.P12468562967428796793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f3 n), d + 2) % 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A081339.P12468562967428796793

namespace A081339

/-- `lt[2, (∑{d}[n², #]+2)%4]` -/
def P12468562967428796793.Spec : Prop :=
  ∀ n, (P12468562967428796793.a n : ℤ) = A081339 (n + 1)

end A081339

/-! ## A081339.P12300588822611029717

`lt[1, A065764(15*(n+1))%4]+1`
-/

namespace A081339.P12300588822611029717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065764 (15 * (n + 1))) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A081339.P12300588822611029717

namespace A081339

/-- `lt[1, A065764(15*(n+1))%4]+1` -/
def P12300588822611029717.Spec : Prop :=
  ∀ n, (P12300588822611029717.a n : ℤ) = A081339 (n + 1)

end A081339

/-!
# A081340: a(n) = (5^n+(-1)^n)/2.

The programs for A081340, the canonical program `A081340.P3145252389666776044` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081340 has offset 0).

The definition of A081340 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(5^n+(-1)^n)/2` (program `A081340.P7173295450763150476`, by `A081340.P7173295450763150476.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081340.P522752465372784903

`ogf((1-2x)/(1-4x-5x^2))`
-/

namespace A081340.P522752465372784903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, -4, -5] n

end

end A081340.P522752465372784903

namespace A081340

/-- `ogf((1-2x)/(1-4x-5x^2))` -/
def P522752465372784903.Spec : Prop :=
  ∀ n, P522752465372784903.a n = A081340 n

/-- Found by the tactic `generating_function`. -/
theorem P522752465372784903.correct : P522752465372784903.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081340, Nat.add_sub_cancel, A081340.P522752465372784903.a, A081340.P3145252389666776044.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081340

/-! ## A081340.P7173295450763150476

`(5^n+(-1)^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081340.P7173295450763150476
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 ^ n : ℤ) + (-1) ^ n : ℚ) / 2

end

end A081340.P7173295450763150476

namespace A081340

/-- `(5^n+(-1)^n)/2` -/
def P7173295450763150476.Spec : Prop :=
  ∀ n, P7173295450763150476.a n = (A081340 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7173295450763150476.correct : P7173295450763150476.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081340, Nat.add_sub_cancel, A081340.P7173295450763150476.a, A081340.P3145252389666776044.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081340, Nat.add_sub_cancel, A081340.P7173295450763150476.a, A081340.P3145252389666776044.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081340

/-! ## A081340.P3145252389666776044

`4*a(n-1)+5*a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081340

/-- `4*a(n-1)+5*a(n-2)` -/
def P3145252389666776044.Spec : Prop :=
  ∀ n, (P3145252389666776044.a n : ℤ) = A081340 n

theorem P3145252389666776044.correct : P3145252389666776044.Spec := by
  intro n
  simp only [A081340]

end A081340

/-! ## A081340.P5524304487980999074

`ceil(5^n/2)-n%2`
-/

namespace A081340.P5524304487980999074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(5 ^ n : ℚ) / 2⌉ - ((n % 2 : ℕ) : ℤ)

end

end A081340.P5524304487980999074

namespace A081340

/-- `ceil(5^n/2)-n%2` -/
def P5524304487980999074.Spec : Prop :=
  ∀ n, P5524304487980999074.a n = A081340 n

end A081340

/-! ## A081340.P1054130725398511000

`round((5^n-and(1, n))/2)`
-/

namespace A081340.P1054130725398511000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((5 ^ n : ℤ) - (Nat.land 1 n : ℤ) : ℚ) / 2)

end

end A081340.P1054130725398511000

namespace A081340

/-- `round((5^n-and(1, n))/2)` -/
def P1054130725398511000.Spec : Prop :=
  ∀ n, P1054130725398511000.a n = A081340 n

end A081340

/-! ## A081340.P1021604078075142848

`xor(2, 5*xor(1, a(n-1)))` with `a(0)=1`
-/

namespace A081340.P1021604078075142848
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor 2 (5 * Nat.xor 1 (a (n - 1)))

end

end A081340.P1021604078075142848

namespace A081340

/-- `xor(2, 5*xor(1, a(n-1)))` -/
def P1021604078075142848.Spec : Prop :=
  ∀ n, (P1021604078075142848.a n : ℤ) = A081340 n

end A081340

/-! ## A081340.P14125360447827586687

`xor(2, lcm(5, xor(1, a(n-1))))` with `a(0)=1`
-/

namespace A081340.P14125360447827586687
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor 2 (Nat.lcm 5 (Nat.xor 1 (a (n - 1))))

end

end A081340.P14125360447827586687

namespace A081340

/-- `xor(2, lcm(5, xor(1, a(n-1))))` -/
def P14125360447827586687.Spec : Prop :=
  ∀ n, (P14125360447827586687.a n : ℤ) = A081340 n

end A081340

/-! ## A081340.P16287651448899255018

`ceil(5^n/2)-char[or(1, n)]`
-/

namespace A081340.P16287651448899255018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(5 ^ n : ℚ) / 2⌉ - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A081340.P16287651448899255018

namespace A081340

/-- `ceil(5^n/2)-char[or(1, n)]` -/
def P16287651448899255018.Spec : Prop :=
  ∀ n, P16287651448899255018.a n = A081340 n

end A081340

/-! ## A081340.P14417415351288322529

`3*5^(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A081340.P14417415351288322529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  3 * (5 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - a (n - 1)

end

end A081340.P14417415351288322529

namespace A081340

/-- `3*5^(n-1)-a(n-1)` -/
def P14417415351288322529.Spec : Prop :=
  ∀ n, P14417415351288322529.a n = (A081340 n : ℚ)

end A081340

/-! ## A081340.P9944861673977915309

`∑[A087405(n)/2]`
-/

namespace A081340.P9944861673977915309
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087405 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081340.P9944861673977915309

namespace A081340

/-- `∑[A087405(n)/2]` -/
def P9944861673977915309.Spec : Prop :=
  ∀ n, P9944861673977915309.a n = (A081340 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9944861673977915309.correct : P9944861673977915309.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081340] [A081340.P9944861673977915309.f1, A081340.P9944861673977915309.a, A081340.P3145252389666776044.a] [A087405, A087405.P9994337380030722122.a]

end A081340

/-! ## A081340.P5308509167953618659

`xor(1, A274072(n)/2)`
-/

namespace A081340.P5308509167953618659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (SequenceMachineLib.roundAway ((A274072 n : ℚ) / 2))

end

end A081340.P5308509167953618659

namespace A081340

/-- `xor(1, A274072(n)/2)` -/
def P5308509167953618659.Spec : Prop :=
  ∀ n, P5308509167953618659.a n = A081340 n

end A081340

/-! ## A081340.P17557073915495976906

`A034478(n)-and(1, n)`
-/

namespace A081340.P17557073915495976906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034478 n - (Nat.land 1 n : ℤ)

end

end A081340.P17557073915495976906

namespace A081340

/-- `A034478(n)-and(1, n)` -/
def P17557073915495976906.Spec : Prop :=
  ∀ n, P17557073915495976906.a n = A081340 n

end A081340

/-! ## A081340.P16140689427980809246

`xor(n%2, ∑[A020699(n)])`
-/

namespace A081340.P16140689427980809246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020699 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((n % 2 : ℕ) : ℤ) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081340.P16140689427980809246

namespace A081340

/-- `xor(n%2, ∑[A020699(n)])` -/
def P16140689427980809246.Spec : Prop :=
  ∀ n, P16140689427980809246.a n = A081340 n

end A081340

/-! ## A081340.P17911320371723774813

`∑{#}[n, C(n, #)*A003665(#)]`
-/

namespace A081340.P17911320371723774813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A003665 k

end

end A081340.P17911320371723774813

namespace A081340

/-- `∑{#}[n, C(n, #)*A003665(#)]` -/
def P17911320371723774813.Spec : Prop :=
  ∀ n, P17911320371723774813.a n = A081340 n

end A081340

/-! ## A081340.P10813732462484321882

`A121177(n+1)+and(1, n+1)`
-/

namespace A081340.P10813732462484321882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121177 (n + 1) + (Nat.land 1 (n + 1) : ℤ)

end

end A081340.P10813732462484321882

namespace A081340

/-- `A121177(n+1)+and(1, n+1)` -/
def P10813732462484321882.Spec : Prop :=
  ∀ n, P10813732462484321882.a n = A081340 n

end A081340

/-! ## A081340.P1631462096743383766

`A034478(n)-A000035(n)`
-/

namespace A081340.P1631462096743383766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034478 n - A000035 n

end

end A081340.P1631462096743383766

namespace A081340

/-- `A034478(n)-A000035(n)` -/
def P1631462096743383766.Spec : Prop :=
  ∀ n, P1631462096743383766.a n = A081340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1631462096743383766.correct : P1631462096743383766.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081340] [A081340.P1631462096743383766.a, A081340.P3145252389666776044.a] [A000035, A000035.P2023072528413494694.a, A034478, A034478.P14299507060647208907.a]

end A081340

/-! ## A081340.P12111767540193183108

`Δ[A015531(n)]-A015531(n)`
-/

namespace A081340.P12111767540193183108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015531 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A015531 n

end

end A081340.P12111767540193183108

namespace A081340

/-- `Δ[A015531(n)]-A015531(n)` -/
def P12111767540193183108.Spec : Prop :=
  ∀ n, P12111767540193183108.a n = A081340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12111767540193183108.correct : P12111767540193183108.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081340] [A081340.P12111767540193183108.f1, A081340.P12111767540193183108.a, A081340.P3145252389666776044.a] [A015531, A015531.P2566892976177731208.a]

end A081340

/-! ## A081340.P12552946393366914656

`A054884(n)+A030518(n+1)`
-/

namespace A081340.P12552946393366914656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054884 n + A030518 (n + 1)

end

end A081340.P12552946393366914656

namespace A081340

/-- `A054884(n)+A030518(n+1)` -/
def P12552946393366914656.Spec : Prop :=
  ∀ n, P12552946393366914656.a n = A081340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12552946393366914656.correct : P12552946393366914656.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081340] [A081340.P12552946393366914656.a, A081340.P3145252389666776044.a] [A030518, A030518.P8611436451144926389.a, A054884, A054884.P875001082325446049.a]

end A081340

/-! ## A081340.P8573534656972367690

`A054885(n)+A030517(n+1)`
-/

namespace A081340.P8573534656972367690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054885 n + A030517 (n + 1)

end

end A081340.P8573534656972367690

namespace A081340

/-- `A054885(n)+A030517(n+1)` -/
def P8573534656972367690.Spec : Prop :=
  ∀ n, P8573534656972367690.a n = A081340 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8573534656972367690.correct : P8573534656972367690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081340] [A081340.P8573534656972367690.a, A081340.P3145252389666776044.a] [A030517, A030517.P2505461465325391589.a, A054885, A054885.P1724559729007945414.a]

end A081340

/-! ## A081340.P5079850840537134893

`A231103(n+1)+A109500(n)`
-/

namespace A081340.P5079850840537134893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231103 (n + 1) + A109500 n

end

end A081340.P5079850840537134893

namespace A081340

/-- `A231103(n+1)+A109500(n)` -/
def P5079850840537134893.Spec : Prop :=
  ∀ n, P5079850840537134893.a n = A081340 n

end A081340

/-!
# A081341: Expansion of exp(3*x)*cosh(3*x).

The programs for A081341, the canonical program `A081341.P1992776411308600874` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081341 has offset 0).

The definition of A081341 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081341.P9650168878910847445

`ogf((1-3x)/(1-6x))`
-/

namespace A081341.P9650168878910847445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, -6] n

end

end A081341.P9650168878910847445

namespace A081341

/-- `ogf((1-3x)/(1-6x))` -/
def P9650168878910847445.Spec : Prop :=
  ∀ n, P9650168878910847445.a n = A081341 n

end A081341

/-! ## A081341.P878713546836626246

`ceil(1/2*6^n)`
-/

namespace A081341.P878713546836626246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(1 : ℚ) / 2 * (6 ^ n : ℚ)⌉

end

end A081341.P878713546836626246

namespace A081341

/-- `ceil(1/2*6^n)` -/
def P878713546836626246.Spec : Prop :=
  ∀ n, P878713546836626246.a n = A081341 n

end A081341

/-! ## A081341.P16857130630166996566

`∑{#}[n, A055372(C(n+1, 2)+#)*2^#]`
-/

namespace A081341.P16857130630166996566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A055372 (Nat.choose (n + 1) 2 + k) * (2 ^ k : ℤ)

end

end A081341.P16857130630166996566

namespace A081341

/-- `∑{#}[n, A055372(C(n+1, 2)+#)*2^#]` -/
def P16857130630166996566.Spec : Prop :=
  ∀ n, P16857130630166996566.a n = A081341 n

end A081341

/-! ## A081341.P16467858389434425646

`∑{#}[n, A134309(C(n+1, 2)+#)*3^#]`
-/

namespace A081341.P16467858389434425646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A134309 (Nat.choose (n + 1) 2 + k) * (3 ^ k : ℤ)

end

end A081341.P16467858389434425646

namespace A081341

/-- `∑{#}[n, A134309(C(n+1, 2)+#)*3^#]` -/
def P16467858389434425646.Spec : Prop :=
  ∀ n, P16467858389434425646.a n = A081341 n

end A081341

/-! ## A081341.P1992776411308600874

`A000244(n)*A011782(n)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A081341

/-- `A000244(n)*A011782(n)` -/
def P1992776411308600874.Spec : Prop :=
  ∀ n, P1992776411308600874.a n = A081341 n

theorem P1992776411308600874.correct : P1992776411308600874.Spec := by
  intro n
  simp only [A081341]

end A081341

/-! ## A081341.P721099401100700680

`((8*n-4)*a(n-1)-12*(n-2)*a(n-2))/n` with `a(0)=1, a(1)=3`
-/

namespace A081341.P721099401100700680
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  (((8 * n : ℤ) - 4 : ℚ) * a (n - 1) - (12 * ((n : ℤ) - 2) : ℚ) * a (n - 2)) / (n : ℚ)

end

end A081341.P721099401100700680

namespace A081341

/-- `((8*n-4)*a(n-1)-12*(n-2)*a(n-2))/n` -/
def P721099401100700680.Spec : Prop :=
  ∀ n, P721099401100700680.a n = (A081341 n : ℚ)

end A081341

/-! ## A081341.P2900634868085449084

`lcm(2, 6^n)/2`
-/

namespace A081341.P2900634868085449084
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (6 ^ n) : ℚ) / 2

end

end A081341.P2900634868085449084

namespace A081341

/-- `lcm(2, 6^n)/2` -/
def P2900634868085449084.Spec : Prop :=
  ∀ n, P2900634868085449084.a n = (A081341 n : ℚ)

end A081341

/-! ## A081341.P7772528730888571387

`6*a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A081341.P7772528730888571387
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  6 * a (n - 1)

end

end A081341.P7772528730888571387

namespace A081341

/-- `6*a(n-1)` -/
def P7772528730888571387.Spec : Prop :=
  ∀ n, (P7772528730888571387.a n : ℤ) = A081341 n

end A081341

/-! ## A081341.P9524923979808088358

`6^n/gcd(2, 4^n)`
-/

namespace A081341.P9524923979808088358
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 ^ n : ℚ) / (Nat.gcd 2 (4 ^ n) : ℚ)

end

end A081341.P9524923979808088358

namespace A081341

/-- `6^n/gcd(2, 4^n)` -/
def P9524923979808088358.Spec : Prop :=
  ∀ n, P9524923979808088358.a n = (A081341 n : ℚ)

end A081341

/-! ## A081341.P16917584863630622489

`lcm(3^n, ceil(2^(n-1)))`
-/

namespace A081341.P16917584863630622489
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (3 ^ n : ℤ) ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A081341.P16917584863630622489

namespace A081341

/-- `lcm(3^n, ceil(2^(n-1)))` -/
def P16917584863630622489.Spec : Prop :=
  ∀ n, (P16917584863630622489.a n : ℤ) = A081341 n

end A081341

/-! ## A081341.P8593672379020174611

`∑{#}[n, C(n, 2*#)*3^n]`
-/

namespace A081341.P8593672379020174611
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n (2 * k) * 3 ^ n

end

end A081341.P8593672379020174611

namespace A081341

/-- `∑{#}[n, C(n, 2*#)*3^n]` -/
def P8593672379020174611.Spec : Prop :=
  ∀ n, (P8593672379020174611.a n : ℤ) = A081341 n

end A081341

/-! ## A081341.P16628322684827534549

`a(n-1)/(1-5/6)` with `a(0)=1, a(1)=3`
-/

namespace A081341.P16628322684827534549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) / (1 - (5 : ℚ) / 6)

end

end A081341.P16628322684827534549

namespace A081341

/-- `a(n-1)/(1-5/6)` -/
def P16628322684827534549.Spec : Prop :=
  ∀ n, P16628322684827534549.a n = (A081341 n : ℚ)

end A081341

/-! ## A081341.P8284872360384943456

`a(n-1)+lcm(5, a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A081341.P8284872360384943456
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + Nat.lcm 5 (a (n - 1))

end

end A081341.P8284872360384943456

namespace A081341

/-- `a(n-1)+lcm(5, a(n-1))` -/
def P8284872360384943456.Spec : Prop :=
  ∀ n, (P8284872360384943456.a n : ℤ) = A081341 n

end A081341

/-! ## A081341.P12892152342799217814

`floor(A062394(n)/2)`
-/

namespace A081341.P12892152342799217814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A062394 n : ℚ) / 2⌋

end

end A081341.P12892152342799217814

namespace A081341

/-- `floor(A062394(n)/2)` -/
def P12892152342799217814.Spec : Prop :=
  ∀ n, P12892152342799217814.a n = A081341 n

end A081341

/-! ## A081341.P3287486403571784449

`3^n*A011782(n)`
-/

namespace A081341.P3287486403571784449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A011782 n

end

end A081341.P3287486403571784449

namespace A081341

/-- `3^n*A011782(n)` -/
def P3287486403571784449.Spec : Prop :=
  ∀ n, P3287486403571784449.a n = A081341 n

/-- Found by the tactic `unfold_references`. -/
theorem P3287486403571784449.correct : P3287486403571784449.Spec := by
  intro n
  simp only [A081341, Nat.add_sub_cancel, A081341.P3287486403571784449.a, A081341.P1992776411308600874.a, A000244, A000244.P17162167222172810417.a, A011782, A011782.P7461078519819856082.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081341

/-! ## A081341.P17139809290319095550

`Δ[ceil(A003464(n)/2)]`
-/

namespace A081341.P17139809290319095550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A003464 n : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081341.P17139809290319095550

namespace A081341

/-- `Δ[ceil(A003464(n)/2)]` -/
def P17139809290319095550.Spec : Prop :=
  ∀ n, P17139809290319095550.a n = A081341 n

end A081341

/-! ## A081341.P2434526680298352100

`floor(A024062(n)/2)+1`
-/

namespace A081341.P2434526680298352100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A024062 n : ℚ) / 2⌋ + 1

end

end A081341.P2434526680298352100

namespace A081341

/-- `floor(A024062(n)/2)+1` -/
def P2434526680298352100.Spec : Prop :=
  ∀ n, P2434526680298352100.a n = A081341 n

end A081341

/-! ## A081341.P11155552523221123559

`3^n*A166444(n+1)`
-/

namespace A081341.P11155552523221123559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A166444 (n + 1)

end

end A081341.P11155552523221123559

namespace A081341

/-- `3^n*A166444(n+1)` -/
def P11155552523221123559.Spec : Prop :=
  ∀ n, P11155552523221123559.a n = A081341 n

end A081341

/-! ## A081341.P17242322908112993124

`3*A040006(n)^(n-1)`
-/

namespace A081341.P17242322908112993124
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * (A040006 n : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A081341.P17242322908112993124

namespace A081341

/-- `3*A040006(n)^(n-1)` -/
def P17242322908112993124.Spec : Prop :=
  ∀ n, P17242322908112993124.a n = (A081341 n : ℚ)

end A081341

/-! ## A081341.P6050354872916641338

`A026532(A004277(n))`
-/

namespace A081341.P6050354872916641338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026532 (A004277 n).toNat

end

end A081341.P6050354872916641338

namespace A081341

/-- `A026532(A004277(n))` -/
def P6050354872916641338.Spec : Prop :=
  ∀ n, P6050354872916641338.a n = A081341 n

end A081341

/-!
# A081342: a(n) = (8^n + 2^n)/2.

The programs for A081342, the canonical program `A081342.P16740611869168890339` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081342 has offset 0).

The definition of A081342 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(8^n+2^n)/2` (program `A081342.P486373173117511394`, by `A081342.P486373173117511394.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081342.P17338212775553112416

`ogf((1-5x)/(1-10x+16x^2))`
-/

namespace A081342.P17338212775553112416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5] [1, -10, 16] n

end

end A081342.P17338212775553112416

namespace A081342

/-- `ogf((1-5x)/(1-10x+16x^2))` -/
def P17338212775553112416.Spec : Prop :=
  ∀ n, P17338212775553112416.a n = A081342 n

/-- Found by the tactic `generating_function`. -/
theorem P17338212775553112416.correct : P17338212775553112416.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081342, Nat.add_sub_cancel, A081342.P17338212775553112416.a, A081342.P16740611869168890339.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081342

/-! ## A081342.P486373173117511394

`(8^n+2^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081342.P486373173117511394
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 ^ n + 2 ^ n : ℚ) / 2

end

end A081342.P486373173117511394

namespace A081342

/-- `(8^n+2^n)/2` -/
def P486373173117511394.Spec : Prop :=
  ∀ n, P486373173117511394.a n = (A081342 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P486373173117511394.correct : P486373173117511394.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081342, Nat.add_sub_cancel, A081342.P486373173117511394.a, A081342.P16740611869168890339.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081342, Nat.add_sub_cancel, A081342.P486373173117511394.a, A081342.P16740611869168890339.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081342

/-! ## A081342.P16740611869168890339

`10*a(n-1)-16*a(n-2)` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081342

/-- `10*a(n-1)-16*a(n-2)` -/
def P16740611869168890339.Spec : Prop :=
  ∀ n, P16740611869168890339.a n = A081342 n

theorem P16740611869168890339.correct : P16740611869168890339.Spec := by
  intro n
  simp only [A081342]

end A081342

/-! ## A081342.P10453867496828352953

`record[(n%3)^n]+floor(2^(n-1))`
-/

namespace A081342.P10453867496828352953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n % 3) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) + ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

end

end A081342.P10453867496828352953

namespace A081342

/-- `record[(n%3)^n]+floor(2^(n-1))` -/
def P10453867496828352953.Spec : Prop :=
  ∀ n, P10453867496828352953.a n = A081342 n

end A081342

/-! ## A081342.P11330033538919920205

`A083332(comp[2*(n+1)])`
-/

namespace A081342.P11330033538919920205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083332 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A081342.P11330033538919920205

namespace A081342

/-- `A083332(comp[2*(n+1)])` -/
def P11330033538919920205.Spec : Prop :=
  ∀ n, P11330033538919920205.a n = A081342 n

end A081342

/-! ## A081342.P17329890598704632860

`∑{#}[n, C(n, #)*A034494(#)]`
-/

namespace A081342.P17329890598704632860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A034494 k

end

end A081342.P17329890598704632860

namespace A081342

/-- `∑{#}[n, C(n, #)*A034494(#)]` -/
def P17329890598704632860.Spec : Prop :=
  ∀ n, P17329890598704632860.a n = A081342 n

end A081342

/-! ## A081342.P12163865323133573898

`A092811(n)+floor(2^(n-1))`
-/

namespace A081342.P12163865323133573898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092811 n + ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

end

end A081342.P12163865323133573898

namespace A081342

/-- `A092811(n)+floor(2^(n-1))` -/
def P12163865323133573898.Spec : Prop :=
  ∀ n, P12163865323133573898.a n = A081342 n

end A081342

/-! ## A081342.P14636182074921942285

`8*a(n-1)-A003945(n)` with `a(0)=1`
-/

namespace A081342.P14636182074921942285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  8 * a (n - 1) - A003945 n

end

end A081342.P14636182074921942285

namespace A081342

/-- `8*a(n-1)-A003945(n)` -/
def P14636182074921942285.Spec : Prop :=
  ∀ n, P14636182074921942285.a n = A081342 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14636182074921942285.correct : P14636182074921942285.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081342] [A081342.P14636182074921942285.a, A081342.P16740611869168890339.a] [A003945, A003945.P12788170286662564492.a]

end A081342

/-! ## A081342.P9255882413397360715

`8*a(n-1)-A042950(n)` with `a(0)=1`
-/

namespace A081342.P9255882413397360715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  8 * a (n - 1) - A042950 n

end

end A081342.P9255882413397360715

namespace A081342

/-- `8*a(n-1)-A042950(n)` -/
def P9255882413397360715.Spec : Prop :=
  ∀ n, P9255882413397360715.a n = A081342 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9255882413397360715.correct : P9255882413397360715.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081342] [A081342.P9255882413397360715.a, A081342.P16740611869168890339.a] [A042950, A042950.P4347672096873643109.a]

end A081342

/-! ## A081342.P11738054628173282478

`a(n-1)+A103333(n)+a(n-1)` with `a(0)=1`
-/

namespace A081342.P11738054628173282478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A103333 n + a (n - 1))

end

end A081342.P11738054628173282478

namespace A081342

/-- `a(n-1)+A103333(n)+a(n-1)` -/
def P11738054628173282478.Spec : Prop :=
  ∀ n, P11738054628173282478.a n = A081342 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11738054628173282478.correct : P11738054628173282478.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081342] [A081342.P11738054628173282478.a, A081342.P16740611869168890339.a] [A103333, A103333.P5216711948745180549.a]

end A081342

/-! ## A081342.P241688473281286902

`record[A034008(n)*A092896(n)]`
-/

namespace A081342.P241688473281286902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 n * A092896 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081342.P241688473281286902

namespace A081342

/-- `record[A034008(n)*A092896(n)]` -/
def P241688473281286902.Spec : Prop :=
  ∀ n, P241688473281286902.a n = A081342 n

end A081342

/-! ## A081342.P2492483961466677937

`A120689(n)+A016116(2*n)`
-/

namespace A081342.P2492483961466677937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120689 n + A016116 (2 * n)

end

end A081342.P2492483961466677937

namespace A081342

/-- `A120689(n)+A016116(2*n)` -/
def P2492483961466677937.Spec : Prop :=
  ∀ n, P2492483961466677937.a n = A081342 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2492483961466677937.correct : P2492483961466677937.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081342] [A081342.P2492483961466677937.a, A081342.P16740611869168890339.a] [A016116, A016116.P661627231399665482.a, A120689, A120689.P17888441581865915216.a]

end A081342

/-! ## A081342.P8165970938850082554

`A011782(n)*A083318(2*n)`
-/

namespace A081342.P8165970938850082554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n * A083318 (2 * n)

end

end A081342.P8165970938850082554

namespace A081342

/-- `A011782(n)*A083318(2*n)` -/
def P8165970938850082554.Spec : Prop :=
  ∀ n, P8165970938850082554.a n = A081342 n

end A081342

/-! ## A081342.P1561314671806051239

`or(A011782(3*n), A011782(n))`
-/

namespace A081342.P1561314671806051239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A011782 (3 * n)) (A011782 n)

end

end A081342.P1561314671806051239

namespace A081342

/-- `or(A011782(3*n), A011782(n))` -/
def P1561314671806051239.Spec : Prop :=
  ∀ n, P1561314671806051239.a n = A081342 n

end A081342

/-! ## A081342.P13143339109076674571

`record[A055236(n)/2*A055248(n)]`
-/

namespace A081342.P13143339109076674571
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055236 n : ℚ) / 2 * (A055248 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081342.P13143339109076674571

namespace A081342

/-- `record[A055236(n)/2*A055248(n)]` -/
def P13143339109076674571.Spec : Prop :=
  ∀ n, P13143339109076674571.a n = (A081342 n : ℚ)

end A081342

/-! ## A081342.P890310638552848734

`A011782(n)*A127904(2*n+1)`
-/

namespace A081342.P890310638552848734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n * A127904 (2 * n + 1)

end

end A081342.P890310638552848734

namespace A081342

/-- `A011782(n)*A127904(2*n+1)` -/
def P890310638552848734.Spec : Prop :=
  ∀ n, P890310638552848734.a n = A081342 n

end A081342

/-! ## A081342.P3919259091021824584

`(C(A000079(n), 2)+1)*A000051(n)-1`
-/

namespace A081342.P3919259091021824584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A000079 n).toNat 2 + 1 : ℤ) * A000051 n - 1

end

end A081342.P3919259091021824584

namespace A081342

/-- `(C(A000079(n), 2)+1)*A000051(n)-1` -/
def P3919259091021824584.Spec : Prop :=
  ∀ n, P3919259091021824584.a n = A081342 n

end A081342

/-! ## A081342.P3877537661113603644

`A034008(A016777(n))+A011782(n)`
-/

namespace A081342.P3877537661113603644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 (A016777 n).toNat + A011782 n

end

end A081342.P3877537661113603644

namespace A081342

/-- `A034008(A016777(n))+A011782(n)` -/
def P3877537661113603644.Spec : Prop :=
  ∀ n, P3877537661113603644.a n = A081342 n

end A081342

/-! ## A081342.P2758273644035552791

`A131577(A008585(n))+A011782(n)`
-/

namespace A081342.P2758273644035552791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (A008585 n).toNat + A011782 n

end

end A081342.P2758273644035552791

namespace A081342

/-- `A131577(A008585(n))+A011782(n)` -/
def P2758273644035552791.Spec : Prop :=
  ∀ n, P2758273644035552791.a n = A081342 n

end A081342

/-! ## A081342.P13209686903074968489

`A131577(A008486(n))+A131577(n)`
-/

namespace A081342.P13209686903074968489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (A008486 n).toNat + A131577 n

end

end A081342.P13209686903074968489

namespace A081342

/-- `A131577(A008486(n))+A131577(n)` -/
def P13209686903074968489.Spec : Prop :=
  ∀ n, P13209686903074968489.a n = A081342 n

end A081342

/-!
# A081343: a(n) = (10^n + 4^n)/2.

The programs for A081343, the canonical program `A081343.P12692570002375866173` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081343 has offset 0).

The definition of A081343 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(10^n+4^n)/2` (program `A081343.P12954842229642946106`, by `A081343.P12954842229642946106.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A081343.P149956375992592022

`ogf((1-7x)/(1-14x+40x^2))`
-/

namespace A081343.P149956375992592022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7] [1, -14, 40] n

end

end A081343.P149956375992592022

namespace A081343

/-- `ogf((1-7x)/(1-14x+40x^2))` -/
def P149956375992592022.Spec : Prop :=
  ∀ n, P149956375992592022.a n = A081343 n

/-- Found by the tactic `generating_function`. -/
theorem P149956375992592022.correct : P149956375992592022.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081343, Nat.add_sub_cancel, A081343.P149956375992592022.a, A081343.P12692570002375866173.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081343

/-! ## A081343.P12692570002375866173

`14*a(n-1)-40*a(n-2)` with `a(0)=1, a(1)=7`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081343

/-- `14*a(n-1)-40*a(n-2)` -/
def P12692570002375866173.Spec : Prop :=
  ∀ n, P12692570002375866173.a n = A081343 n

theorem P12692570002375866173.correct : P12692570002375866173.Spec := by
  intro n
  simp only [A081343]

end A081343

/-! ## A081343.P12954842229642946106

`(10^n+4^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A081343.P12954842229642946106
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 ^ n + 4 ^ n : ℚ) / 2

end

end A081343.P12954842229642946106

namespace A081343

/-- `(10^n+4^n)/2` -/
def P12954842229642946106.Spec : Prop :=
  ∀ n, P12954842229642946106.a n = (A081343 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12954842229642946106.correct : P12954842229642946106.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081343, Nat.add_sub_cancel, A081343.P12954842229642946106.a, A081343.P12692570002375866173.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081343, Nat.add_sub_cancel, A081343.P12954842229642946106.a, A081343.P12692570002375866173.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081343

/-! ## A081343.P13234930762947074157

`∑{#}[floor(n/2), 9^#*7^(n-2*#)*C(n, 2*#)]`
-/

namespace A081343.P13234930762947074157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (9 ^ k : ℚ) * (7 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ) * (Nat.choose n (2 * k) : ℚ)

end

end A081343.P13234930762947074157

namespace A081343

/-- `∑{#}[floor(n/2), 9^#*7^(n-2*#)*C(n, 2*#)]` -/
def P13234930762947074157.Spec : Prop :=
  ∀ n, P13234930762947074157.a n = (A081343 n : ℚ)

end A081343

/-! ## A081343.P15467813922938560687

`A074600(n)/2*2^n`
-/

namespace A081343.P15467813922938560687
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074600 n : ℚ) / 2 * (2 ^ n : ℚ)

end

end A081343.P15467813922938560687

namespace A081343

/-- `A074600(n)/2*2^n` -/
def P15467813922938560687.Spec : Prop :=
  ∀ n, P15467813922938560687.a n = (A081343 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P15467813922938560687.correct : P15467813922938560687.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081343, Nat.add_sub_cancel, A081343.P15467813922938560687.a, A081343.P12692570002375866173.a, A074600, A074600.P5556424794481818079.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081343, Nat.add_sub_cancel, A081343.P15467813922938560687.a, A081343.P12692570002375866173.a, A074600, A074600.P5556424794481818079.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A081343

/-! ## A081343.P7534274624330729986

`A081337(n)+A081203(n)`
-/

namespace A081343.P7534274624330729986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081337 n + A081203 n

end

end A081343.P7534274624330729986

namespace A081343

/-- `A081337(n)+A081203(n)` -/
def P7534274624330729986.Spec : Prop :=
  ∀ n, P7534274624330729986.a n = A081343 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7534274624330729986.correct : P7534274624330729986.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081343] [A081343.P7534274624330729986.a, A081343.P12692570002375866173.a] [A081203, A081203.P10701753157426835903.a, A081337, A081337.P10664475885898837252.a]

end A081343

/-! ## A081343.P5513927421644325933

`A011557(n)-A248338(n)/2`
-/

namespace A081343.P5513927421644325933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011557 n : ℚ) - (A248338 n : ℚ) / 2

end

end A081343.P5513927421644325933

namespace A081343

/-- `A011557(n)-A248338(n)/2` -/
def P5513927421644325933.Spec : Prop :=
  ∀ n, P5513927421644325933.a n = (A081343 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P5513927421644325933.correct : P5513927421644325933.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081343, Nat.add_sub_cancel, A081343.P5513927421644325933.a, A081343.P12692570002375866173.a, A011557, A011557.P11220211478167790856.a, A248338, A248338.P6443409204069801720.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081343, Nat.add_sub_cancel, A081343.P5513927421644325933.a, A081343.P12692570002375866173.a, A011557, A011557.P11220211478167790856.a, A248338, A248338.P6443409204069801720.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A081343

/-! ## A081343.P687795684901602554

`A000079(n)/2*A074600(n)`
-/

namespace A081343.P687795684901602554
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) / 2 * (A074600 n : ℚ)

end

end A081343.P687795684901602554

namespace A081343

/-- `A000079(n)/2*A074600(n)` -/
def P687795684901602554.Spec : Prop :=
  ∀ n, P687795684901602554.a n = (A081343 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P687795684901602554.correct : P687795684901602554.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081343, Nat.add_sub_cancel, A081343.P687795684901602554.a, A081343.P12692570002375866173.a, A000079, A000079.P10855139691139572931.a, A074600, A074600.P5556424794481818079.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081343, Nat.add_sub_cancel, A081343.P687795684901602554.a, A081343.P12692570002375866173.a, A000079, A000079.P10855139691139572931.a, A074600, A074600.P5556424794481818079.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A081343

/-! ## A081343.P12606462105045186516

`A000079(n)²+A248338(n)/2`
-/

namespace A081343.P12606462105045186516
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n ^ 2 : ℚ) + (A248338 n : ℚ) / 2

end

end A081343.P12606462105045186516

namespace A081343

/-- `A000079(n)²+A248338(n)/2` -/
def P12606462105045186516.Spec : Prop :=
  ∀ n, P12606462105045186516.a n = (A081343 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P12606462105045186516.correct : P12606462105045186516.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081343, Nat.add_sub_cancel, A081343.P12606462105045186516.a, A081343.P12692570002375866173.a, A000079, A000079.P10855139691139572931.a, A248338, A248338.P6443409204069801720.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A081343, Nat.add_sub_cancel, A081343.P12606462105045186516.a, A081343.P12692570002375866173.a, A000079, A000079.P10855139691139572931.a, A248338, A248338.P6443409204069801720.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A081343

/-! ## A081343.P9750639955797603068

`(A135159(n)+A074527(n))*2^(n-2)`
-/

namespace A081343.P9750639955797603068
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135159 n + A074527 n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

end

end A081343.P9750639955797603068

namespace A081343

/-- `(A135159(n)+A074527(n))*2^(n-2)` -/
def P9750639955797603068.Spec : Prop :=
  ∀ n, P9750639955797603068.a n = (A081343 n : ℚ)

end A081343

/-! ## A081343.P16079969524398410008

`A081203(n)+A000079(n)*A007582(n)`
-/

namespace A081343.P16079969524398410008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081203 n + A000079 n * A007582 n

end

end A081343.P16079969524398410008

namespace A081343

/-- `A081203(n)+A000079(n)*A007582(n)` -/
def P16079969524398410008.Spec : Prop :=
  ∀ n, P16079969524398410008.a n = A081343 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16079969524398410008.correct : P16079969524398410008.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081343] [A081343.P16079969524398410008.a, A081343.P12692570002375866173.a] [A000079, A000079.P10855139691139572931.a, A007582, A007582.P14418958717774849752.a, A081203, A081203.P10701753157426835903.a]

end A081343

/-! ## A081343.P4516037069486897040

`(A083318(n)+A024049(n))*A011782(n)`
-/

namespace A081343.P4516037069486897040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A083318 n + A024049 n) * A011782 n

end

end A081343.P4516037069486897040

namespace A081343

/-- `(A083318(n)+A024049(n))*A011782(n)` -/
def P4516037069486897040.Spec : Prop :=
  ∀ n, P4516037069486897040.a n = A081343 n

end A081343

/-! ## A081343.P17401073571778027781

`ceil(A155621(n)/2)`
-/

namespace A081343.P17401073571778027781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A155621 n : ℚ) / 2⌉

end

end A081343.P17401073571778027781

namespace A081343

/-- `ceil(A155621(n)/2)` -/
def P17401073571778027781.Spec : Prop :=
  ∀ n, P17401073571778027781.a n = A081343 n

end A081343

/-!
# A081344: Natural numbers in square maze arrangement, read by antidiagonals.

The programs for A081344, there is no canonical definition to state claims against.
-/

/-! ## A081344.P5588986344096743062

`A220516(n)+1`
-/

namespace A081344.P5588986344096743062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220516 n + 1

end

end A081344.P5588986344096743062

/-! ## A081344.P3126342596468288933

`A060736(A188568(n+1))`
-/

namespace A081344.P3126342596468288933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060736 (A188568 (n + 1)).toNat

end

end A081344.P3126342596468288933

/-! ## A081344.P2272505913744464695

`A220508(A188568(1+n)-1)+1`
-/

namespace A081344.P2272505913744464695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220508 (A188568 (1 + n) - 1).toNat + 1

end

end A081344.P2272505913744464695

/-! ## A081344.P5503821103335438107

`A060734(A188568((1+row(n))²-n))`
-/

namespace A081344.P5503821103335438107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060734 (A188568 ((1 + SequenceMachineLib.triRow n) ^ 2 - n)).toNat

end

end A081344.P5503821103335438107

/-! ## A081344.P17387510828968725108

`fo[A194280(n+1)-1]+1`
-/

namespace A081344.P17387510828968725108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194280 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A081344.P17387510828968725108

/-! ## A081344.P3198380411152521846

`A219159(A194280(A219159(n+1)))`
-/

namespace A081344.P3198380411152521846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219159 (A194280 (A219159 (n + 1)).toNat).toNat

end

end A081344.P3198380411152521846

/-! ## A081344.P8240694401383699738

`A213928(A194280(A213928(n+1)))`
-/

namespace A081344.P8240694401383699738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213928 (A194280 (A213928 (n + 1)).toNat).toNat

end

end A081344.P8240694401383699738

/-! ## A081344.P10583229091319450617

`A029579(2*A220516(n))`
-/

namespace A081344.P10583229091319450617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 (2 * A220516 n).toNat

end

end A081344.P10583229091319450617

/-!
# A081345: First row in maze arrangement of natural numbers A081344.

The programs for A081345, the canonical program `A081345.P5734202957701632400` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081345 has offset 0).

The definition of A081345 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081345.P5348182467839470106

`ogf((1+3x-x^2+5x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A081345.P5348182467839470106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -1, 5] [1, -1, -2, 2, 1, -1] n

end

end A081345.P5348182467839470106

namespace A081345

/-- `ogf((1+3x-x^2+5x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P5348182467839470106.Spec : Prop :=
  ∀ n, P5348182467839470106.a n = A081345 n

/-- Found by the tactic `generating_function`. -/
theorem P5348182467839470106.correct : P5348182467839470106.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081345, Nat.add_sub_cancel, A081345.P5348182467839470106.a, A081345.P5734202957701632400.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081345

/-! ## A081345.P5734202957701632400

`n²+n+1-n*(-1)^n`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081345

/-- `n²+n+1-n*(-1)^n` -/
def P5734202957701632400.Spec : Prop :=
  ∀ n, P5734202957701632400.a n = A081345 n

theorem P5734202957701632400.correct : P5734202957701632400.Spec := by
  intro n
  simp only [A081345]

end A081345

/-! ## A081345.P5621333810623789583

`1+xor(1, 1+n)*n`
-/

namespace A081345.P5621333810623789583
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.xor 1 (1 + n) * n

end

end A081345.P5621333810623789583

namespace A081345

/-- `1+xor(1, 1+n)*n` -/
def P5621333810623789583.Spec : Prop :=
  ∀ n, (P5621333810623789583.a n : ℤ) = A081345 n

end A081345

/-! ## A081345.P16246131613899849779

`ratio[or(1, n)]*n²+1`
-/

namespace A081345.P16246131613899849779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (n ^ 2 : ℚ) + 1

end

end A081345.P16246131613899849779

namespace A081345

/-- `ratio[or(1, n)]*n²+1` -/
def P16246131613899849779.Spec : Prop :=
  ∀ n, P16246131613899849779.a n = (A081345 n : ℚ)

end A081345

/-! ## A081345.P13962501913036365840

`(n-1)²+2*lcm(2, n)`
-/

namespace A081345.P13962501913036365840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2 + (2 * Nat.lcm 2 n : ℤ)

end

end A081345.P13962501913036365840

namespace A081345

/-- `(n-1)²+2*lcm(2, n)` -/
def P13962501913036365840.Spec : Prop :=
  ∀ n, P13962501913036365840.a n = A081345 n

end A081345

/-! ## A081345.P16969245538498679071

`∑[(4*n-1)^(n%2)]`
-/

namespace A081345.P16969245538498679071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((4 * n : ℤ) - 1) ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081345.P16969245538498679071

namespace A081345

/-- `∑[(4*n-1)^(n%2)]` -/
def P16969245538498679071.Spec : Prop :=
  ∀ n, P16969245538498679071.a n = A081345 n

end A081345

/-! ## A081345.P7078243295934105132

`n*(2*and(1, n)+n)+1`
-/

namespace A081345.P7078243295934105132
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * Nat.land 1 n + n) + 1

end

end A081345.P7078243295934105132

namespace A081345

/-- `n*(2*and(1, n)+n)+1` -/
def P7078243295934105132.Spec : Prop :=
  ∀ n, (P7078243295934105132.a n : ℤ) = A081345 n

end A081345

/-! ## A081345.P2379731103750579959

`∑[gcd(1-4*n, (n+1)%2)]`
-/

namespace A081345.P2379731103750579959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 - (4 * n : ℤ)) (((n + 1) % 2 : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081345.P2379731103750579959

namespace A081345

/-- `∑[gcd(1-4*n, (n+1)%2)]` -/
def P2379731103750579959.Spec : Prop :=
  ∀ n, (P2379731103750579959.a n : ℤ) = A081345 n

end A081345

/-! ## A081345.P17280003835862739823

`or((and(1, n)+n)², and(1, n+1))`
-/

namespace A081345.P17280003835862739823
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor ((Nat.land 1 n + n) ^ 2) (Nat.land 1 (n + 1))

end

end A081345.P17280003835862739823

namespace A081345

/-- `or((and(1, n)+n)², and(1, n+1))` -/
def P17280003835862739823.Spec : Prop :=
  ∀ n, (P17280003835862739823.a n : ℤ) = A081345 n

end A081345

/-! ## A081345.P3401851303588060683

`n*∑[2-a(n-1)]+1` with `a(0)=0, a(1)=3`
-/

namespace A081345.P3401851303588060683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  2 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A081345.P3401851303588060683

namespace A081345

/-- `n*∑[2-a(n-1)]+1` -/
def P3401851303588060683.Spec : Prop :=
  ∀ n, P3401851303588060683.a n = A081345 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3401851303588060683.correct : P3401851303588060683.Spec := by
  sequence_tactic Tactics.offset_window_closers [A081345] [A081345.P3401851303588060683.f1, A081345.P3401851303588060683.a, A081345.P5734202957701632400.a] []

end A081345

/-! ## A081345.P3408830925275460512

`∑[a(n-2)+8%a(n-2)²]` with `a(0)=1, a(1)=3`
-/

namespace A081345.P3408830925275460512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 2) + 8 % f1 (n - 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081345.P3408830925275460512

namespace A081345

/-- `∑[a(n-2)+8%a(n-2)²]` -/
def P3408830925275460512.Spec : Prop :=
  ∀ n, (P3408830925275460512.a n : ℤ) = A081345 n

end A081345

/-! ## A081345.P12982608806574636880

`∑[2*A266303(n)-1]`
-/

namespace A081345.P12982608806574636880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A266303 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081345.P12982608806574636880

namespace A081345

/-- `∑[2*A266303(n)-1]` -/
def P12982608806574636880.Spec : Prop :=
  ∀ n, P12982608806574636880.a n = A081345 n

end A081345

/-! ## A081345.P12091784447954258613

`A128091(n+1)/A081346(n)`
-/

namespace A081345.P12091784447954258613
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128091 (n + 1) : ℚ) / (A081346 n : ℚ)

end

end A081345.P12091784447954258613

namespace A081345

/-- `A128091(n+1)/A081346(n)` -/
def P12091784447954258613.Spec : Prop :=
  ∀ n, P12091784447954258613.a n = (A081345 n : ℚ)

end A081345

/-! ## A081345.P12522325120700266296

`A005915(n)%A200455(n+1)`
-/

namespace A081345.P12522325120700266296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005915 n) (A200455 (n + 1))

end

end A081345.P12522325120700266296

namespace A081345

/-- `A005915(n)%A200455(n+1)` -/
def P12522325120700266296.Spec : Prop :=
  ∀ n, P12522325120700266296.a n = A081345 n

end A081345

/-! ## A081345.P10658006907599591310

`A357042(n+1)%A245996(n+1)`
-/

namespace A081345.P10658006907599591310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A357042 (n + 1)) (A245996 (n + 1))

end

end A081345.P10658006907599591310

namespace A081345

/-- `A357042(n+1)%A245996(n+1)` -/
def P10658006907599591310.Spec : Prop :=
  ∀ n, P10658006907599591310.a n = A081345 n

end A081345

/-! ## A081345.P13941627392212950259

`∑[gcd(A047470(n+1), A047471(n+1))]`
-/

namespace A081345.P13941627392212950259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A047470 (n + 1)) (A047471 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081345.P13941627392212950259

namespace A081345

/-- `∑[gcd(A047470(n+1), A047471(n+1))]` -/
def P13941627392212950259.Spec : Prop :=
  ∀ n, (P13941627392212950259.a n : ℤ) = A081345 n

end A081345

/-! ## A081345.P485527535904969434

`record[A057078(n)+A131380(n)²]`
-/

namespace A081345.P485527535904969434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057078 n + A131380 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081345.P485527535904969434

namespace A081345

/-- `record[A057078(n)+A131380(n)²]` -/
def P485527535904969434.Spec : Prop :=
  ∀ n, P485527535904969434.a n = A081345 n

end A081345

/-! ## A081345.P12302770892151029842

`A363268(A042964(n+1))`
-/

namespace A081345.P12302770892151029842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363268 (A042964 (n + 1)).toNat

end

end A081345.P12302770892151029842

namespace A081345

/-- `A363268(A042964(n+1))` -/
def P12302770892151029842.Spec : Prop :=
  ∀ n, P12302770892151029842.a n = A081345 n

end A081345

/-! ## A081345.P3844854408239434571

`A137224(A042948(n+1))`
-/

namespace A081345.P3844854408239434571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137224 (A042948 (n + 1)).toNat

end

end A081345.P3844854408239434571

namespace A081345

/-- `A137224(A042948(n+1))` -/
def P3844854408239434571.Spec : Prop :=
  ∀ n, P3844854408239434571.a n = A081345 n

end A081345

/-! ## A081345.P14126136544946513733

`eq[A217586(n+1), A262678(n)]`
-/

namespace A081345.P14126136544946513733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217586 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262678 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081345.P14126136544946513733

namespace A081345

/-- `eq[A217586(n+1), A262678(n)]` -/
def P14126136544946513733.Spec : Prop :=
  ∀ n, (P14126136544946513733.a n : ℤ) = A081345 n

end A081345

/-!
# A081346: First column in maze arrangement of natural numbers A081344.

The programs for A081346, the canonical program `A081346.P12676872757587478313` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081346 has offset 0).

The definition of A081346 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081346.P12676872757587478313

`n²+n+1+n*(-1)^n`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081346

/-- `n²+n+1+n*(-1)^n` -/
def P12676872757587478313.Spec : Prop :=
  ∀ n, P12676872757587478313.a n = A081346 n

theorem P12676872757587478313.correct : P12676872757587478313.Spec := by
  intro n
  simp only [A081346]

end A081346

/-! ## A081346.P7394286961740399982

`ogf((1+x+5x^2-x^3+2x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A081346.P7394286961740399982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 5, -1, 2] [1, -1, -2, 2, 1, -1] n

end

end A081346.P7394286961740399982

namespace A081346

/-- `ogf((1+x+5x^2-x^3+2x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P7394286961740399982.Spec : Prop :=
  ∀ n, P7394286961740399982.a n = A081346 n

/-- Found by the tactic `generating_function`. -/
theorem P7394286961740399982.correct : P7394286961740399982.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081346, Nat.add_sub_cancel, A081346.P7394286961740399982.a, A081346.P12676872757587478313.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081346

/-! ## A081346.P14522688690356600059

`1-n*xor(n, -2)`
-/

namespace A081346.P14522688690356600059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ) * Int.xor (n : ℤ) (-2)

end

end A081346.P14522688690356600059

namespace A081346

/-- `1-n*xor(n, -2)` -/
def P14522688690356600059.Spec : Prop :=
  ∀ n, P14522688690356600059.a n = A081346 n

end A081346

/-! ## A081346.P9103206213779580967

`n%2+or(1, n)²`
-/

namespace A081346.P9103206213779580967
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2 + Nat.lor 1 n ^ 2

end

end A081346.P9103206213779580967

namespace A081346

/-- `n%2+or(1, n)²` -/
def P9103206213779580967.Spec : Prop :=
  ∀ n, (P9103206213779580967.a n : ℤ) = A081346 n

end A081346

/-! ## A081346.P7898039910046456884

`and(1, n)+or(1, n)²`
-/

namespace A081346.P7898039910046456884
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n + Nat.lor 1 n ^ 2

end

end A081346.P7898039910046456884

namespace A081346

/-- `and(1, n)+or(1, n)²` -/
def P7898039910046456884.Spec : Prop :=
  ∀ n, (P7898039910046456884.a n : ℤ) = A081346 n

end A081346

/-! ## A081346.P11358755624190164571

`n*xor(1, n)+n+1`
-/

namespace A081346.P11358755624190164571
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.xor 1 n + (n + 1)

end

end A081346.P11358755624190164571

namespace A081346

/-- `n*xor(1, n)+n+1` -/
def P11358755624190164571.Spec : Prop :=
  ∀ n, (P11358755624190164571.a n : ℤ) = A081346 n

end A081346

/-! ## A081346.P14807106267488430302

`lcm(n, xor(1, n))+n+1`
-/

namespace A081346.P14807106267488430302
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (Nat.xor 1 n) + (n + 1)

end

end A081346.P14807106267488430302

namespace A081346

/-- `lcm(n, xor(1, n))+n+1` -/
def P14807106267488430302.Spec : Prop :=
  ∀ n, (P14807106267488430302.a n : ℤ) = A081346 n

end A081346

/-! ## A081346.P1277543713939821583

`(n+2)²-(lcm(4, 2*n)+3)`
-/

namespace A081346.P1277543713939821583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 2 : ℤ) - (Nat.lcm 4 (2 * n) + 3 : ℤ)

end

end A081346.P1277543713939821583

namespace A081346

/-- `(n+2)²-(lcm(4, 2*n)+3)` -/
def P1277543713939821583.Spec : Prop :=
  ∀ n, P1277543713939821583.a n = A081346 n

end A081346

/-! ## A081346.P3798677164017670310

`or(3, 2*n²)-a(n-1)` with `a(0)=1`
-/

namespace A081346.P3798677164017670310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.lor 3 (2 * n ^ 2) : ℤ) - a (n - 1)

end

end A081346.P3798677164017670310

namespace A081346

/-- `or(3, 2*n²)-a(n-1)` -/
def P3798677164017670310.Spec : Prop :=
  ∀ n, P3798677164017670310.a n = A081346 n

end A081346

/-! ## A081346.P17833732930564483308

`(n-1)²+2*n*gcd(2, n)`
-/

namespace A081346.P17833732930564483308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2 + (2 * n * Nat.gcd 2 n : ℤ)

end

end A081346.P17833732930564483308

namespace A081346

/-- `(n-1)²+2*n*gcd(2, n)` -/
def P17833732930564483308.Spec : Prop :=
  ∀ n, P17833732930564483308.a n = A081346 n

end A081346

/-! ## A081346.P5443917412214564815

`(n+1)²-2*n*and(1, n)`
-/

namespace A081346.P5443917412214564815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - (2 * n * Nat.land 1 n : ℤ)

end

end A081346.P5443917412214564815

namespace A081346

/-- `(n+1)²-2*n*and(1, n)` -/
def P5443917412214564815.Spec : Prop :=
  ∀ n, P5443917412214564815.a n = A081346 n

end A081346

/-! ## A081346.P12455833145066076694

`gcd(2*n+1, and(1, n))+n²`
-/

namespace A081346.P12455833145066076694
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 * n + 1) (Nat.land 1 n) + n ^ 2

end

end A081346.P12455833145066076694

namespace A081346

/-- `gcd(2*n+1, and(1, n))+n²` -/
def P12455833145066076694.Spec : Prop :=
  ∀ n, (P12455833145066076694.a n : ℤ) = A081346 n

end A081346

/-! ## A081346.P5144828558526093500

`n*(n+2-2*and(1, n))+1`
-/

namespace A081346.P5144828558526093500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n + 2 : ℤ) - (2 * Nat.land 1 n : ℤ)) + 1

end

end A081346.P5144828558526093500

namespace A081346

/-- `n*(n+2-2*and(1, n))+1` -/
def P5144828558526093500.Spec : Prop :=
  ∀ n, P5144828558526093500.a n = A081346 n

end A081346

/-! ## A081346.P9338728213476729899

`∪[(2*n+1)²+1, (2*n+1)²]`
-/

namespace A081346.P9338728213476729899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) ^ 2 + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = x) n

end

end A081346.P9338728213476729899

namespace A081346

/-- `∪[(2*n+1)²+1, (2*n+1)²]` -/
def P9338728213476729899.Spec : Prop :=
  ∀ n, (P9338728213476729899.a n : ℤ) = A081346 n

end A081346

/-! ## A081346.P18158605521715205247

`n*floor(n*n²/a(n-1))+1` with `a(0)=1`
-/

namespace A081346.P18158605521715205247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * ⌊(n * n ^ 2 : ℚ) / (a (n - 1) : ℚ)⌋ + 1

end

end A081346.P18158605521715205247

namespace A081346

/-- `n*floor(n*n²/a(n-1))+1` -/
def P18158605521715205247.Spec : Prop :=
  ∀ n, P18158605521715205247.a n = A081346 n

end A081346

/-! ## A081346.P14481189995059284379

`a(n-2)-4*(a(n-1)%2-n)` with `a(0)=1, a(1)=2`
-/

namespace A081346.P14481189995059284379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) - 4 * (Int.tmod (a (n - 1)) 2 - (n : ℤ))

end

end A081346.P14481189995059284379

namespace A081346

/-- `a(n-2)-4*(a(n-1)%2-n)` -/
def P14481189995059284379.Spec : Prop :=
  ∀ n, P14481189995059284379.a n = A081346 n

end A081346

/-! ## A081346.P8259774754063865836

`xor(1, A266073(n)+n²)`
-/

namespace A081346.P8259774754063865836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A266073 n + (n ^ 2 : ℤ))

end

end A081346.P8259774754063865836

namespace A081346

/-- `xor(1, A266073(n)+n²)` -/
def P8259774754063865836.Spec : Prop :=
  ∀ n, P8259774754063865836.a n = A081346 n

end A081346

/-! ## A081346.P12011766276008274416

`∑[A153285(n+1)-2*n]`
-/

namespace A081346.P12011766276008274416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153285 (n + 1) - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081346.P12011766276008274416

namespace A081346

/-- `∑[A153285(n+1)-2*n]` -/
def P12011766276008274416.Spec : Prop :=
  ∀ n, P12011766276008274416.a n = A081346 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12011766276008274416.correct : P12011766276008274416.Spec := by
  sequence_tactic Tactics.window7_closers_references [A081346] [A081346.P12011766276008274416.f1, A081346.P12011766276008274416.a, A081346.P12676872757587478313.a] [A153285, A153285.P560981335851240329.a]

end A081346

/-! ## A081346.P16823653459713629339

`A058920(n)%A245764(n)`
-/

namespace A081346.P16823653459713629339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A058920 n) (A245764 n)

end

end A081346.P16823653459713629339

namespace A081346

/-- `A058920(n)%A245764(n)` -/
def P16823653459713629339.Spec : Prop :=
  ∀ n, P16823653459713629339.a n = A081346 n

end A081346

/-! ## A081346.P3019499769366850036

`A128091(n+1)/A081345(n)`
-/

namespace A081346.P3019499769366850036
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128091 (n + 1) : ℚ) / (A081345 n : ℚ)

end

end A081346.P3019499769366850036

namespace A081346

/-- `A128091(n+1)/A081345(n)` -/
def P3019499769366850036.Spec : Prop :=
  ∀ n, P3019499769366850036.a n = (A081346 n : ℚ)

end A081346

/-!
# A081347: First column in maze arrangement of natural numbers.

The programs for A081347, the canonical program `A081347.P4758676685284631723` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081347 has offset 0).

The definition of A081347 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081347.P4758676685284631723

`ogf((1+x-x^2+7x^3)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081347

/-- `ogf((1+x-x^2+7x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P4758676685284631723.Spec : Prop :=
  ∀ n, P4758676685284631723.a n = A081347 n

theorem P4758676685284631723.correct : P4758676685284631723.Spec := by
  intro n
  simp only [A081347]

end A081347

/-! ## A081347.P11821042274039724551

`(1+2*n²+(1-2*n)*(-1)^n)/2`
-/

namespace A081347.P11821042274039724551
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + 2 * n ^ 2 : ℤ) + (1 - (2 * n : ℤ)) * (-1) ^ n : ℚ) / 2

end

end A081347.P11821042274039724551

namespace A081347

/-- `(1+2*n²+(1-2*n)*(-1)^n)/2` -/
def P11821042274039724551.Spec : Prop :=
  ∀ n, P11821042274039724551.a n = (A081347 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11821042274039724551.correct : P11821042274039724551.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081347, Nat.add_sub_cancel, A081347.P11821042274039724551.a, A081347.P4758676685284631723.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A081347

/-! ## A081347.P11924160770130606316

`or(1, -n)²+n`
-/

namespace A081347.P11924160770130606316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (-(n : ℤ)) ^ 2 + (n : ℤ)

end

end A081347.P11924160770130606316

namespace A081347

/-- `or(1, -n)²+n` -/
def P11924160770130606316.Spec : Prop :=
  ∀ n, P11924160770130606316.a n = A081347 n

end A081347

/-! ## A081347.P15798414970644476994

`n+or(1, n-1)²`
-/

namespace A081347.P15798414970644476994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + Int.lor 1 ((n : ℤ) - 1) ^ 2

end

end A081347.P15798414970644476994

namespace A081347

/-- `n+or(1, n-1)²` -/
def P15798414970644476994.Spec : Prop :=
  ∀ n, P15798414970644476994.a n = A081347 n

end A081347

/-! ## A081347.P12817996021217295817

`or(1, -n)^2+n`
-/

namespace A081347.P12817996021217295817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (-(n : ℤ)) ^ 2 + (n : ℤ)

end

end A081347.P12817996021217295817

namespace A081347

/-- `or(1, -n)^2+n` -/
def P12817996021217295817.Spec : Prop :=
  ∀ n, P12817996021217295817.a n = A081347 n

end A081347

/-! ## A081347.P12381213273067285814

`fp[xor(1, n+1)]²+n`
-/

namespace A081347.P12381213273067285814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 ^ 2 + n

end

end A081347.P12381213273067285814

namespace A081347

/-- `fp[xor(1, n+1)]²+n` -/
def P12381213273067285814.Spec : Prop :=
  ∀ n, (P12381213273067285814.a n : ℤ) = A081347 n

end A081347

/-! ## A081347.P4331323963861732290

`(log2(gcd(2, n))-n)²+n`
-/

namespace A081347.P4331323963861732290
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Real.logb 2 (Nat.gcd 2 n : ℝ) - (n : ℝ)) ^ 2 + (n : ℝ)

end

end A081347.P4331323963861732290

namespace A081347

/-- `(log2(gcd(2, n))-n)²+n` -/
def P4331323963861732290.Spec : Prop :=
  ∀ n, P4331323963861732290.a n = (A081347 n : ℝ)

end A081347

/-! ## A081347.P16416038507815713718

`∑[4*n^(n%2)-3]`
-/

namespace A081347.P16416038507815713718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n ^ (n % 2) : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081347.P16416038507815713718

namespace A081347

/-- `∑[4*n^(n%2)-3]` -/
def P16416038507815713718.Spec : Prop :=
  ∀ n, P16416038507815713718.a n = A081347 n

end A081347

/-! ## A081347.P10957865506620978211

`(and(1, n+1)-n)²+n`
-/

namespace A081347.P10957865506620978211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.land 1 (n + 1) : ℤ) - (n : ℤ)) ^ 2 + (n : ℤ)

end

end A081347.P10957865506620978211

namespace A081347

/-- `(and(1, n+1)-n)²+n` -/
def P10957865506620978211.Spec : Prop :=
  ∀ n, P10957865506620978211.a n = A081347 n

end A081347

/-! ## A081347.P14726025550172447966

`Δ[C(n, and(1, n+1))]+n²`
-/

namespace A081347.P14726025550172447966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (Nat.land 1 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (n ^ 2 : ℤ)

end

end A081347.P14726025550172447966

namespace A081347

/-- `Δ[C(n, and(1, n+1))]+n²` -/
def P14726025550172447966.Spec : Prop :=
  ∀ n, P14726025550172447966.a n = A081347 n

end A081347

/-! ## A081347.P12527498496871749747

`∑[4*xor(1, n)%(n+1)+1]`
-/

namespace A081347.P12527498496871749747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (Nat.xor 1 n % (n + 1)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081347.P12527498496871749747

namespace A081347

/-- `∑[4*xor(1, n)%(n+1)+1]` -/
def P12527498496871749747.Spec : Prop :=
  ∀ n, (P12527498496871749747.a n : ℤ) = A081347 n

end A081347

/-! ## A081347.P15581307306557124291

`2*n-(n-or(1, n-1)²)`
-/

namespace A081347.P15581307306557124291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n : ℤ) - Int.lor 1 ((n : ℤ) - 1) ^ 2)

end

end A081347.P15581307306557124291

namespace A081347

/-- `2*n-(n-or(1, n-1)²)` -/
def P15581307306557124291.Spec : Prop :=
  ∀ n, P15581307306557124291.a n = A081347 n

end A081347

/-! ## A081347.P1941553381380411982

`∑[∑[∑[ogf((1+x-x^2+7x^3)/(1+2x+x^2))]]]`
-/

namespace A081347.P1941553381380411982
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, 7] [1, 2, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081347.P1941553381380411982

namespace A081347

/-- `∑[∑[∑[ogf((1+x-x^2+7x^3)/(1+2x+x^2))]]]` -/
def P1941553381380411982.Spec : Prop :=
  ∀ n, P1941553381380411982.a n = A081347 n

end A081347

/-! ## A081347.P12462223208238005414

`∑[2-a(n-1)]²+n` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A081347.P12462223208238005414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n f1 =>
  2 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + (n : ℤ)

end

end A081347.P12462223208238005414

namespace A081347

/-- `∑[2-a(n-1)]²+n` -/
def P12462223208238005414.Spec : Prop :=
  ∀ n, P12462223208238005414.a n = A081347 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12462223208238005414.correct : P12462223208238005414.Spec := by
  sequence_tactic Tactics.keepers_merged [A081347] [A081347.P12462223208238005414.f1, A081347.P12462223208238005414.a, A081347.P4758676685284631723.a] []

end A081347

/-! ## A081347.P901726171327597165

`C(2*n, and(1, n))+n*(n-1)`
-/

namespace A081347.P901726171327597165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) (Nat.land 1 n) : ℤ) + (n : ℤ) * ((n : ℤ) - 1)

end

end A081347.P901726171327597165

namespace A081347

/-- `C(2*n, and(1, n))+n*(n-1)` -/
def P901726171327597165.Spec : Prop :=
  ∀ n, P901726171327597165.a n = A081347 n

end A081347

/-! ## A081347.P1653650158536846192

`gcd(2*n, and(1, n+1))+n*(n-1)`
-/

namespace A081347.P1653650158536846192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd (2 * n) (Nat.land 1 (n + 1)) : ℤ) + (n : ℤ) * ((n : ℤ) - 1)

end

end A081347.P1653650158536846192

namespace A081347

/-- `gcd(2*n, and(1, n+1))+n*(n-1)` -/
def P1653650158536846192.Spec : Prop :=
  ∀ n, P1653650158536846192.a n = A081347 n

end A081347

/-! ## A081347.P17170582934791820560

`fp[2*n+1-a(n-1)]²+n` with `a(0)=0`
-/

namespace A081347.P17170582934791820560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (2 * n + 1 : ℤ) - f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 ^ 2 + n

end

end A081347.P17170582934791820560

namespace A081347

/-- `fp[2*n+1-a(n-1)]²+n` -/
def P17170582934791820560.Spec : Prop :=
  ∀ n, (P17170582934791820560.a n : ℤ) = A081347 n

end A081347

/-! ## A081347.P7682039997630894073

`(gcd(n+2, ∑[2*n])-(n+1))²+n`
-/

namespace A081347.P7682039997630894073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.gcd (n + 2) (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - (n + 1 : ℤ)) ^ 2 + (n : ℤ)

end

end A081347.P7682039997630894073

namespace A081347

/-- `(gcd(n+2, ∑[2*n])-(n+1))²+n` -/
def P7682039997630894073.Spec : Prop :=
  ∀ n, P7682039997630894073.a n = A081347 n

end A081347

/-! ## A081347.P12559043166782728941

`Δ[A141310(n)]+n²`
-/

namespace A081347.P12559043166782728941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n ^ 2 : ℤ)

end

end A081347.P12559043166782728941

namespace A081347

/-- `Δ[A141310(n)]+n²` -/
def P12559043166782728941.Spec : Prop :=
  ∀ n, P12559043166782728941.a n = A081347 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12559043166782728941.correct : P12559043166782728941.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081347, Nat.add_sub_cancel, A081347.P12559043166782728941.f1, A081347.P12559043166782728941.a, A081347.P4758676685284631723.a, A141310, A141310.P2179789103957121271.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, -1, 7] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A081347

/-! ## A081347.P7717706308083597463

`∑[2*A266072(n)-1]`
-/

namespace A081347.P7717706308083597463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A266072 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081347.P7717706308083597463

namespace A081347

/-- `∑[2*A266072(n)-1]` -/
def P7717706308083597463.Spec : Prop :=
  ∀ n, P7717706308083597463.a n = A081347 n

end A081347

/-!
# A081348: First row in maze arrangement of natural numbers.

The programs for A081348, the canonical program `A081348.P4259213140050672444` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081348 has offset 0).

The definition of A081348 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081348.P4259213140050672444

`ogf((1+5x-x^2+3x^3)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081348

/-- `ogf((1+5x-x^2+3x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P4259213140050672444.Spec : Prop :=
  ∀ n, P4259213140050672444.a n = A081348 n

theorem P4259213140050672444.correct : P4259213140050672444.Spec := by
  intro n
  simp only [A081348]

end A081348

/-! ## A081348.P14669095874499940472

`(2*n²+4*n+3-(2*n+1)*(-1)^n)/2`
-/

namespace A081348.P14669095874499940472
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n ^ 2 + 4 * n + 3 : ℤ) - (2 * n + 1 : ℤ) * (-1) ^ n : ℚ) / 2

end

end A081348.P14669095874499940472

namespace A081348

/-- `(2*n²+4*n+3-(2*n+1)*(-1)^n)/2` -/
def P14669095874499940472.Spec : Prop :=
  ∀ n, P14669095874499940472.a n = (A081348 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14669095874499940472.correct : P14669095874499940472.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081348, Nat.add_sub_cancel, A081348.P14669095874499940472.a, A081348.P4259213140050672444.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A081348

/-! ## A081348.P4319939583743105755

`∑[Δ[and(n, -2)²]+1]`
-/

namespace A081348.P4319939583743105755
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-2) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081348.P4319939583743105755

namespace A081348

/-- `∑[Δ[and(n, -2)²]+1]` -/
def P4319939583743105755.Spec : Prop :=
  ∀ n, P4319939583743105755.a n = A081348 n

end A081348

/-! ## A081348.P5458112634593499636

`fp[or(1, n)]²+n+1`
-/

namespace A081348.P5458112634593499636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 ^ 2 + (n + 1)

end

end A081348.P5458112634593499636

namespace A081348

/-- `fp[or(1, n)]²+n+1` -/
def P5458112634593499636.Spec : Prop :=
  ∀ n, (P5458112634593499636.a n : ℤ) = A081348 n

end A081348

/-! ## A081348.P6901498760008904286

`fp[xor(1, n)]²+n+1`
-/

namespace A081348.P6901498760008904286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 ^ 2 + (n + 1)

end

end A081348.P6901498760008904286

namespace A081348

/-- `fp[xor(1, n)]²+n+1` -/
def P6901498760008904286.Spec : Prop :=
  ∀ n, (P6901498760008904286.a n : ℤ) = A081348 n

end A081348

/-! ## A081348.P17062661285622026586

`Δ[or(1, n)*n]+n²`
-/

namespace A081348.P17062661285622026586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (n ^ 2 : ℤ)

end

end A081348.P17062661285622026586

namespace A081348

/-- `Δ[or(1, n)*n]+n²` -/
def P17062661285622026586.Spec : Prop :=
  ∀ n, P17062661285622026586.a n = A081348 n

end A081348

/-! ## A081348.P3924523961538812297

`∑[1+4*n%2*n]`
-/

namespace A081348.P3924523961538812297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 4 * (n % 2) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081348.P3924523961538812297

namespace A081348

/-- `∑[1+4*n%2*n]` -/
def P3924523961538812297.Spec : Prop :=
  ∀ n, (P3924523961538812297.a n : ℤ) = A081348 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3924523961538812297.correct : P3924523961538812297.Spec := by
  sequence_tactic Tactics.keepers_merged [A081348] [A081348.P3924523961538812297.f1, A081348.P3924523961538812297.a, A081348.P4259213140050672444.a] []

end A081348

/-! ## A081348.P2412965756448444629

`(and(1, n)+n)²+1+n`
-/

namespace A081348.P2412965756448444629
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n + n) ^ 2 + 1 + n

end

end A081348.P2412965756448444629

namespace A081348

/-- `(and(1, n)+n)²+1+n` -/
def P2412965756448444629.Spec : Prop :=
  ∀ n, (P2412965756448444629.a n : ℤ) = A081348 n

end A081348

/-! ## A081348.P2960799394920431244

`∑[and((-1)^n, or(5, 4*n))]`
-/

namespace A081348.P2960799394920431244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((-1) ^ n) (Nat.lor 5 (4 * n) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081348.P2960799394920431244

namespace A081348

/-- `∑[and((-1)^n, or(5, 4*n))]` -/
def P2960799394920431244.Spec : Prop :=
  ∀ n, P2960799394920431244.a n = A081348 n

end A081348

/-! ## A081348.P6915293337997341107

`∑[xor(4, a(n-2)+4)]` with `a(0)=1, a(1)=5`
-/

namespace A081348.P6915293337997341107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  Nat.xor 4 (f1 (n - 2) + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081348.P6915293337997341107

namespace A081348

/-- `∑[xor(4, a(n-2)+4)]` -/
def P6915293337997341107.Spec : Prop :=
  ∀ n, (P6915293337997341107.a n : ℤ) = A081348 n

end A081348

/-! ## A081348.P6698662943212434732

`(2-Δ[lcm(2, n)])²+n+1`
-/

namespace A081348.P6698662943212434732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))) ^ 2 + (n + 1 : ℤ)

end

end A081348.P6698662943212434732

namespace A081348

/-- `(2-Δ[lcm(2, n)])²+n+1` -/
def P6698662943212434732.Spec : Prop :=
  ∀ n, P6698662943212434732.a n = A081348 n

end A081348

/-! ## A081348.P13325460268120947193

`(n²%2+n)²+n+1`
-/

namespace A081348.P13325460268120947193
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2 % 2 + n) ^ 2 + (n + 1)

end

end A081348.P13325460268120947193

namespace A081348

/-- `(n²%2+n)²+n+1` -/
def P13325460268120947193.Spec : Prop :=
  ∀ n, (P13325460268120947193.a n : ℤ) = A081348 n

end A081348

/-! ## A081348.P14293730540373399544

`(char[or(1, n)]+n)²+1+n`
-/

namespace A081348.P14293730540373399544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0) + n) ^ 2 + 1 + n

end

end A081348.P14293730540373399544

namespace A081348

/-- `(char[or(1, n)]+n)²+1+n` -/
def P14293730540373399544.Spec : Prop :=
  ∀ n, (P14293730540373399544.a n : ℤ) = A081348 n

end A081348

/-! ## A081348.P12696063193234876555

`(1-or(1, n+1))²+n+1`
-/

namespace A081348.P12696063193234876555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (Nat.lor 1 (n + 1) : ℤ)) ^ 2 + (n + 1 : ℤ)

end

end A081348.P12696063193234876555

namespace A081348

/-- `(1-or(1, n+1))²+n+1` -/
def P12696063193234876555.Spec : Prop :=
  ∀ n, P12696063193234876555.a n = A081348 n

end A081348

/-! ## A081348.P16801116385499542038

`xor(1, or(1, n+1))²+n+1`
-/

namespace A081348.P16801116385499542038
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (Nat.lor 1 (n + 1)) ^ 2 + (n + 1)

end

end A081348.P16801116385499542038

namespace A081348

/-- `xor(1, or(1, n+1))²+n+1` -/
def P16801116385499542038.Spec : Prop :=
  ∀ n, (P16801116385499542038.a n : ℤ) = A081348 n

end A081348

/-! ## A081348.P12229558945597930782

`∑[2*n*2*and(1, n)+1]`
-/

namespace A081348.P12229558945597930782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * (2 * Nat.land 1 n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081348.P12229558945597930782

namespace A081348

/-- `∑[2*n*2*and(1, n)+1]` -/
def P12229558945597930782.Spec : Prop :=
  ∀ n, (P12229558945597930782.a n : ℤ) = A081348 n

end A081348

/-! ## A081348.P16814132797295600252

`∑[n+1]+C(xor(1, n+1), 2)`
-/

namespace A081348.P16814132797295600252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (Nat.xor 1 (n + 1)) 2

end

end A081348.P16814132797295600252

namespace A081348

/-- `∑[n+1]+C(xor(1, n+1), 2)` -/
def P16814132797295600252.Spec : Prop :=
  ∀ n, (P16814132797295600252.a n : ℤ) = A081348 n

end A081348

/-! ## A081348.P15177585001865458812

`(gcd(2, n)-(n+2))²+n+1`
-/

namespace A081348.P15177585001865458812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.gcd 2 n : ℤ) - (n + 2 : ℤ)) ^ 2 + (n + 1 : ℤ)

end

end A081348.P15177585001865458812

namespace A081348

/-- `(gcd(2, n)-(n+2))²+n+1` -/
def P15177585001865458812.Spec : Prop :=
  ∀ n, P15177585001865458812.a n = A081348 n

end A081348

/-! ## A081348.P4521614360282927941

`∑[2-a(n-1)]²+n+1` with `a(0)=0`
-/

namespace A081348.P4521614360282927941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  2 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + (n + 1 : ℤ)

end

end A081348.P4521614360282927941

namespace A081348

/-- `∑[2-a(n-1)]²+n+1` -/
def P4521614360282927941.Spec : Prop :=
  ∀ n, P4521614360282927941.a n = A081348 n

end A081348

/-! ## A081348.P519386358508150711

`∑[4*floor(n/a(n-1))+1]` with `a(0)=1`
-/

namespace A081348.P519386358508150711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  4 * ⌊(n : ℚ) / (f1 (n - 1) : ℚ)⌋ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081348.P519386358508150711

namespace A081348

/-- `∑[4*floor(n/a(n-1))+1]` -/
def P519386358508150711.Spec : Prop :=
  ∀ n, P519386358508150711.a n = A081348 n

end A081348

/-!
# A081350: First column in maze array of natural numbers A081349.

The programs for A081350, the canonical program `A081350.P3872781626231084241` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081350 has offset 0).

The definition of A081350 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081350.P3872781626231084241

`ogf((1+x-x^2-x^3+10x^4-2x^6)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081350

/-- `ogf((1+x-x^2-x^3+10x^4-2x^6)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P3872781626231084241.Spec : Prop :=
  ∀ n, P3872781626231084241.a n = A081350 n

theorem P3872781626231084241.correct : P3872781626231084241.Spec := by
  intro n
  simp only [A081350]

end A081350

/-! ## A081350.P473027575218168536

`abs(abs(1-n)*xor(1, n)-1)+1`
-/

namespace A081350.P473027575218168536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(|1 - (n : ℤ)| * (Nat.xor 1 n : ℤ) - 1)| + 1

end

end A081350.P473027575218168536

namespace A081350

/-- `abs(abs(1-n)*xor(1, n)-1)+1` -/
def P473027575218168536.Spec : Prop :=
  ∀ n, P473027575218168536.a n = A081350 n

end A081350

/-! ## A081350.P451634097567930590

`(n-1)%a(n-1)*xor(1, n)` with `a(0)=1, a(1)=2`
-/

namespace A081350.P451634097567930590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  Int.tmod ((n : ℤ) - 1) (a (n - 1)) * (Nat.xor 1 n : ℤ)

end

end A081350.P451634097567930590

namespace A081350

/-- `(n-1)%a(n-1)*xor(1, n)` -/
def P451634097567930590.Spec : Prop :=
  ∀ n, P451634097567930590.a n = A081350 n

end A081350

/-! ## A081350.P17569628628541544369

`A002378(abs(or(1, 1-n)))+n-1`
-/

namespace A081350.P17569628628541544369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 |Int.lor 1 (1 - (n : ℤ))|.toNat + ((n : ℤ) - 1)

end

end A081350.P17569628628541544369

namespace A081350

/-- `A002378(abs(or(1, 1-n)))+n-1` -/
def P17569628628541544369.Spec : Prop :=
  ∀ n, P17569628628541544369.a n = A081350 n

end A081350

/-! ## A081350.P1030407082442700936

`A165900(A267458(n)+1)+n`
-/

namespace A081350.P1030407082442700936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165900 (A267458 n + 1).toNat + (n : ℤ)

end

end A081350.P1030407082442700936

namespace A081350

/-- `A165900(A267458(n)+1)+n` -/
def P1030407082442700936.Spec : Prop :=
  ∀ n, P1030407082442700936.a n = A081350 n

end A081350

/-! ## A081350.P17904641379760560068

`A028387(A097141(n-n%2))+n`
-/

namespace A081350.P17904641379760560068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028387 (A097141 (n - n % 2)).toNat + (n : ℤ)

end

end A081350.P17904641379760560068

namespace A081350

/-- `A028387(A097141(n-n%2))+n` -/
def P17904641379760560068.Spec : Prop :=
  ∀ n, P17904641379760560068.a n = A081350 n

end A081350

/-! ## A081350.P13772346067007512100

`A131179(n)+abs(1-A131179(n)+n)`
-/

namespace A081350.P13772346067007512100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131179 n + |1 - A131179 n + (n : ℤ)|

end

end A081350.P13772346067007512100

namespace A081350

/-- `A131179(n)+abs(1-A131179(n)+n)` -/
def P13772346067007512100.Spec : Prop :=
  ∀ n, P13772346067007512100.a n = A081350 n

end A081350

/-! ## A081350.P4013301182236439862

`∩[A253181(n+1)-1, A253181(n+1)]`
-/

namespace A081350.P4013301182236439862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253181 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253181 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081350.P4013301182236439862

namespace A081350

/-- `∩[A253181(n+1)-1, A253181(n+1)]` -/
def P4013301182236439862.Spec : Prop :=
  ∀ n, (P4013301182236439862.a n : ℤ) = A081350 n

end A081350

/-! ## A081350.P16939550535018615231

`A253181(eq[1, A253181(n+2)-A253181(n+1)]+1)`
-/

namespace A081350.P16939550535018615231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253181 (n + 2) - A253181 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253181 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A081350.P16939550535018615231

namespace A081350

/-- `A253181(eq[1, A253181(n+2)-A253181(n+1)]+1)` -/
def P16939550535018615231.Spec : Prop :=
  ∀ n, P16939550535018615231.a n = A081350 n

end A081350

/-! ## A081350.P7739281307211934784

`2*A285192(A008805(n)+2)+n+1`
-/

namespace A081350.P7739281307211934784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A285192 (A008805 n + 2).toNat + (n + 1 : ℤ)

end

end A081350.P7739281307211934784

namespace A081350

/-- `2*A285192(A008805(n)+2)+n+1` -/
def P7739281307211934784.Spec : Prop :=
  ∀ n, P7739281307211934784.a n = A081350 n

end A081350

/-! ## A081350.P6648998899426741838

`A267458(A247375(n))+A247375(n)`
-/

namespace A081350.P6648998899426741838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267458 (A247375 n).toNat + A247375 n

end

end A081350.P6648998899426741838

namespace A081350

/-- `A267458(A247375(n))+A247375(n)` -/
def P6648998899426741838.Spec : Prop :=
  ∀ n, P6648998899426741838.a n = A081350 n

end A081350

/-! ## A081350.P12406313056746325437

`A081349(∑[n])`
-/

namespace A081350.P12406313056746325437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081349 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081350.P12406313056746325437

namespace A081350

/-- `A081349(∑[n])` -/
def P12406313056746325437.Spec : Prop :=
  ∀ n, P12406313056746325437.a n = A081350 n

end A081350

/-! ## A081350.P14982295594873210152

`record[xor(1, A025581(n))*A025581(n+1)]`
-/

namespace A081350.P14982295594873210152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A025581 n) * A025581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081350.P14982295594873210152

namespace A081350

/-- `record[xor(1, A025581(n))*A025581(n+1)]` -/
def P14982295594873210152.Spec : Prop :=
  ∀ n, P14982295594873210152.a n = A081350 n

end A081350

/-! ## A081350.P2429919578842737112

`eq[A266659(n), A319290(n)]`
-/

namespace A081350.P2429919578842737112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266659 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319290 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081350.P2429919578842737112

namespace A081350

/-- `eq[A266659(n), A319290(n)]` -/
def P2429919578842737112.Spec : Prop :=
  ∀ n, (P2429919578842737112.a n : ℤ) = A081350 n

end A081350

/-! ## A081350.P11162026011841807658

`eq[A267848(n), A322996(n)]`
-/

namespace A081350.P11162026011841807658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267848 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322996 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081350.P11162026011841807658

namespace A081350

/-- `eq[A267848(n), A322996(n)]` -/
def P11162026011841807658.Spec : Prop :=
  ∀ n, (P11162026011841807658.a n : ℤ) = A081350 n

end A081350

/-! ## A081350.P15649146493481806788

`eq[A130716(n), A319290(n)]`
-/

namespace A081350.P15649146493481806788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130716 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319290 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081350.P15649146493481806788

namespace A081350

/-- `eq[A130716(n), A319290(n)]` -/
def P15649146493481806788.Spec : Prop :=
  ∀ n, (P15649146493481806788.a n : ℤ) = A081350 n

end A081350

/-! ## A081350.P4731499663013559579

`eq[A278105(n+1), A319290(n)]`
-/

namespace A081350.P4731499663013559579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278105 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319290 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081350.P4731499663013559579

namespace A081350

/-- `eq[A278105(n+1), A319290(n)]` -/
def P4731499663013559579.Spec : Prop :=
  ∀ n, (P4731499663013559579.a n : ℤ) = A081350 n

end A081350

/-!
# A081351: First row in square maze array of natural numbers A081349.

The programs for A081351, the canonical program `A081351.P2230129967712014800` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081351 has offset 0).

The definition of A081351 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081351.P2230129967712014800

`(n+1)*(n+2-(-1)^n)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081351

/-- `(n+1)*(n+2-(-1)^n)` -/
def P2230129967712014800.Spec : Prop :=
  ∀ n, P2230129967712014800.a n = A081351 n

theorem P2230129967712014800.correct : P2230129967712014800.Spec := by
  intro n
  simp only [A081351]

end A081351

/-! ## A081351.P4316478262359770513

`ogf((1+7x-x^2+x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A081351.P4316478262359770513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7, -1, 1] [1, -1, -2, 2, 1, -1] n

end

end A081351.P4316478262359770513

namespace A081351

/-- `ogf((1+7x-x^2+x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P4316478262359770513.Spec : Prop :=
  ∀ n, P4316478262359770513.a n = A081351 n

/-- Found by the tactic `generating_function`. -/
theorem P4316478262359770513.correct : P4316478262359770513.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081351, Nat.add_sub_cancel, A081351.P4316478262359770513.a, A081351.P2230129967712014800.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081351

/-! ## A081351.P5675120374259150078

`∑[1+Δ[xor(1, n)*n]]`
-/

namespace A081351.P5675120374259150078
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081351.P5675120374259150078

namespace A081351

/-- `∑[1+Δ[xor(1, n)*n]]` -/
def P5675120374259150078.Spec : Prop :=
  ∀ n, P5675120374259150078.a n = A081351 n

end A081351

/-! ## A081351.P14622184643332747758

`∑[Δ[lcm(xor(1, n), n)]+1]`
-/

namespace A081351.P14622184643332747758
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (Nat.xor 1 n) n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081351.P14622184643332747758

namespace A081351

/-- `∑[Δ[lcm(xor(1, n), n)]+1]` -/
def P14622184643332747758.Spec : Prop :=
  ∀ n, P14622184643332747758.a n = A081351 n

end A081351

/-! ## A081351.P8624826749056179419

`∑[record[xor(3, n)]^(n%2)]`
-/

namespace A081351.P8624826749056179419
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) ^ (n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081351.P8624826749056179419

namespace A081351

/-- `∑[record[xor(3, n)]^(n%2)]` -/
def P8624826749056179419.Spec : Prop :=
  ∀ n, (P8624826749056179419.a n : ℤ) = A081351 n

end A081351

/-! ## A081351.P5082486877224482756

`∑[and((-1)^n, record[xor(3, n)])]`
-/

namespace A081351.P5082486877224482756
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((-1) ^ n) (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081351.P5082486877224482756

namespace A081351

/-- `∑[and((-1)^n, record[xor(3, n)])]` -/
def P5082486877224482756.Spec : Prop :=
  ∀ n, P5082486877224482756.a n = A081351 n

end A081351

/-! ## A081351.P3602170329502371280

`(2-xor(1, -n))*(n+1)`
-/

namespace A081351.P3602170329502371280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - Int.xor 1 (-(n : ℤ))) * (n + 1 : ℤ)

end

end A081351.P3602170329502371280

namespace A081351

/-- `(2-xor(1, -n))*(n+1)` -/
def P3602170329502371280.Spec : Prop :=
  ∀ n, P3602170329502371280.a n = A081351 n

end A081351

/-! ## A081351.P3943325369764099756

`or(1, n+1)²-and(1, n)`
-/

namespace A081351.P3943325369764099756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (n + 1) ^ 2 : ℤ) - (Nat.land 1 n : ℤ)

end

end A081351.P3943325369764099756

namespace A081351

/-- `or(1, n+1)²-and(1, n)` -/
def P3943325369764099756.Spec : Prop :=
  ∀ n, P3943325369764099756.a n = A081351 n

end A081351

/-! ## A081351.P9358225841134815861

`record[-((n-1)*xor(1, -n))]`
-/

namespace A081351.P9358225841134815861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(((n : ℤ) - 1) * Int.xor 1 (-(n : ℤ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081351.P9358225841134815861

namespace A081351

/-- `record[-((n-1)*xor(1, -n))]` -/
def P9358225841134815861.Spec : Prop :=
  ∀ n, P9358225841134815861.a n = A081351 n

end A081351

/-! ## A081351.P2836993215622202399

`(n+1)*(xor(1, n+1)+1)`
-/

namespace A081351.P2836993215622202399
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (Nat.xor 1 (n + 1) + 1)

end

end A081351.P2836993215622202399

namespace A081351

/-- `(n+1)*(xor(1, n+1)+1)` -/
def P2836993215622202399.Spec : Prop :=
  ∀ n, (P2836993215622202399.a n : ℤ) = A081351 n

end A081351

/-! ## A081351.P16132115452359323894

`∑[gcd(4*n+3, (n+1)%2)]`
-/

namespace A081351.P16132115452359323894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (4 * n + 3) ((n + 1) % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081351.P16132115452359323894

namespace A081351

/-- `∑[gcd(4*n+3, (n+1)%2)]` -/
def P16132115452359323894.Spec : Prop :=
  ∀ n, (P16132115452359323894.a n : ℤ) = A081351 n

end A081351

/-! ## A081351.P11652016276949809219

`record[(2*n-xor(1, n))*(n-1)]`
-/

namespace A081351.P11652016276949809219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) - (Nat.xor 1 n : ℤ)) * ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081351.P11652016276949809219

namespace A081351

/-- `record[(2*n-xor(1, n))*(n-1)]` -/
def P11652016276949809219.Spec : Prop :=
  ∀ n, P11652016276949809219.a n = A081351 n

end A081351

/-! ## A081351.P17586189554370513565

`(n+1)*∑[2-a(n-1)]` with `a(0)=1, a(1)=3`
-/

namespace A081351.P17586189554370513565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  2 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081351.P17586189554370513565

namespace A081351

/-- `(n+1)*∑[2-a(n-1)]` -/
def P17586189554370513565.Spec : Prop :=
  ∀ n, P17586189554370513565.a n = A081351 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17586189554370513565.correct : P17586189554370513565.Spec := by
  sequence_tactic Tactics.keepers_merged [A081351] [A081351.P17586189554370513565.f1, A081351.P17586189554370513565.a, A081351.P2230129967712014800.a] []

end A081351

/-! ## A081351.P12857706029493784662

`lcm(n+1, xor(1, n+1))+n+1`
-/

namespace A081351.P12857706029493784662
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 1) (Nat.xor 1 (n + 1)) + (n + 1)

end

end A081351.P12857706029493784662

namespace A081351

/-- `lcm(n+1, xor(1, n+1))+n+1` -/
def P12857706029493784662.Spec : Prop :=
  ∀ n, (P12857706029493784662.a n : ℤ) = A081351 n

end A081351

/-! ## A081351.P5164487380446472325

`∑[(2*n+1)*2*and(1, n)+1]`
-/

namespace A081351.P5164487380446472325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (2 * Nat.land 1 n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081351.P5164487380446472325

namespace A081351

/-- `∑[(2*n+1)*2*and(1, n)+1]` -/
def P5164487380446472325.Spec : Prop :=
  ∀ n, (P5164487380446472325.a n : ℤ) = A081351 n

end A081351

/-! ## A081351.P13618351304400986306

`(n+1)²+(n+1)*2*and(1, n)`
-/

namespace A081351.P13618351304400986306
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 + (n + 1) * (2 * Nat.land 1 n)

end

end A081351.P13618351304400986306

namespace A081351

/-- `(n+1)²+(n+1)*2*and(1, n)` -/
def P13618351304400986306.Spec : Prop :=
  ∀ n, (P13618351304400986306.a n : ℤ) = A081351 n

end A081351

/-! ## A081351.P4506848836804676633

`record[(n-1)*(n+3-2*gcd(2, n))]`
-/

namespace A081351.P4506848836804676633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * ((n + 3 : ℤ) - (2 * Nat.gcd 2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081351.P4506848836804676633

namespace A081351

/-- `record[(n-1)*(n+3-2*gcd(2, n))]` -/
def P4506848836804676633.Spec : Prop :=
  ∀ n, P4506848836804676633.a n = A081351 n

end A081351

/-! ## A081351.P13491690754743998836

`∑[a(n-2)+8%a(n-2)²]` with `a(0)=1, a(1)=7`
-/

namespace A081351.P13491690754743998836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 7] fun n f1 =>
  f1 (n - 2) + 8 % f1 (n - 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081351.P13491690754743998836

namespace A081351

/-- `∑[a(n-2)+8%a(n-2)²]` -/
def P13491690754743998836.Spec : Prop :=
  ∀ n, (P13491690754743998836.a n : ℤ) = A081351 n

end A081351

/-! ## A081351.P15296740874609379017

`(2*and(1, n)+n)*(n+1)+n+1`
-/

namespace A081351.P15296740874609379017
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * Nat.land 1 n + n) * (n + 1) + (n + 1)

end

end A081351.P15296740874609379017

namespace A081351

/-- `(2*and(1, n)+n)*(n+1)+n+1` -/
def P15296740874609379017.Spec : Prop :=
  ∀ n, (P15296740874609379017.a n : ℤ) = A081351 n

end A081351

/-! ## A081351.P11339067354677510495

`(n+1)²*ratio[n+1-a(n-1)]` with `a(0)=1`
-/

namespace A081351.P11339067354677510495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (n + 1 : ℤ) - f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) * ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A081351.P11339067354677510495

namespace A081351

/-- `(n+1)²*ratio[n+1-a(n-1)]` -/
def P11339067354677510495.Spec : Prop :=
  ∀ n, P11339067354677510495.a n = (A081351 n : ℚ)

end A081351

/-!
# A081352: Main diagonal of square maze arrangement of natural numbers A081349.

The programs for A081352, the canonical program `A081352.P4828193286525077916` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081352 has offset 0).

The definition of A081352 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081352.P12685973738178855816

`ogf((1+5x-3x^2+x^3)/(1-2x+2x^3-x^4))`
-/

namespace A081352.P12685973738178855816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -3, 1] [1, -2, 0, 2, -1] n

end

end A081352.P12685973738178855816

namespace A081352

/-- `ogf((1+5x-3x^2+x^3)/(1-2x+2x^3-x^4))` -/
def P12685973738178855816.Spec : Prop :=
  ∀ n, P12685973738178855816.a n = A081352 n

/-- Found by the tactic `generating_function`. -/
theorem P12685973738178855816.correct : P12685973738178855816.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081352, Nat.add_sub_cancel, A081352.P12685973738178855816.a, A081352.P4828193286525077916.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081352

/-! ## A081352.P14190642754610419089

`2*C(n+2, 2)-(-1)^n`
-/

namespace A081352.P14190642754610419089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (n + 2) 2 : ℤ) - (-1) ^ n

end

end A081352.P14190642754610419089

namespace A081352

/-- `2*C(n+2, 2)-(-1)^n` -/
def P14190642754610419089.Spec : Prop :=
  ∀ n, P14190642754610419089.a n = A081352 n

/-- Found by the tactic `unfold_references`. -/
theorem P14190642754610419089.correct : P14190642754610419089.Spec := by
  intro n
  simp only [A081352, Nat.add_sub_cancel, A081352.P14190642754610419089.a, A081352.P4828193286525077916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081352

/-! ## A081352.P4828193286525077916

`(n+1)*(n+2)-(-1)^n`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081352

/-- `(n+1)*(n+2)-(-1)^n` -/
def P4828193286525077916.Spec : Prop :=
  ∀ n, P4828193286525077916.a n = A081352 n

theorem P4828193286525077916.correct : P4828193286525077916.Spec := by
  intro n
  simp only [A081352]

end A081352

/-! ## A081352.P14151531500544286526

`n-xor((1+n)², -2)`
-/

namespace A081352.P14151531500544286526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.xor ((1 + n) ^ 2 : ℤ) (-2)

end

end A081352.P14151531500544286526

namespace A081352

/-- `n-xor((1+n)², -2)` -/
def P14151531500544286526.Spec : Prop :=
  ∀ n, P14151531500544286526.a n = A081352 n

end A081352

/-! ## A081352.P8209980360662265119

`∑[5^(n%2)]+n²`
-/

namespace A081352.P8209980360662265119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ (n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n ^ 2

end

end A081352.P8209980360662265119

namespace A081352

/-- `∑[5^(n%2)]+n²` -/
def P8209980360662265119.Spec : Prop :=
  ∀ n, (P8209980360662265119.a n : ℤ) = A081352 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8209980360662265119.correct : P8209980360662265119.Spec := by
  sequence_tactic Tactics.keepers_merged [A081352] [A081352.P8209980360662265119.f1, A081352.P8209980360662265119.a, A081352.P4828193286525077916.a] []

end A081352

/-! ## A081352.P15488454980438752463

`∑[abs(Δ[xor(1, n²)])]+n`
-/

namespace A081352.P15488454980438752463
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n ^ 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f2 (n + 1) : ℤ) - (f2 n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A081352.P15488454980438752463

namespace A081352

/-- `∑[abs(Δ[xor(1, n²)])]+n` -/
def P15488454980438752463.Spec : Prop :=
  ∀ n, P15488454980438752463.a n = A081352 n

end A081352

/-! ## A081352.P8396132640904256587

`∑[a(n-2)+4]` with `a(0)=1, a(1)=6, a(2)=4`
-/

namespace A081352.P8396132640904256587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 6, 4] fun n f1 =>
  f1 (n - 2) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081352.P8396132640904256587

namespace A081352

/-- `∑[a(n-2)+4]` -/
def P8396132640904256587.Spec : Prop :=
  ∀ n, (P8396132640904256587.a n : ℤ) = A081352 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8396132640904256587.correct : P8396132640904256587.Spec := by
  sequence_tactic Tactics.keepers_merged [A081352] [A081352.P8396132640904256587.f1, A081352.P8396132640904256587.a, A081352.P4828193286525077916.a] []

end A081352

/-! ## A081352.P12753196508473326530

`2*∑[xor(1, n+1)]+1`
-/

namespace A081352.P12753196508473326530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A081352.P12753196508473326530

namespace A081352

/-- `2*∑[xor(1, n+1)]+1` -/
def P12753196508473326530.Spec : Prop :=
  ∀ n, (P12753196508473326530.a n : ℤ) = A081352 n

end A081352

/-! ## A081352.P10531133280459688265

`xor(1, (n+1)²)+n+1`
-/

namespace A081352.P10531133280459688265
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 ((n + 1) ^ 2) + (n + 1)

end

end A081352.P10531133280459688265

namespace A081352

/-- `xor(1, (n+1)²)+n+1` -/
def P10531133280459688265.Spec : Prop :=
  ∀ n, (P10531133280459688265.a n : ℤ) = A081352 n

end A081352

/-! ## A081352.P4549163776388117640

`or(1, or(1, (n+1)²)+n)`
-/

namespace A081352.P4549163776388117640
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (Nat.lor 1 ((n + 1) ^ 2) + n)

end

end A081352.P4549163776388117640

namespace A081352

/-- `or(1, or(1, (n+1)²)+n)` -/
def P4549163776388117640.Spec : Prop :=
  ∀ n, (P4549163776388117640.a n : ℤ) = A081352 n

end A081352

/-! ## A081352.P11081013105016375556

`∑[xor(2, n+2+n)]+1`
-/

namespace A081352.P11081013105016375556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (n + 2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A081352.P11081013105016375556

namespace A081352

/-- `∑[xor(2, n+2+n)]+1` -/
def P11081013105016375556.Spec : Prop :=
  ∀ n, (P11081013105016375556.a n : ℤ) = A081352 n

end A081352

/-! ## A081352.P4783997694449271305

`Δ[∑[∑[2*n]]+gcd(2, n)]`
-/

namespace A081352.P4783997694449271305
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + Nat.gcd 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A081352.P4783997694449271305

namespace A081352

/-- `Δ[∑[∑[2*n]]+gcd(2, n)]` -/
def P4783997694449271305.Spec : Prop :=
  ∀ n, P4783997694449271305.a n = A081352 n

end A081352

/-! ## A081352.P5167264577301977779

`Δ[2*∑[∑[n]]-and(1, n)]`
-/

namespace A081352.P5167264577301977779
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (∑ j ∈ Finset.range (n + 1), f2 j) : ℕ) : ℤ) - (Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081352.P5167264577301977779

namespace A081352

/-- `Δ[2*∑[∑[n]]-and(1, n)]` -/
def P5167264577301977779.Spec : Prop :=
  ∀ n, P5167264577301977779.a n = A081352 n

end A081352

/-! ## A081352.P1919929562696509682

`xor(n+1, xor(n, n*(n+3)))`
-/

namespace A081352.P1919929562696509682
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) (Nat.xor n (n * (n + 3)))

end

end A081352.P1919929562696509682

namespace A081352

/-- `xor(n+1, xor(n, n*(n+3)))` -/
def P1919929562696509682.Spec : Prop :=
  ∀ n, (P1919929562696509682.a n : ℤ) = A081352 n

end A081352

/-! ## A081352.P11390550857397676906

`∑[∑[4-a(n-1)]]` with `a(0)=1, a(1)=5, a(2)=-2`
-/

namespace A081352.P11390550857397676906
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 5, -2] fun n f2 =>
  4 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081352.P11390550857397676906

namespace A081352

/-- `∑[∑[4-a(n-1)]]` -/
def P11390550857397676906.Spec : Prop :=
  ∀ n, P11390550857397676906.a n = A081352 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11390550857397676906.correct : P11390550857397676906.Spec := by
  sequence_tactic Tactics.keepers_merged [A081352] [A081352.P11390550857397676906.f2, A081352.P11390550857397676906.f1, A081352.P11390550857397676906.a, A081352.P4828193286525077916.a] []

end A081352

/-! ## A081352.P5325150328472526826

`a(n-2)+4*n+2` with `a(0)=1, a(1)=7`
-/

namespace A081352.P5325150328472526826
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 7] fun n a =>
  a (n - 2) + 4 * n + 2

end

end A081352.P5325150328472526826

namespace A081352

/-- `a(n-2)+4*n+2` -/
def P5325150328472526826.Spec : Prop :=
  ∀ n, (P5325150328472526826.a n : ℤ) = A081352 n

/-- Found by the tactic `recursion_induction`. -/
theorem P5325150328472526826.correct : P5325150328472526826.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081352, Nat.add_sub_cancel, A081352.P5325150328472526826.a, A081352.P4828193286525077916.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h2 := ih m (by omega)
      simp only [A081352, Nat.add_sub_cancel, A081352.P5325150328472526826.a, A081352.P4828193286525077916.a, SequenceMachineLib.memo_apply] at h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h2 ⊢
      rw [h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081352

/-! ## A081352.P2399361338816458550

`or(2, ∑[2*n+3])-(n+2)`
-/

namespace A081352.P2399361338816458550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - (n + 2 : ℤ)

end

end A081352.P2399361338816458550

namespace A081352

/-- `or(2, ∑[2*n+3])-(n+2)` -/
def P2399361338816458550.Spec : Prop :=
  ∀ n, P2399361338816458550.a n = A081352 n

end A081352

/-! ## A081352.P3701646487374524295

`2/(1/(n+1))²-a(n-1)` with `a(0)=1`
-/

namespace A081352.P3701646487374524295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 / (1 / (n + 1 : ℚ)) ^ 2 - a (n - 1)

end

end A081352.P3701646487374524295

namespace A081352

/-- `2/(1/(n+1))²-a(n-1)` -/
def P3701646487374524295.Spec : Prop :=
  ∀ n, P3701646487374524295.a n = (A081352 n : ℚ)

end A081352

/-! ## A081352.P4718219623420475730

`abs(or(2, (n+3)*(n+1))-(n+2))`
-/

namespace A081352.P4718219623420475730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.lor 2 ((n + 3) * (n + 1)) : ℤ) - (n + 2 : ℤ)|

end

end A081352.P4718219623420475730

namespace A081352

/-- `abs(or(2, (n+3)*(n+1))-(n+2))` -/
def P4718219623420475730.Spec : Prop :=
  ∀ n, P4718219623420475730.a n = A081352 n

end A081352

/-! ## A081352.P17542901337014299251

`(n+1)²-a(n-1)+(n+1)²` with `a(0)=1`
-/

namespace A081352.P17542901337014299251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((n + 1) ^ 2 : ℤ) - a (n - 1) + ((n + 1) ^ 2 : ℤ)

end

end A081352.P17542901337014299251

namespace A081352

/-- `(n+1)²-a(n-1)+(n+1)²` -/
def P17542901337014299251.Spec : Prop :=
  ∀ n, P17542901337014299251.a n = A081352 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17542901337014299251.correct : P17542901337014299251.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A081352, Nat.add_sub_cancel, A081352.P17542901337014299251.a, A081352.P4828193286525077916.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A081352, Nat.add_sub_cancel, A081352.P17542901337014299251.a, A081352.P4828193286525077916.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081352

/-!
# A081353: Diagonal of square maze arrangement of natural numbers A081349.

The programs for A081353, the canonical program `A081353.P7061983661996838669` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081353 has offset 0).

The definition of A081353 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081353.P3853674461897514510

`ogf((3-x+3x^2-x^3)/(1-2x+2x^3-x^4))`
-/

namespace A081353.P3853674461897514510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -1, 3, -1] [1, -2, 0, 2, -1] n

end

end A081353.P3853674461897514510

namespace A081353

/-- `ogf((3-x+3x^2-x^3)/(1-2x+2x^3-x^4))` -/
def P3853674461897514510.Spec : Prop :=
  ∀ n, P3853674461897514510.a n = A081353 n

/-- Found by the tactic `generating_function`. -/
theorem P3853674461897514510.correct : P3853674461897514510.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081353, Nat.add_sub_cancel, A081353.P3853674461897514510.a, A081353.P7061983661996838669.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081353

/-! ## A081353.P13888749417572446683

`2*C(n+2, 2)+(-1)^n`
-/

namespace A081353.P13888749417572446683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (n + 2) 2 : ℤ) + (-1) ^ n

end

end A081353.P13888749417572446683

namespace A081353

/-- `2*C(n+2, 2)+(-1)^n` -/
def P13888749417572446683.Spec : Prop :=
  ∀ n, P13888749417572446683.a n = A081353 n

/-- Found by the tactic `unfold_references`. -/
theorem P13888749417572446683.correct : P13888749417572446683.Spec := by
  intro n
  simp only [A081353, Nat.add_sub_cancel, A081353.P13888749417572446683.a, A081353.P7061983661996838669.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081353

/-! ## A081353.P7061983661996838669

`(n+1)*(n+2)+(-1)^n`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081353

/-- `(n+1)*(n+2)+(-1)^n` -/
def P7061983661996838669.Spec : Prop :=
  ∀ n, P7061983661996838669.a n = A081353 n

theorem P7061983661996838669.correct : P7061983661996838669.Spec := by
  intro n
  simp only [A081353]

end A081353

/-! ## A081353.P18427293255441337169

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=3, a(1)=5, a(2)=13, a(3)=19`
-/

namespace A081353.P18427293255441337169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 5, 13, 19] fun n a =>
  2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)

end

end A081353.P18427293255441337169

namespace A081353

/-- `2*a(n-1)-2*a(n-3)+a(n-4)` -/
def P18427293255441337169.Spec : Prop :=
  ∀ n, P18427293255441337169.a n = A081353 n

/-- Found by the tactic `recursion_induction`. -/
theorem P18427293255441337169.correct : P18427293255441337169.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A081353, Nat.add_sub_cancel, A081353.P18427293255441337169.a, A081353.P7061983661996838669.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A081353, Nat.add_sub_cancel, A081353.P18427293255441337169.a, A081353.P7061983661996838669.a, SequenceMachineLib.memo_apply] at h1 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h3 h4 ⊢
      rw [h1, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081353

/-! ## A081353.P4271491456374237364

`xor(3, n²)+3*n`
-/

namespace A081353.P4271491456374237364
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (n ^ 2) + 3 * n

end

end A081353.P4271491456374237364

namespace A081353

/-- `xor(3, n²)+3*n` -/
def P4271491456374237364.Spec : Prop :=
  ∀ n, (P4271491456374237364.a n : ℤ) = A081353 n

end A081353

/-! ## A081353.P8971601136577189183

`∑[xor(2*n, 3)]+n`
-/

namespace A081353.P8971601136577189183
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A081353.P8971601136577189183

namespace A081353

/-- `∑[xor(2*n, 3)]+n` -/
def P8971601136577189183.Spec : Prop :=
  ∀ n, (P8971601136577189183.a n : ℤ) = A081353 n

end A081353

/-! ## A081353.P5106140680482888306

`(n+1)²-xor(n, -2)`
-/

namespace A081353.P5106140680482888306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - Int.xor (n : ℤ) (-2)

end

end A081353.P5106140680482888306

namespace A081353

/-- `(n+1)²-xor(n, -2)` -/
def P5106140680482888306.Spec : Prop :=
  ∀ n, P5106140680482888306.a n = A081353 n

end A081353

/-! ## A081353.P14458037591243751581

`n-∑[xor(2*n, -3)]`
-/

namespace A081353.P14458037591243751581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 * n : ℤ) (-3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081353.P14458037591243751581

namespace A081353

/-- `n-∑[xor(2*n, -3)]` -/
def P14458037591243751581.Spec : Prop :=
  ∀ n, P14458037591243751581.a n = A081353 n

end A081353

/-! ## A081353.P8462965866101484091

`∑[a(n-2)+4]` with `a(0)=3, a(1)=2, a(2)=8`
-/

namespace A081353.P8462965866101484091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 2, 8] fun n f1 =>
  f1 (n - 2) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081353.P8462965866101484091

namespace A081353

/-- `∑[a(n-2)+4]` -/
def P8462965866101484091.Spec : Prop :=
  ∀ n, (P8462965866101484091.a n : ℤ) = A081353 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8462965866101484091.correct : P8462965866101484091.Spec := by
  sequence_tactic Tactics.keepers_merged [A081353] [A081353.P8462965866101484091.f1, A081353.P8462965866101484091.a, A081353.P7061983661996838669.a] []

end A081353

/-! ## A081353.P9836553031466754598

`or(1, ∑[or(3, 2*n)]-1)`
-/

namespace A081353.P9836553031466754598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1)

end

end A081353.P9836553031466754598

namespace A081353

/-- `or(1, ∑[or(3, 2*n)]-1)` -/
def P9836553031466754598.Spec : Prop :=
  ∀ n, P9836553031466754598.a n = A081353 n

end A081353

/-! ## A081353.P5526210984449436583

`(n+1)²+xor(1, n)+1`
-/

namespace A081353.P5526210984449436583
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 + (Nat.xor 1 n + 1)

end

end A081353.P5526210984449436583

namespace A081353

/-- `(n+1)²+xor(1, n)+1` -/
def P5526210984449436583.Spec : Prop :=
  ∀ n, (P5526210984449436583.a n : ℤ) = A081353 n

end A081353

/-! ## A081353.P5635307201367824226

`or(2, (n+2)²-3)-n`
-/

namespace A081353.P5635307201367824226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (((n + 2) ^ 2 : ℤ) - 3) - (n : ℤ)

end

end A081353.P5635307201367824226

namespace A081353

/-- `or(2, (n+2)²-3)-n` -/
def P5635307201367824226.Spec : Prop :=
  ∀ n, P5635307201367824226.a n = A081353 n

end A081353

/-! ## A081353.P16889100917523874604

`or(1, or(1, n)+(n+1)²)`
-/

namespace A081353.P16889100917523874604
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (Nat.lor 1 n + (n + 1) ^ 2)

end

end A081353.P16889100917523874604

namespace A081353

/-- `or(1, or(1, n)+(n+1)²)` -/
def P16889100917523874604.Spec : Prop :=
  ∀ n, (P16889100917523874604.a n : ℤ) = A081353 n

end A081353

/-! ## A081353.P15112667135814770815

`∑[2*n]+or(3, 2*n)`
-/

namespace A081353.P15112667135814770815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.lor 3 (2 * n)

end

end A081353.P15112667135814770815

namespace A081353

/-- `∑[2*n]+or(3, 2*n)` -/
def P15112667135814770815.Spec : Prop :=
  ∀ n, (P15112667135814770815.a n : ℤ) = A081353 n

end A081353

/-! ## A081353.P10549219592555700260

`Δ[2*∑[∑[n]]-gcd(2, n)]`
-/

namespace A081353.P10549219592555700260
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (∑ j ∈ Finset.range (n + 1), f2 j) : ℕ) : ℤ) - (Nat.gcd 2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A081353.P10549219592555700260

namespace A081353

/-- `Δ[2*∑[∑[n]]-gcd(2, n)]` -/
def P10549219592555700260.Spec : Prop :=
  ∀ n, P10549219592555700260.a n = A081353 n

end A081353

/-! ## A081353.P11966702538754230294

`Δ[2*∑[∑[n]]+and(1, n)]`
-/

namespace A081353.P11966702538754230294
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f2 j) + Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A081353.P11966702538754230294

namespace A081353

/-- `Δ[2*∑[∑[n]]+and(1, n)]` -/
def P11966702538754230294.Spec : Prop :=
  ∀ n, P11966702538754230294.a n = A081353 n

end A081353

/-! ## A081353.P9852388042899217657

`n-∑[a(n-2)-4]` with `a(0)=-3, a(1)=-1`
-/

namespace A081353.P9852388042899217657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-3, -1] fun n f1 =>
  f1 (n - 2) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081353.P9852388042899217657

namespace A081353

/-- `n-∑[a(n-2)-4]` -/
def P9852388042899217657.Spec : Prop :=
  ∀ n, P9852388042899217657.a n = A081353 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P9852388042899217657.correct : P9852388042899217657.Spec := by
  sequence_tactic Tactics.offset_window_closers [A081353] [A081353.P9852388042899217657.f1, A081353.P9852388042899217657.a, A081353.P7061983661996838669.a] []

end A081353

/-! ## A081353.P15743760602370039271

`4*n+a(n-2)+2` with `a(0)=3, a(1)=5`
-/

namespace A081353.P15743760602370039271
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 5] fun n a =>
  4 * n + (a (n - 2) + 2)

end

end A081353.P15743760602370039271

namespace A081353

/-- `4*n+a(n-2)+2` -/
def P15743760602370039271.Spec : Prop :=
  ∀ n, (P15743760602370039271.a n : ℤ) = A081353 n

/-- Found by the tactic `recursion_induction`. -/
theorem P15743760602370039271.correct : P15743760602370039271.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A081353, Nat.add_sub_cancel, A081353.P15743760602370039271.a, A081353.P7061983661996838669.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h2 := ih m (by omega)
      simp only [A081353, Nat.add_sub_cancel, A081353.P15743760602370039271.a, A081353.P7061983661996838669.a, SequenceMachineLib.memo_apply] at h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h2 ⊢
      rw [h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A081353

/-! ## A081353.P1842835048878742177

`xor(xor(n, n+1), ∑[n+2+n])`
-/

namespace A081353.P1842835048878742177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (Nat.xor n (n + 1)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081353.P1842835048878742177

namespace A081353

/-- `xor(xor(n, n+1), ∑[n+2+n])` -/
def P1842835048878742177.Spec : Prop :=
  ∀ n, (P1842835048878742177.a n : ℤ) = A081353 n

end A081353

/-! ## A081353.P7107057199577834492

`2/(1/(n+1))²-a(n-1)` with `a(0)=3`
-/

namespace A081353.P7107057199577834492
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3] fun n a =>
  2 / (1 / (n + 1 : ℚ)) ^ 2 - a (n - 1)

end

end A081353.P7107057199577834492

namespace A081353

/-- `2/(1/(n+1))²-a(n-1)` -/
def P7107057199577834492.Spec : Prop :=
  ∀ n, P7107057199577834492.a n = (A081353 n : ℚ)

end A081353

/-!
# A081354: Numbers k such that sigma(k^2) modulo 4 = 3.

The programs for A081354, the canonical program `A081354.P13958200353524548950` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081354 has offset 1).

The definition of A081354 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5065 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081354.P12131651777196813197

`lt[1, A378999(1+n)]+1`
-/

namespace A081354.P12131651777196813197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378999 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A081354.P12131651777196813197

namespace A081354

/-- `lt[1, A378999(1+n)]+1` -/
def P12131651777196813197.Spec : Prop :=
  ∀ n, (P12131651777196813197.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P5194396533528390432

`lt[1, A081325(n+1)]+1`
-/

namespace A081354.P5194396533528390432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081325 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A081354.P5194396533528390432

namespace A081354

/-- `lt[1, A081325(n+1)]+1` -/
def P5194396533528390432.Spec : Prop :=
  ∀ n, (P5194396533528390432.a n : ℤ) = A081354 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5194396533528390432.correct : P5194396533528390432.Spec := by
  sequence_tactic Tactics.offset_window_closers [A081354] [A081354.P5194396533528390432.f1, A081354.P5194396533528390432.f2, A081354.P5194396533528390432.a, A081354.P13958200353524548950.f1, A081354.P13958200353524548950.f2, A081354.P13958200353524548950.a] []

end A081354

/-! ## A081354.P13958200353524548950

`lt[1, A065764(n+1)%4]+1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A081354

/-- `lt[1, A065764(n+1)%4]+1` -/
def P13958200353524548950.Spec : Prop :=
  ∀ n, (P13958200353524548950.a n : ℤ) = A081354 (n + 1)

theorem P13958200353524548950.correct : P13958200353524548950.Spec := by
  intro n
  simp only [A081354, Nat.add_sub_cancel]

end A081354

/-! ## A081354.P10335733359128966309

`eq[1, A010146(A063014(n)+A010146(n))]`
-/

namespace A081354.P10335733359128966309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010146 (A063014 n + A010146 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081354.P10335733359128966309

namespace A081354

/-- `eq[1, A010146(A063014(n)+A010146(n))]` -/
def P10335733359128966309.Spec : Prop :=
  ∀ n, (P10335733359128966309.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P13078719591917698961

`eq[1, A010169(A063014(n)+A010169(n))]`
-/

namespace A081354.P13078719591917698961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010169 (A063014 n + A010169 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081354.P13078719591917698961

namespace A081354

/-- `eq[1, A010169(A063014(n)+A010169(n))]` -/
def P13078719591917698961.Spec : Prop :=
  ∀ n, (P13078719591917698961.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P13625773712104239478

`eq[1, A010170(A063014(n)+A010170(n))]`
-/

namespace A081354.P13625773712104239478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010170 (A063014 n + A010170 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081354.P13625773712104239478

namespace A081354

/-- `eq[1, A010170(A063014(n)+A010170(n))]` -/
def P13625773712104239478.Spec : Prop :=
  ∀ n, (P13625773712104239478.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P3787695127457892828

`eq[A040048(n), A040048(A063014(n)+1)]`
-/

namespace A081354.P3787695127457892828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040048 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040048 (A063014 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081354.P3787695127457892828

namespace A081354

/-- `eq[A040048(n), A040048(A063014(n)+1)]` -/
def P3787695127457892828.Spec : Prop :=
  ∀ n, (P3787695127457892828.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P17640044875940398857

`eq[A040080(n), A040080(A063014(n)+1)]`
-/

namespace A081354.P17640044875940398857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040080 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040080 (A063014 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081354.P17640044875940398857

namespace A081354

/-- `eq[A040080(n), A040080(A063014(n)+1)]` -/
def P17640044875940398857.Spec : Prop :=
  ∀ n, (P17640044875940398857.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P18192808963387500206

`eq[1, A010199(A063014(n)+A010199(n))]`
-/

namespace A081354.P18192808963387500206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010199 (A063014 n + A010199 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081354.P18192808963387500206

namespace A081354

/-- `eq[1, A010199(A063014(n)+A010199(n))]` -/
def P18192808963387500206.Spec : Prop :=
  ∀ n, (P18192808963387500206.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P5396940669859802569

`eq[1, A010200(A063014(n)+A010200(n))]`
-/

namespace A081354.P5396940669859802569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010200 (A063014 n + A010200 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081354.P5396940669859802569

namespace A081354

/-- `eq[1, A010200(A063014(n)+A010200(n))]` -/
def P5396940669859802569.Spec : Prop :=
  ∀ n, (P5396940669859802569.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P11665204456537211653

`eq[1, A010201(A063014(n)+A010201(n))]`
-/

namespace A081354.P11665204456537211653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010201 (A063014 n + A010201 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081354.P11665204456537211653

namespace A081354

/-- `eq[1, A010201(A063014(n)+A010201(n))]` -/
def P11665204456537211653.Spec : Prop :=
  ∀ n, (P11665204456537211653.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P9173745302143214927

`eq[A040120(n), A040120(A063014(n)+1)]`
-/

namespace A081354.P9173745302143214927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040120 (A063014 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081354.P9173745302143214927

namespace A081354

/-- `eq[A040120(n), A040120(A063014(n)+1)]` -/
def P9173745302143214927.Spec : Prop :=
  ∀ n, (P9173745302143214927.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P501922894108276412

`eq[A040168(n), A040168(A063014(n)+1)]`
-/

namespace A081354.P501922894108276412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040168 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040168 (A063014 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081354.P501922894108276412

namespace A081354

/-- `eq[A040168(n), A040168(A063014(n)+1)]` -/
def P501922894108276412.Spec : Prop :=
  ∀ n, (P501922894108276412.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P7923659664632132851

`record[A009531(2*n+1)*A209662(n+2)]`
-/

namespace A081354.P7923659664632132851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 (2 * n + 1) * A209662 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081354.P7923659664632132851

namespace A081354

/-- `record[A009531(2*n+1)*A209662(n+2)]` -/
def P7923659664632132851.Spec : Prop :=
  ∀ n, P7923659664632132851.a n = A081354 (n + 1)

end A081354

/-! ## A081354.P3504852964144412017

`eq[A009531(2*n+1), A209661(n+2)]+2`
-/

namespace A081354.P3504852964144412017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209661 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A081354.P3504852964144412017

namespace A081354

/-- `eq[A009531(2*n+1), A209661(n+2)]+2` -/
def P3504852964144412017.Spec : Prop :=
  ∀ n, (P3504852964144412017.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P877193828428114554

`eq[3, A065764(n*a(n-1))%4]` with `a(0)=59`
-/

namespace A081354.P877193828428114554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.rec [59] fun n f2 =>
  Int.tmod (A065764 ((n : ℤ) * f2 (n - 1)).toNat) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081354.P877193828428114554

namespace A081354

/-- `eq[3, A065764(n*a(n-1))%4]` -/
def P877193828428114554.Spec : Prop :=
  ∀ n, (P877193828428114554.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P3015144448287061243

`eq[3, ∑{d}[n², #]%4]`
-/

namespace A081354.P3015144448287061243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f3 n), d) % 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081354.P3015144448287061243

namespace A081354

/-- `eq[3, ∑{d}[n², #]%4]` -/
def P3015144448287061243.Spec : Prop :=
  ∀ n, (P3015144448287061243.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P2163797793970128514

`eq[2, and(2, ∑{d}[n², #])]`
-/

namespace A081354.P2163797793970128514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (∑ d ∈ Nat.divisors (f3 n), d)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081354.P2163797793970128514

namespace A081354

/-- `eq[2, and(2, ∑{d}[n², #])]` -/
def P2163797793970128514.Spec : Prop :=
  ∀ n, (P2163797793970128514.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P10493505393710823609

`lt[and(2, ∑{d}[n², #]+2), 1]`
-/

namespace A081354.P10493505393710823609
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (∑ d ∈ Nat.divisors (f2 n), d + 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A081354.P10493505393710823609

namespace A081354

/-- `lt[and(2, ∑{d}[n², #]+2), 1]` -/
def P10493505393710823609.Spec : Prop :=
  ∀ n, (P10493505393710823609.a n : ℤ) = A081354 (n + 1)

end A081354

/-! ## A081354.P15267858109893316283

`lt[1, A000203((n+1)²)%4]+1`
-/

namespace A081354.P15267858109893316283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000203 ((n + 1) ^ 2)) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A081354.P15267858109893316283

namespace A081354

/-- `lt[1, A000203((n+1)²)%4]+1` -/
def P15267858109893316283.Spec : Prop :=
  ∀ n, (P15267858109893316283.a n : ℤ) = A081354 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15267858109893316283.correct : P15267858109893316283.Spec := by
  intro n
  simp only [A081354, Nat.add_sub_cancel, A081354.P15267858109893316283.f1, A081354.P15267858109893316283.f2, A081354.P15267858109893316283.a, A081354.P13958200353524548950.f1, A081354.P13958200353524548950.f2, A081354.P13958200353524548950.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A065764, A065764.P16236740945723656355.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081354

/-!
# A081356: Least m such that A081355(m)=LD(m,m^2)=n, where LD(x,y) denotes the Levenshtein distance between x and y in decimal representation.

The programs for A081356, there is no canonical definition to state claims against.
-/

/-! ## A081356.P4495077040941367055

`and(A358443(2*n+1)+19, A059398(n))`
-/

namespace A081356.P4495077040941367055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A358443 (2 * n + 1) + 19) (A059398 n)

end

end A081356.P4495077040941367055

/-! ## A081356.P10120529103343980707

`A029931(A302583(n))+A005165(n)`
-/

namespace A081356.P10120529103343980707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (A302583 n).toNat + A005165 n

end

end A081356.P10120529103343980707

/-!
# A081358: E.g.f.: log((1+x) / (1-x)) / (2*(1-x)).

The programs for A081358, the canonical program `A081358.P15474051264272191608` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081358 has offset 0).

The definition of A081358 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081358.P15474051264272191608

`n*a(n-1)+((-1)^(n+1)+1)/2*(n-1)!` with `a(0)=0`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081358

/-- `n*a(n-1)+((-1)^(n+1)+1)/2*(n-1)!` -/
def P15474051264272191608.Spec : Prop :=
  ∀ n, P15474051264272191608.a n = (A081358 n : ℚ)

end A081358

/-! ## A081358.P8332811026999541633

`A000254(n)-A092691(n)`
-/

namespace A081358.P8332811026999541633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000254 n - A092691 n

end

end A081358.P8332811026999541633

namespace A081358

/-- `A000254(n)-A092691(n)` -/
def P8332811026999541633.Spec : Prop :=
  ∀ n, P8332811026999541633.a n = A081358 n

end A081358

/-! ## A081358.P1272110337408101179

`n!*∑{#}[floor((n-1)/2), 1/(2*#+1)]`
-/

namespace A081358.P1272110337408101179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1).toNat, 1 / (2 * k + 1 : ℚ))

end

end A081358.P1272110337408101179

namespace A081358

/-- `n!*∑{#}[floor((n-1)/2), 1/(2*#+1)]` -/
def P1272110337408101179.Spec : Prop :=
  ∀ n, P1272110337408101179.a n = (A081358 n : ℚ)

end A081358

/-! ## A081358.P6961392740409638618

`∑{#}[n-1, n!/(#+1)]-A092691(n)`
-/

namespace A081358.P6961392740409638618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.factorial n : ℚ) / (k + 1 : ℚ) - (A092691 n : ℚ)

end

end A081358.P6961392740409638618

namespace A081358

/-- `∑{#}[n-1, n!/(#+1)]-A092691(n)` -/
def P6961392740409638618.Spec : Prop :=
  ∀ n, P6961392740409638618.a n = (A081358 n : ℚ)

end A081358

/-! ## A081358.P7893939463729532510

`A186768(n)+A186763(n)`
-/

namespace A081358.P7893939463729532510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186768 n + A186763 n

end

end A081358.P7893939463729532510

namespace A081358

/-- `A186768(n)+A186763(n)` -/
def P7893939463729532510.Spec : Prop :=
  ∀ n, P7893939463729532510.a n = A081358 n

end A081358

/-! ## A081358.P10193531912479350808

`abs(A081048(n))-A092691(n)`
-/

namespace A081358.P10193531912479350808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A081048 n| - A092691 n

end

end A081358.P10193531912479350808

namespace A081358

/-- `abs(A081048(n))-A092691(n)` -/
def P10193531912479350808.Spec : Prop :=
  ∀ n, P10193531912479350808.a n = A081358 n

end A081358

/-! ## A081358.P3124652244905309377

`A067176(∑[n])-A092691(n)`
-/

namespace A081358.P3124652244905309377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067176 (∑ j ∈ Finset.range (n + 1), f1 j) - A092691 n

end

end A081358.P3124652244905309377

namespace A081358

/-- `A067176(∑[n])-A092691(n)` -/
def P3124652244905309377.Spec : Prop :=
  ∀ n, P3124652244905309377.a n = A081358 n

end A081358

/-! ## A081358.P9323894836885854566

`record[A067176(n)]-A092691(n)`
-/

namespace A081358.P9323894836885854566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067176 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A092691 n

end

end A081358.P9323894836885854566

namespace A081358

/-- `record[A067176(n)]-A092691(n)` -/
def P9323894836885854566.Spec : Prop :=
  ∀ n, P9323894836885854566.a n = A081358 n

end A081358

/-! ## A081358.P17618878635344709171

`A302611(n+1)-A092692(n)`
-/

namespace A081358.P17618878635344709171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302611 (n + 1) - A092692 n

end

end A081358.P17618878635344709171

namespace A081358

/-- `A302611(n+1)-A092692(n)` -/
def P17618878635344709171.Spec : Prop :=
  ∀ n, P17618878635344709171.a n = A081358 n

end A081358

/-! ## A081358.P18390383062236091413

`A186763(n)+A121633(A028310(n))-A184958(n)`
-/

namespace A081358.P18390383062236091413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186763 n + (A121633 (A028310 n).toNat - A184958 n)

end

end A081358.P18390383062236091413

namespace A081358

/-- `A186763(n)+A121633(A028310(n))-A184958(n)` -/
def P18390383062236091413.Spec : Prop :=
  ∀ n, P18390383062236091413.a n = A081358 n

end A081358

/-!
# A081359: Problem 49 on page 235 of Mathematics: California Edition, by Carole Greenes et al.

The programs for A081359, the canonical program `A081359.P4570188381780477572` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081359 has offset 1).

The definition of A081359 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081359.P4570188381780477572

`∑[3+a(n-1)]` with `a(0)=6, a(1)=1, a(2)=3`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081359

/-- `∑[3+a(n-1)]` -/
def P4570188381780477572.Spec : Prop :=
  ∀ n, (P4570188381780477572.a n : ℤ) = A081359 (n + 1)

theorem P4570188381780477572.correct : P4570188381780477572.Spec := by
  intro n
  simp only [A081359, Nat.add_sub_cancel]

end A081359

/-! ## A081359.P18345552891031500076

`C(abs(1-n), 2)+n²+6`
-/

namespace A081359.P18345552891031500076
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose |1 - (n : ℤ)|.toNat 2 + (n ^ 2 + 6)

end

end A081359.P18345552891031500076

namespace A081359

/-- `C(abs(1-n), 2)+n²+6` -/
def P18345552891031500076.Spec : Prop :=
  ∀ n, (P18345552891031500076.a n : ℤ) = A081359 (n + 1)

end A081359

/-! ## A081359.P11093917075345343203

`3*(n-1)+a(n-1)` with `a(0)=6, a(1)=7`
-/

namespace A081359.P11093917075345343203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 7] fun n a =>
  3 * ((n : ℤ) - 1) + a (n - 1)

end

end A081359.P11093917075345343203

namespace A081359

/-- `3*(n-1)+a(n-1)` -/
def P11093917075345343203.Spec : Prop :=
  ∀ n, P11093917075345343203.a n = A081359 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11093917075345343203.correct : P11093917075345343203.Spec := by
  sequence_tactic Tactics.keepers_merged [A081359] [A081359.P11093917075345343203.a, A081359.P4570188381780477572.f1, A081359.P4570188381780477572.a] []

end A081359

/-! ## A081359.P339808948615618315

`3*n-(3-a(n-1))` with `a(0)=6, a(1)=7`
-/

namespace A081359.P339808948615618315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 7] fun n a =>
  (3 * n : ℤ) - (3 - a (n - 1))

end

end A081359.P339808948615618315

namespace A081359

/-- `3*n-(3-a(n-1))` -/
def P339808948615618315.Spec : Prop :=
  ∀ n, P339808948615618315.a n = A081359 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P339808948615618315.correct : P339808948615618315.Spec := by
  sequence_tactic Tactics.keepers_merged [A081359] [A081359.P339808948615618315.a, A081359.P4570188381780477572.f1, A081359.P4570188381780477572.a] []

end A081359

/-! ## A081359.P13378681511506009448

`∑[lt[(n+1)*n%3, 5]]+6`
-/

namespace A081359.P13378681511506009448
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (n % 3)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6

end

end A081359.P13378681511506009448

namespace A081359

/-- `∑[lt[(n+1)*n%3, 5]]+6` -/
def P13378681511506009448.Spec : Prop :=
  ∀ n, (P13378681511506009448.a n : ℤ) = A081359 (n + 1)

end A081359

/-! ## A081359.P13335673843192421894

`∑[comp[ceil(n/2)+2+n]]+6`
-/

namespace A081359.P13335673843192421894
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉ + 2 + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6

end

end A081359.P13335673843192421894

namespace A081359

/-- `∑[comp[ceil(n/2)+2+n]]+6` -/
def P13335673843192421894.Spec : Prop :=
  ∀ n, (P13335673843192421894.a n : ℤ) = A081359 (n + 1)

end A081359

/-! ## A081359.P5841545544173372335

`A020710(A139482(n+1))`
-/

namespace A081359.P5841545544173372335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020710 (A139482 (n + 1)).toNat

end

end A081359.P5841545544173372335

namespace A081359

/-- `A020710(A139482(n+1))` -/
def P5841545544173372335.Spec : Prop :=
  ∀ n, P5841545544173372335.a n = A081359 (n + 1)

end A081359

/-! ## A081359.P13163074164764203437

`record[A065033(A264757(n+1))+4]`
-/

namespace A081359.P13163074164764203437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A264757 (n + 1)).toNat + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081359.P13163074164764203437

namespace A081359

/-- `record[A065033(A264757(n+1))+4]` -/
def P13163074164764203437.Spec : Prop :=
  ∀ n, P13163074164764203437.a n = A081359 (n + 1)

end A081359

/-!
# A081360: Expansion of q^(-1/24) (m (1-m) / 16)^(1/24) in powers of q, where m = k^2 is the parameter and q is the nome for Jacobian elliptic functions.

The programs for A081360, there is no canonical definition to state claims against.
-/

/-! ## A081360.P5110019895233041549

`(-1)^n*A000009(n)`
-/

namespace A081360.P5110019895233041549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A000009 n

end

end A081360.P5110019895233041549

/-! ## A081360.P16790522547905957733

`A000009(n)/(-1)^n`
-/

namespace A081360.P16790522547905957733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000009 n : ℚ) / ((-1) ^ n : ℚ)

end

end A081360.P16790522547905957733

/-! ## A081360.P3320369146213394379

`(-1)^n*∑[A087897(n)]`
-/

namespace A081360.P3320369146213394379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081360.P3320369146213394379

/-! ## A081360.P14802773806230520844

`(-1)^n*(A111133(n)+1)`
-/

namespace A081360.P14802773806230520844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (A111133 n + 1)

end

end A081360.P14802773806230520844

/-! ## A081360.P969528130165895707

`A000009(n)*A033999(n)`
-/

namespace A081360.P969528130165895707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n * A033999 n

end

end A081360.P969528130165895707

/-! ## A081360.P1317485613874102661

`A087135(n)/A280560(n)`
-/

namespace A081360.P1317485613874102661
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087135 n : ℚ) / (A280560 n : ℚ)

end

end A081360.P1317485613874102661

/-! ## A081360.P5771453206392595663

`∑[A087897(n)]*A033999(n)`
-/

namespace A081360.P5771453206392595663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A033999 n

end

end A081360.P5771453206392595663

/-! ## A081360.P4885773354601977078

`A000009(n)*A062157(n+1)`
-/

namespace A081360.P4885773354601977078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n * A062157 (n + 1)

end

end A081360.P4885773354601977078

/-! ## A081360.P5597267891288162061

`(A111133(n)+1)/A033999(n)`
-/

namespace A081360.P5597267891288162061
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111133 n + 1 : ℚ) / (A033999 n : ℚ)

end

end A081360.P5597267891288162061

/-! ## A081360.P4784158217251581383

`A000009(n)*A057077(A057077(n)+n)`
-/

namespace A081360.P4784158217251581383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n * A057077 (A057077 n + (n : ℤ)).toNat

end

end A081360.P4784158217251581383

/-! ## A081360.P4158137532487636806

`(-1)^n*A035457(2*n)`
-/

namespace A081360.P4158137532487636806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A035457 (2 * n)

end

end A081360.P4158137532487636806

/-! ## A081360.P3304539840771591494

`A000009(n)*A056594(2*n)`
-/

namespace A081360.P3304539840771591494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n * A056594 (2 * n)

end

end A081360.P3304539840771591494

/-! ## A081360.P7298096268003413529

`A000009(n)*A057077(2*n)`
-/

namespace A081360.P7298096268003413529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n * A057077 (2 * n)

end

end A081360.P7298096268003413529

/-! ## A081360.P3194309260880518609

`A000009(n)*A087960(2*n)`
-/

namespace A081360.P3194309260880518609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n * A087960 (2 * n)

end

end A081360.P3194309260880518609

/-! ## A081360.P155836873571921411

`A000009(n)*A209615(2*n+1)`
-/

namespace A081360.P155836873571921411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n * A209615 (2 * n + 1)

end

end A081360.P155836873571921411

/-! ## A081360.P11958123200362484893

`A035457(2*n)*A056594(2*n)`
-/

namespace A081360.P11958123200362484893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 (2 * n) * A056594 (2 * n)

end

end A081360.P11958123200362484893

/-! ## A081360.P9193708312261256737

`A056594(2*n)*A172033(2*n)`
-/

namespace A081360.P9193708312261256737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (2 * n) * A172033 (2 * n)

end

end A081360.P9193708312261256737

/-! ## A081360.P14259446370693125004

`A000009(n)*A053254(n)/A067357(n)`
-/

namespace A081360.P14259446370693125004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000009 n * A053254 n : ℚ) / (A067357 n : ℚ)

end

end A081360.P14259446370693125004

/-! ## A081360.P5743723490358440359

`∑{#}[n, (-1)^(n-#)*C(n, #)*A293467(#)]`
-/

namespace A081360.P5743723490358440359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A293467 k : ℚ)

end

end A081360.P5743723490358440359

/-!
# A081362: Expansion of q^(1/24) * eta(q) / eta(q^2) in powers of q.

The programs for A081362, there is no canonical definition to state claims against.
-/

/-! ## A081362.P14328898476166197931

`(-1)^n*A000700(n)`
-/

namespace A081362.P14328898476166197931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A000700 n

end

end A081362.P14328898476166197931

/-! ## A081362.P6545595263030006185

`A027187(n)-A027193(n)`
-/

namespace A081362.P6545595263030006185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027187 n - A027193 n

end

end A081362.P6545595263030006185

/-! ## A081362.P13427692862126598503

`A000700(n)*(-1)^n`
-/

namespace A081362.P13427692862126598503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 n * (-1) ^ n

end

end A081362.P13427692862126598503

/-! ## A081362.P14936977856613949691

`A298596(n)-a(n-1)` with `a(0)=1`
-/

namespace A081362.P14936977856613949691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A298596 n - a (n - 1)

end

end A081362.P14936977856613949691

/-! ## A081362.P17650053911198121325

`A000700(n)/A033999(n)`
-/

namespace A081362.P17650053911198121325
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000700 n : ℚ) / (A033999 n : ℚ)

end

end A081362.P17650053911198121325

/-! ## A081362.P14858629275822869215

`A000700(n)/∑[A280560(n)]`
-/

namespace A081362.P14858629275822869215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280560 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000700 n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A081362.P14858629275822869215

/-! ## A081362.P9968746629338368725

`A000143(n)*A000700(n)/A035016(n)`
-/

namespace A081362.P9968746629338368725
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000143 n * A000700 n : ℚ) / (A035016 n : ℚ)

end

end A081362.P9968746629338368725

/-! ## A081362.P14973229056140393484

`A000700(n)/A001935(n)*A083365(n)`
-/

namespace A081362.P14973229056140393484
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000700 n : ℚ) / (A001935 n : ℚ) * (A083365 n : ℚ)

end

end A081362.P14973229056140393484

/-! ## A081362.P3227853884479324655

`A000700(n)/A022597(n)*A073252(n)`
-/

namespace A081362.P3227853884479324655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000700 n : ℚ) / (A022597 n : ℚ) * (A073252 n : ℚ)

end

end A081362.P3227853884479324655

/-! ## A081362.P7652202929315697842

`A000118(n)*A000700(n)/A096727(n)`
-/

namespace A081362.P7652202929315697842
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000118 n * A000700 n : ℚ) / (A096727 n : ℚ)

end

end A081362.P7652202929315697842

/-! ## A081362.P12074009371422716492

`A000700(n)*A004011(n)/A103640(n)`
-/

namespace A081362.P12074009371422716492
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000700 n * A004011 n : ℚ) / (A103640 n : ℚ)

end

end A081362.P12074009371422716492

/-! ## A081362.P11629880234046835306

`A000700(n)*A034896(n)/A131946(n)`
-/

namespace A081362.P11629880234046835306
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000700 n * A034896 n : ℚ) / (A131946 n : ℚ)

end

end A081362.P11629880234046835306

/-! ## A081362.P17616471006404922738

`A000700(n)*A000735(n)/A209676(n)`
-/

namespace A081362.P17616471006404922738
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000700 n * A000735 n : ℚ) / (A209676 n : ℚ)

end

end A081362.P17616471006404922738

/-! ## A081362.P3862265262862798864

`A000700(n)*A113417(n)/A113419(n)`
-/

namespace A081362.P3862265262862798864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000700 n * A113417 n : ℚ) / (A113419 n : ℚ)

end

end A081362.P3862265262862798864

/-! ## A081362.P8502569786619364154

`A000700(n)*A131943(n)/A226139(n)`
-/

namespace A081362.P8502569786619364154
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000700 n * A131943 n : ℚ) / (A226139 n : ℚ)

end

end A081362.P8502569786619364154

/-! ## A081362.P2936604311480060042

`A000700(n)/ratio[A057077(n)]`
-/

namespace A081362.P2936604311480060042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000700 n : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A081362.P2936604311480060042

/-! ## A081362.P3448430383945587769

`2*A027187(n)-A000041(n)`
-/

namespace A081362.P3448430383945587769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A027187 n - A000041 n

end

end A081362.P3448430383945587769

/-! ## A081362.P6329618956921999724

`A000041(n)-2*A027193(n)`
-/

namespace A081362.P6329618956921999724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - 2 * A027193 n

end

end A081362.P6329618956921999724

/-! ## A081362.P3120437756241322204

`A000700(n)*A070048(n)/A116498(n)`
-/

namespace A081362.P3120437756241322204
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000700 n * A070048 n : ℚ) / (A116498 n : ℚ)

end

end A081362.P3120437756241322204

/-! ## A081362.P16484654098066024731

`A000700(n)*A022597(n)/A073252(n)`
-/

namespace A081362.P16484654098066024731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000700 n * A022597 n : ℚ) / (A073252 n : ℚ)

end

end A081362.P16484654098066024731

/-!
# A081363: Smallest squarefree integer k such that Q(sqrt(k)) has class number n.

The programs for A081363, there is no canonical definition to state claims against.
-/

/-! ## A081363.P5492961528727163457

`A279908(A001096(n+1))`
-/

namespace A081363.P5492961528727163457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279908 (A001096 (n + 1)).toNat

end

end A081363.P5492961528727163457

/-!
# A081367: E.g.f.: exp(2*x)/sqrt(1-2*x).

The programs for A081367, the canonical program `A081367.P12088302123112190860` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081367 has offset 0).

The definition of A081367 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081367.P12088302123112190860

`(2*n+1)*a(n-1)-4*(n-1)*a(n-2)` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081367

/-- `(2*n+1)*a(n-1)-4*(n-1)*a(n-2)` -/
def P12088302123112190860.Spec : Prop :=
  ∀ n, P12088302123112190860.a n = A081367 n

theorem P12088302123112190860.correct : P12088302123112190860.Spec := by
  intro n
  simp only [A081367]

end A081367

/-! ## A081367.P16813677398954843853

`∑{#}[n, A046716(C(n+1, 2)+#)*2^#]`
-/

namespace A081367.P16813677398954843853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A046716 (Nat.choose (n + 1) 2 + k) * (2 ^ k : ℤ)

end

end A081367.P16813677398954843853

namespace A081367

/-- `∑{#}[n, A046716(C(n+1, 2)+#)*2^#]` -/
def P16813677398954843853.Spec : Prop :=
  ∀ n, P16813677398954843853.a n = A081367 n

end A081367

/-!
# A081368: Next n digits of e, base of the natural logarithms.

The programs for A081368, there is no canonical definition to state claims against.
-/

/-! ## A081368.P17437959820318726384

`A202813(∑[T(n-1,k-1)+98])` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A081368.P17437959820318726384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n + 98

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202813 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A081368.P17437959820318726384

/-!
# A081369: Binomial(n^2, n) reduced mod n^2.

The programs for A081369, the canonical program `A081369.P4147814908954792734` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081369 has offset 1).

The definition of A081369 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081369.P4147814908954792734

`C((n+1)², n+1)%(n+1)²`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081369

/-- `C((n+1)², n+1)%(n+1)²` -/
def P4147814908954792734.Spec : Prop :=
  ∀ n, (P4147814908954792734.a n : ℤ) = A081369 (n + 1)

theorem P4147814908954792734.correct : P4147814908954792734.Spec := by
  intro n
  simp only [A081369, Nat.add_sub_cancel]

end A081369

/-! ## A081369.P17343877012306099996

`A371471(n+1)%(n+1)²`
-/

namespace A081369.P17343877012306099996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A371471 (n + 1)) ((n + 1) ^ 2 : ℤ)

end

end A081369.P17343877012306099996

namespace A081369

/-- `A371471(n+1)%(n+1)²` -/
def P17343877012306099996.Spec : Prop :=
  ∀ n, P17343877012306099996.a n = A081369 (n + 1)

end A081369

/-! ## A081369.P306826749078436946

`A091144(n+1)%(n+1)²`
-/

namespace A081369.P306826749078436946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091144 (n + 1)) ((n + 1) ^ 2 : ℤ)

end

end A081369.P306826749078436946

namespace A081369

/-- `A091144(n+1)%(n+1)²` -/
def P306826749078436946.Spec : Prop :=
  ∀ n, P306826749078436946.a n = A081369 (n + 1)

end A081369

/-! ## A081369.P552338530018074858

`A143669(n)%(n+1)*(n+1)`
-/

namespace A081369.P552338530018074858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A143669 n) (n + 1 : ℤ) * (n + 1 : ℤ)

end

end A081369.P552338530018074858

namespace A081369

/-- `A143669(n)%(n+1)*(n+1)` -/
def P552338530018074858.Spec : Prop :=
  ∀ n, P552338530018074858.a n = A081369 (n + 1)

end A081369

/-! ## A081369.P2347852451565826412

`A060539(∑[4*n]+1)%(n+1)²`
-/

namespace A081369.P2347852451565826412
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060539 (∑ j ∈ Finset.range (n + 1), f1 j + 1)) ((n + 1) ^ 2 : ℤ)

end

end A081369.P2347852451565826412

namespace A081369

/-- `A060539(∑[4*n]+1)%(n+1)²` -/
def P2347852451565826412.Spec : Prop :=
  ∀ n, P2347852451565826412.a n = A081369 (n + 1)

end A081369

/-!
# A081370: Numbers k such that binomial(k^2, k) reduced mod k^2 is 0.

The programs for A081370, the canonical program `A081370.P16224560842564592310` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081370 has offset 1).

The definition of A081370 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 191 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081370.P16224560842564592310

`eq[0, A081369(n+1)]+1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A081370

/-- `eq[0, A081369(n+1)]+1` -/
def P16224560842564592310.Spec : Prop :=
  ∀ n, (P16224560842564592310.a n : ℤ) = A081370 (n + 1)

theorem P16224560842564592310.correct : P16224560842564592310.Spec := by
  intro n
  simp only [A081370, Nat.add_sub_cancel]

end A081370

/-! ## A081370.P8912758590677781297

`lt[A081369(A028310(n)), n]`
-/

namespace A081370.P8912758590677781297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081369 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A081370.P8912758590677781297

namespace A081370

/-- `lt[A081369(A028310(n)), n]` -/
def P8912758590677781297.Spec : Prop :=
  ∀ n, (P8912758590677781297.a n : ℤ) = A081370 (n + 1)

end A081370

/-! ## A081370.P9841092166421372024

`lt[A081369(n+1), A001222(n+2)]+1`
-/

namespace A081370.P9841092166421372024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A081370.P9841092166421372024

namespace A081370

/-- `lt[A081369(n+1), A001222(n+2)]+1` -/
def P9841092166421372024.Spec : Prop :=
  ∀ n, (P9841092166421372024.a n : ℤ) = A081370 (n + 1)

end A081370

/-! ## A081370.P5605296473652263986

`eq[A000007(n), A081369(A028310(n))]`
-/

namespace A081370.P5605296473652263986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081369 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081370.P5605296473652263986

namespace A081370

/-- `eq[A000007(n), A081369(A028310(n))]` -/
def P5605296473652263986.Spec : Prop :=
  ∀ n, (P5605296473652263986.a n : ℤ) = A081370 (n + 1)

end A081370

/-! ## A081370.P1331604901042851534

`eq[A000038(n), A081369(A028310(n))]`
-/

namespace A081370.P1331604901042851534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081369 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A081370.P1331604901042851534

namespace A081370

/-- `eq[A000038(n), A081369(A028310(n))]` -/
def P1331604901042851534.Spec : Prop :=
  ∀ n, (P1331604901042851534.a n : ℤ) = A081370 (n + 1)

end A081370

/-!
# A081371: Binomial coefficients C(n,j) reduced modulo j, j=1,...n; read by rows, j=0 is omitted because of mod(n,0).

The programs for A081371, the canonical program `A081371.P14657418021439914665` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081371 has offset 1).

The definition of A081371 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081371.P14657418021439914665

`C(row(n)+1, col(n+1))%(col(n)+1)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081371

/-- `C(row(n)+1, col(n+1))%(col(n)+1)` -/
def P14657418021439914665.Spec : Prop :=
  ∀ n, (P14657418021439914665.a n : ℤ) = A081371 (n + 1)

theorem P14657418021439914665.correct : P14657418021439914665.Spec := by
  intro n
  simp only [A081371, Nat.add_sub_cancel]

end A081371

/-! ## A081371.P8758549420872484508

`A135278(n)%(col(n)+1)`
-/

namespace A081371.P8758549420872484508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A135278 n) (SequenceMachineLib.triCol n + 1 : ℤ)

end

end A081371.P8758549420872484508

namespace A081371

/-- `A135278(n)%(col(n)+1)` -/
def P8758549420872484508.Spec : Prop :=
  ∀ n, P8758549420872484508.a n = A081371 (n + 1)

end A081371

/-! ## A081371.P18182959597945172730

`A074909(n+1)%(1+col(n))`
-/

namespace A081371.P18182959597945172730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A074909 (n + 1)) (1 + SequenceMachineLib.triCol n : ℤ)

end

end A081371.P18182959597945172730

namespace A081371

/-- `A074909(n+1)%(1+col(n))` -/
def P18182959597945172730.Spec : Prop :=
  ∀ n, P18182959597945172730.a n = A081371 (n + 1)

end A081371

/-! ## A081371.P6370739736991966613

`A007318(comp[∑[n]])%(1+col(n))`
-/

namespace A081371.P6370739736991966613
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007318 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)) (1 + SequenceMachineLib.triCol n : ℤ)

end

end A081371.P6370739736991966613

namespace A081371

/-- `A007318(comp[∑[n]])%(1+col(n))` -/
def P6370739736991966613.Spec : Prop :=
  ∀ n, P6370739736991966613.a n = A081371 (n + 1)

end A081371

/-! ## A081371.P12234331941164808874

`A007318(n+round(sqrt(2*n))+1)%(col(n)+1)`
-/

namespace A081371.P12234331941164808874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007318 ((n : ℤ) + SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) + 1).toNat) (SequenceMachineLib.triCol n + 1 : ℤ)

end

end A081371.P12234331941164808874

namespace A081371

/-- `A007318(n+round(sqrt(2*n))+1)%(col(n)+1)` -/
def P12234331941164808874.Spec : Prop :=
  ∀ n, P12234331941164808874.a n = A081371 (n + 1)

end A081371

/-! ## A081371.P10052541701843842191

`A135278(n)%A131899(n)`
-/

namespace A081371.P10052541701843842191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A135278 n) (A131899 n)

end

end A081371.P10052541701843842191

namespace A081371

/-- `A135278(n)%A131899(n)` -/
def P10052541701843842191.Spec : Prop :=
  ∀ n, P10052541701843842191.a n = A081371 (n + 1)

end A081371

/-! ## A081371.P9775190266361991825

`A153861(n)%A002260(n+1)`
-/

namespace A081371.P9775190266361991825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A153861 n) (A002260 (n + 1))

end

end A081371.P9775190266361991825

namespace A081371

/-- `A153861(n)%A002260(n+1)` -/
def P9775190266361991825.Spec : Prop :=
  ∀ n, P9775190266361991825.a n = A081371 (n + 1)

end A081371

/-! ## A081371.P14886142853401981446

`A184049(n)%A002260(n+1)`
-/

namespace A081371.P14886142853401981446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A184049 n) (A002260 (n + 1))

end

end A081371.P14886142853401981446

namespace A081371

/-- `A184049(n)%A002260(n+1)` -/
def P14886142853401981446.Spec : Prop :=
  ∀ n, P14886142853401981446.a n = A081371 (n + 1)

end A081371

/-! ## A081371.P11577616960459501

`A130301(n+1)%A002260(n+1)`
-/

namespace A081371.P11577616960459501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A130301 (n + 1)) (A002260 (n + 1))

end

end A081371.P11577616960459501

namespace A081371

/-- `A130301(n+1)%A002260(n+1)` -/
def P11577616960459501.Spec : Prop :=
  ∀ n, P11577616960459501.a n = A081371 (n + 1)

end A081371

/-! ## A081371.P15336427395906791671

`A007318(A080036(n))%A002260(n+1)`
-/

namespace A081371.P15336427395906791671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007318 (A080036 n).toNat) (A002260 (n + 1))

end

end A081371.P15336427395906791671

namespace A081371

/-- `A007318(A080036(n))%A002260(n+1)` -/
def P15336427395906791671.Spec : Prop :=
  ∀ n, P15336427395906791671.a n = A081371 (n + 1)

end A081371

/-! ## A081371.P822143695604931505

`A007318(A014132(n+1))%A002260(n+1)`
-/

namespace A081371.P822143695604931505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007318 (A014132 (n + 1)).toNat) (A002260 (n + 1))

end

end A081371.P822143695604931505

namespace A081371

/-- `A007318(A014132(n+1))%A002260(n+1)` -/
def P822143695604931505.Spec : Prop :=
  ∀ n, P822143695604931505.a n = A081371 (n + 1)

end A081371

/-! ## A081371.P668043384085911132

`A007318(A002024(n+1)+n+1)%A002260(n+1)`
-/

namespace A081371.P668043384085911132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007318 (A002024 (n + 1) + (n + 1 : ℤ)).toNat) (A002260 (n + 1))

end

end A081371.P668043384085911132

namespace A081371

/-- `A007318(A002024(n+1)+n+1)%A002260(n+1)` -/
def P668043384085911132.Spec : Prop :=
  ∀ n, P668043384085911132.a n = A081371 (n + 1)

end A081371

/-!
# A081373: Number of values of k, 1 <= k <= n, with phi(k) = phi(n), where phi is Euler totient function, A000010.

The programs for A081373, there is no canonical definition to state claims against.
-/

/-! ## A081373.P13335520588234432064

`A303757(1+n)+char[1]`
-/

namespace A081373.P13335520588234432064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303757 (1 + n) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A081373.P13335520588234432064

/-! ## A081373.P17670526352375389225

`A319989(2*(1+n))+char[1]`
-/

namespace A081373.P17670526352375389225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319989 (2 * (1 + n)) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A081373.P17670526352375389225

/-! ## A081373.P18050140766509106248

`A303757(1+C(2, n²)+n)`
-/

namespace A081373.P18050140766509106248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303757 (1 + (Nat.choose 2 (n ^ 2) + n))

end

end A081373.P18050140766509106248

/-! ## A081373.P10155211989511342543

`A303757(n+1)*A373565(n)`
-/

namespace A081373.P10155211989511342543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303757 (n + 1) * A373565 n

end

end A081373.P10155211989511342543

/-! ## A081373.P7005903981572497223

`lcm(A286299(n), A303757(n+1))`
-/

namespace A081373.P7005903981572497223
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A286299 n) (A303757 (n + 1))

end

end A081373.P7005903981572497223

/-! ## A081373.P11660720511262089549

`(A063524(n)+1)*A303757(n+1)`
-/

namespace A081373.P11660720511262089549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A063524 n + 1) * A303757 (n + 1)

end

end A081373.P11660720511262089549

/-! ## A081373.P9212263159546365953

`A303756(n+1)+A303757(n+1)-A303758(n+1)`
-/

namespace A081373.P9212263159546365953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303756 (n + 1) + (A303757 (n + 1) - A303758 (n + 1))

end

end A081373.P9212263159546365953

/-! ## A081373.P5885319640527207141

`A303756(A303756(n+1)/A303758(n+1))*A303757(n+1)`
-/

namespace A081373.P5885319640527207141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303756 (SequenceMachineLib.roundAway ((A303756 (n + 1) : ℚ) / (A303758 (n + 1) : ℚ))).toNat * A303757 (n + 1)

end

end A081373.P5885319640527207141

/-! ## A081373.P13541423996757223892

`A286299(n²)*A303757(n+1)`
-/

namespace A081373.P13541423996757223892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286299 (n ^ 2) * A303757 (n + 1)

end

end A081373.P13541423996757223892

/-!
# A081374: Size of "uniform" Hamming covers of distance 1, that is, Hamming covers in which all vectors of equal weight are treated the same, included or excluded from the cover together.

The programs for A081374, the canonical program `A081374.P9606731641529379562` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081374 has offset 1).

The definition of A081374 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081374.P11141847075548046493

`ogf((1-2x^2+2x^3)/(1-2x+x^3-2x^4))`
-/

namespace A081374.P11141847075548046493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 2] [1, -2, 0, 1, -2] n

end

end A081374.P11141847075548046493

namespace A081374

/-- `ogf((1-2x^2+2x^3)/(1-2x+x^3-2x^4))` -/
def P11141847075548046493.Spec : Prop :=
  ∀ n, P11141847075548046493.a n = A081374 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11141847075548046493.correct : P11141847075548046493.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A081374, Nat.add_sub_cancel, A081374.P11141847075548046493.a, A081374.P9606731641529379562.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A081374

/-! ## A081374.P9606731641529379562

`2*a(n-1)-a(n-3)+2*a(n-4)` with `a(0)=1, a(1)=2, a(2)=2, a(3)=5`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A081374

/-- `2*a(n-1)-a(n-3)+2*a(n-4)` -/
def P9606731641529379562.Spec : Prop :=
  ∀ n, P9606731641529379562.a n = A081374 (n + 1)

theorem P9606731641529379562.correct : P9606731641529379562.Spec := by
  intro n
  simp only [A081374, Nat.add_sub_cancel]

end A081374

/-! ## A081374.P15785893354175224683

`abs(char[3*n]+∑[(-2)^n]-1)`
-/

namespace A081374.P15785893354175224683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + ∑ j ∈ Finset.range (n + 1), f2 j - 1|

end

end A081374.P15785893354175224683

namespace A081374

/-- `abs(char[3*n]+∑[(-2)^n]-1)` -/
def P15785893354175224683.Spec : Prop :=
  ∀ n, P15785893354175224683.a n = A081374 (n + 1)

end A081374

/-! ## A081374.P13868694047074896563

`2^n-A242563(n)`
-/

namespace A081374.P13868694047074896563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A242563 n

end

end A081374.P13868694047074896563

namespace A081374

/-- `2^n-A242563(n)` -/
def P13868694047074896563.Spec : Prop :=
  ∀ n, P13868694047074896563.a n = A081374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13868694047074896563.correct : P13868694047074896563.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081374] [A081374.P13868694047074896563.a, A081374.P9606731641529379562.a] [A242563, A242563.P102746207598133428.a]

end A081374

/-! ## A081374.P94361952161670625

`A111286(n)-a(n-3)` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A081374.P94361952161670625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  A111286 n - a (n - 3)

end

end A081374.P94361952161670625

namespace A081374

/-- `A111286(n)-a(n-3)` -/
def P94361952161670625.Spec : Prop :=
  ∀ n, P94361952161670625.a n = A081374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P94361952161670625.correct : P94361952161670625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081374] [A081374.P94361952161670625.a, A081374.P9606731641529379562.a] [A111286, A111286.P3549598627187142190.a]

end A081374

/-! ## A081374.P5258297170592716180

`A130755(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A081374.P5258297170592716180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A130755 (n - 1) - a (n - 1)

end

end A081374.P5258297170592716180

namespace A081374

/-- `A130755(n-1)-a(n-1)` -/
def P5258297170592716180.Spec : Prop :=
  ∀ n, P5258297170592716180.a n = A081374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5258297170592716180.correct : P5258297170592716180.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081374] [A081374.P5258297170592716180.a, A081374.P9606731641529379562.a] [A130755, A130755.P8640777015960531994.a, A128834, A128834.P4430347604004376390.a]

end A081374

/-! ## A081374.P9075642362926864465

`A282153(n)+2-a(n-1)` with `a(0)=1`
-/

namespace A081374.P9075642362926864465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A282153 n + (2 - a (n - 1))

end

end A081374.P9075642362926864465

namespace A081374

/-- `A282153(n)+2-a(n-1)` -/
def P9075642362926864465.Spec : Prop :=
  ∀ n, P9075642362926864465.a n = A081374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9075642362926864465.correct : P9075642362926864465.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081374] [A081374.P9075642362926864465.a, A081374.P9606731641529379562.a] [A282153, A282153.P8643181389126550243.a]

end A081374

/-! ## A081374.P18251783516493075152

`A133684(A047268(n+2))`
-/

namespace A081374.P18251783516493075152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133684 (A047268 (n + 2)).toNat

end

end A081374.P18251783516493075152

namespace A081374

/-- `A133684(A047268(n+2))` -/
def P18251783516493075152.Spec : Prop :=
  ∀ n, P18251783516493075152.a n = A081374 (n + 1)

end A081374

/-! ## A081374.P2669327087322501755

`A024493(n)+A001045(n)`
-/

namespace A081374.P2669327087322501755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024493 n + A001045 n

end

end A081374.P2669327087322501755

namespace A081374

/-- `A024493(n)+A001045(n)` -/
def P2669327087322501755.Spec : Prop :=
  ∀ n, P2669327087322501755.a n = A081374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2669327087322501755.correct : P2669327087322501755.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081374] [A081374.P2669327087322501755.a, A081374.P9606731641529379562.a] [A001045, A001045.P7867134490160464591.a, A024493, A024493.P11628047555256374901.a]

end A081374

/-! ## A081374.P1724354142914951927

`A128209(n)+A111927(n)`
-/

namespace A081374.P1724354142914951927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128209 n + A111927 n

end

end A081374.P1724354142914951927

namespace A081374

/-- `A128209(n)+A111927(n)` -/
def P1724354142914951927.Spec : Prop :=
  ∀ n, P1724354142914951927.a n = A081374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1724354142914951927.correct : P1724354142914951927.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081374] [A081374.P1724354142914951927.a, A081374.P9606731641529379562.a] [A111927, A111927.P10072642251601227799.a, A128209, A128209.P17254602738778112197.a]

end A081374

/-! ## A081374.P14526749544547744028

`A166249(n)+A131708(n)`
-/

namespace A081374.P14526749544547744028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166249 n + A131708 n

end

end A081374.P14526749544547744028

namespace A081374

/-- `A166249(n)+A131708(n)` -/
def P14526749544547744028.Spec : Prop :=
  ∀ n, P14526749544547744028.a n = A081374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14526749544547744028.correct : P14526749544547744028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081374] [A081374.P14526749544547744028.a, A081374.P9606731641529379562.a] [A131708, A131708.P14691691622728672737.a, A166249, A166249.P2064107582142863584.a]

end A081374

/-! ## A081374.P16514076454125241281

`A001045(n)+Δ[A131708(n)]`
-/

namespace A081374.P16514076454125241281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131708 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 n + (f1 (n + 1) - f1 n)

end

end A081374.P16514076454125241281

namespace A081374

/-- `A001045(n)+Δ[A131708(n)]` -/
def P16514076454125241281.Spec : Prop :=
  ∀ n, P16514076454125241281.a n = A081374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16514076454125241281.correct : P16514076454125241281.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081374] [A081374.P16514076454125241281.f1, A081374.P16514076454125241281.a, A081374.P9606731641529379562.a] [A001045, A001045.P7867134490160464591.a, A131708, A131708.P14691691622728672737.a]

end A081374

/-! ## A081374.P2391066657164611206

`A092220(n)+A001045(n+1)`
-/

namespace A081374.P2391066657164611206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092220 n + A001045 (n + 1)

end

end A081374.P2391066657164611206

namespace A081374

/-- `A092220(n)+A001045(n+1)` -/
def P2391066657164611206.Spec : Prop :=
  ∀ n, P2391066657164611206.a n = A081374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2391066657164611206.correct : P2391066657164611206.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081374] [A081374.P2391066657164611206.a, A081374.P9606731641529379562.a] [A001045, A001045.P7867134490160464591.a, A092220, A092220.P1259677112071512461.a]

end A081374

/-! ## A081374.P4395448591852426598

`A001045(n)+A111927(n)+1`
-/

namespace A081374.P4395448591852426598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 n + (A111927 n + 1)

end

end A081374.P4395448591852426598

namespace A081374

/-- `A001045(n)+A111927(n)+1` -/
def P4395448591852426598.Spec : Prop :=
  ∀ n, P4395448591852426598.a n = A081374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4395448591852426598.correct : P4395448591852426598.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081374] [A081374.P4395448591852426598.a, A081374.P9606731641529379562.a] [A001045, A001045.P7867134490160464591.a, A111927, A111927.P10072642251601227799.a]

end A081374

/-! ## A081374.P11424967278301174929

`A131531(n+2)+A130781(n)`
-/

namespace A081374.P11424967278301174929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131531 (n + 2) + A130781 n

end

end A081374.P11424967278301174929

namespace A081374

/-- `A131531(n+2)+A130781(n)` -/
def P11424967278301174929.Spec : Prop :=
  ∀ n, P11424967278301174929.a n = A081374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11424967278301174929.correct : P11424967278301174929.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081374] [A081374.P11424967278301174929.a, A081374.P9606731641529379562.a] [A130781, A130781.P10015965005139993821.a, A131531, A131531.P448822105028567874.a]

end A081374

/-! ## A081374.P19982310712816799

`A132780(n)+A131090(n+2)`
-/

namespace A081374.P19982310712816799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132780 n + A131090 (n + 2)

end

end A081374.P19982310712816799

namespace A081374

/-- `A132780(n)+A131090(n+2)` -/
def P19982310712816799.Spec : Prop :=
  ∀ n, P19982310712816799.a n = A081374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P19982310712816799.correct : P19982310712816799.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081374] [A081374.P19982310712816799.a, A081374.P9606731641529379562.a] [A131090, A131090.P7320947114519578557.a, A132780, A132780.P3576130223302706761.a, A131666, A131666.P17333934829367052369.a]

end A081374

/-! ## A081374.P7667328985010892869

`∑[A024493(n)]-A131531(n+1)`
-/

namespace A081374.P7667328985010892869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024493 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A131531 (n + 1)

end

end A081374.P7667328985010892869

namespace A081374

/-- `∑[A024493(n)]-A131531(n+1)` -/
def P7667328985010892869.Spec : Prop :=
  ∀ n, P7667328985010892869.a n = A081374 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7667328985010892869.correct : P7667328985010892869.Spec := by
  sequence_tactic Tactics.window7_closers_references [A081374] [A081374.P7667328985010892869.f1, A081374.P7667328985010892869.a, A081374.P9606731641529379562.a] [A024493, A024493.P11628047555256374901.a, A131531, A131531.P448822105028567874.a]

end A081374

/-! ## A081374.P12084171399013628812

`A130151(n+1)+A024495(n+1)`
-/

namespace A081374.P12084171399013628812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130151 (n + 1) + A024495 (n + 1)

end

end A081374.P12084171399013628812

namespace A081374

/-- `A130151(n+1)+A024495(n+1)` -/
def P12084171399013628812.Spec : Prop :=
  ∀ n, P12084171399013628812.a n = A081374 (n + 1)

end A081374

/-! ## A081374.P1767161301524631319

`A242563(n+1)+A010892(n+1)`
-/

namespace A081374.P1767161301524631319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242563 (n + 1) + A010892 (n + 1)

end

end A081374.P1767161301524631319

namespace A081374

/-- `A242563(n+1)+A010892(n+1)` -/
def P1767161301524631319.Spec : Prop :=
  ∀ n, P1767161301524631319.a n = A081374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1767161301524631319.correct : P1767161301524631319.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081374] [A081374.P1767161301524631319.a, A081374.P9606731641529379562.a] [A010892, A010892.P4802983290749115514.a, A242563, A242563.P102746207598133428.a]

end A081374

/-! ## A081374.P398683821054728215

`A132780(n+1)+A131666(n+1)`
-/

namespace A081374.P398683821054728215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132780 (n + 1) + A131666 (n + 1)

end

end A081374.P398683821054728215

namespace A081374

/-- `A132780(n+1)+A131666(n+1)` -/
def P398683821054728215.Spec : Prop :=
  ∀ n, P398683821054728215.a n = A081374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P398683821054728215.correct : P398683821054728215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081374] [A081374.P398683821054728215.a, A081374.P9606731641529379562.a] [A131666, A131666.P17333934829367052369.a, A132780, A132780.P3576130223302706761.a]

end A081374

/-!
# A081375: a(n) is the least number k such that A081373(k) = n.

The programs for A081375, there is no canonical definition to state claims against.
-/

/-! ## A081375.P6712743208146388403

`fp[A081373(n+1)]+1`
-/

namespace A081375.P6712743208146388403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081373 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A081375.P6712743208146388403

/-! ## A081375.P18177018972190053933

`record[(n+1)/A303777(n+1)]`
-/

namespace A081375.P18177018972190053933
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A303777 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081375.P18177018972190053933

/-! ## A081375.P10873789663176255409

`eq[1, A303777(n+1)]+1`
-/

namespace A081375.P10873789663176255409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303777 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081375.P10873789663176255409

/-! ## A081375.P13183342532392273355

`fp[A365742(n+1)]+1`
-/

namespace A081375.P13183342532392273355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365742 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A081375.P13183342532392273355

/-! ## A081375.P4419822067207812308

`lt[A039228(A303777(n+1)²), 1]+1`
-/

namespace A081375.P4419822067207812308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039228 (A303777 (n + 1) ^ 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A081375.P4419822067207812308

/-!
# A081376: a(n) is the least number such that A067003(a(n)) = n.

The programs for A081376, there is no canonical definition to state claims against.
-/

/-! ## A081376.P566049622748824424

`fp[A067003(n+1)]+1`
-/

namespace A081376.P566049622748824424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067003 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A081376.P566049622748824424

/-! ## A081376.P3132237268257384231

`fo[A334655(n+1)]+1`
-/

namespace A081376.P3132237268257384231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334655 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A081376.P3132237268257384231

/-! ## A081376.P7374422538894113009

`A246655(n+1)-A016389(A001962(n+1))`
-/

namespace A081376.P7374422538894113009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (n + 1) - A016389 (A001962 (n + 1)).toNat

end

end A081376.P7374422538894113009

/-! ## A081376.P1489179916141934192

`A326645(n+1)+A010815(A299265(n))`
-/

namespace A081376.P1489179916141934192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326645 (n + 1) + A010815 (A299265 n).toNat

end

end A081376.P1489179916141934192

/-! ## A081376.P13632055410038117824

`A326645(n+1)+A106459(A213392(n))`
-/

namespace A081376.P13632055410038117824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326645 (n + 1) + A106459 (A213392 n).toNat

end

end A081376.P13632055410038117824

/-!
# A081377: Numbers k such that the set of prime divisors of phi(k) is equal to the set of prime divisors of sigma(k).

The programs for A081377, there is no canonical definition to state claims against.
-/

/-! ## A081377.P13895863692760996875

`A076533(A076564(n+1)%A014886(n+1))`
-/

namespace A081377.P13895863692760996875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076533 (Int.tmod (A076564 (n + 1)) (A014886 (n + 1))).toNat

end

end A081377.P13895863692760996875

/-! ## A081377.P12777441050932100996

`A076533(A076564(n+1))^A069293(n+1)^((2*n)%5)`
-/

namespace A081377.P12777441050932100996
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076533 (A076564 (n + 1)).toNat : ℚ) ^ (A069293 (n + 1) ^ (2 * n % 5) : ℤ)

end

end A081377.P12777441050932100996

/-!
# A081381: Numbers n such that n and tau(n) = A000005(n) have the same prime factors (ignoring multiplicity).

The programs for A081381, there is no canonical definition to state claims against.
-/

/-! ## A081381.P8737291542885979023

`∪[A235524(1+n), A235525(n+1)]`
-/

namespace A081381.P8737291542885979023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235524 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235525 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A081381.P8737291542885979023

/-! ## A081381.P2968269545825113025

`eq[A007947(A000005(n+1)), A007947(n+1)]+1`
-/

namespace A081381.P2968269545825113025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A000005 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A081381.P2968269545825113025

/-! ## A081381.P10035687391398471167

`∩[A120736(n+1), A120737(n+1)]`
-/

namespace A081381.P10035687391398471167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120736 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120737 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A081381.P10035687391398471167

/-! ## A081381.P10342846164750257117

`eq[A076618(A000005(n+1)), A076618(n+1)]+1`
-/

namespace A081381.P10342846164750257117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076618 (A000005 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076618 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A081381.P10342846164750257117

/-!
# A081382: a(1) = 1, for n > 1 a(n) = Min{x > n, A008472(x) = A008472(n)}.

The programs for A081382, there is no canonical definition to state claims against.
-/

/-! ## A081382.P10585855662017394966

`A065642(n+1)%A039678(A003477(n))`
-/

namespace A081382.P10585855662017394966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065642 (n + 1)) (A039678 (A003477 n).toNat)

end

end A081382.P10585855662017394966

/-!
# A081383: Least x = a(n) such that number of common prime factors (ignoring multiplicity) of sigma(x) = A000203(x) and phi(x) = A000010(x) equals n.

The programs for A081383, there is no canonical definition to state claims against.
-/

/-! ## A081383.P16923896082783033574

`A222713(A002110(n+1))`
-/

namespace A081383.P16923896082783033574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222713 (A002110 (n + 1)).toNat

end

end A081383.P16923896082783033574

/-!
# A081386: Number of unitary prime divisors of central binomial coefficient, C(2n,n) = A000984(n), i.e., number of those prime factors in C(2n,n), whose exponent equals one.

The programs for A081386, the canonical program `A081386.P2869296504086485854` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081386 has offset 1).

The definition of A081386 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081386.P2869296504086485854

`A056173(2*(1+n))`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A081386

/-- `A056173(2*(1+n))` -/
def P2869296504086485854.Spec : Prop :=
  ∀ n, P2869296504086485854.a n = A081386 (n + 1)

theorem P2869296504086485854.correct : P2869296504086485854.Spec := by
  intro n
  simp only [A081386, Nat.add_sub_cancel]

end A081386

/-! ## A081386.P3252601675789047884

`A067434(n+1)-A081387(n+1)`
-/

namespace A081386.P3252601675789047884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067434 (n + 1) - A081387 (n + 1)

end

end A081386.P3252601675789047884

namespace A081386

/-- `A067434(n+1)-A081387(n+1)` -/
def P3252601675789047884.Spec : Prop :=
  ∀ n, P3252601675789047884.a n = A081386 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3252601675789047884.correct : P3252601675789047884.Spec := by
  intro n
  simp only [A081386, Nat.add_sub_cancel, A081386.P3252601675789047884.a, A081386.P2869296504086485854.a, A056173, A056173.P15098762460861555107.a, A067434, A067434.P13929793644750032362.a, A081387, A081387.P309949724392534057.a, A001405, A001405.P5205018418992951678.a, A056169, A056169.P17430176249366647977.a, A056175, A056175.P9200230780470454519.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A055231, A055231.P8962300905713718501.a, A056057, A056057.P2194597549001614042.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008833, A008833.P11016767941717339701.f1, A008833.P11016767941717339701.a, A071773, A071773.P10551485978970375506.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081386

/-! ## A081386.P14327831455697947178

`A034973(2*(n+1))-A081387(n+1)`
-/

namespace A081386.P14327831455697947178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034973 (2 * (n + 1)) - A081387 (n + 1)

end

end A081386.P14327831455697947178

namespace A081386

/-- `A034973(2*(n+1))-A081387(n+1)` -/
def P14327831455697947178.Spec : Prop :=
  ∀ n, P14327831455697947178.a n = A081386 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14327831455697947178.correct : P14327831455697947178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081386] [A081386.P14327831455697947178.a, A081386.P2869296504086485854.a] [A034973, A034973.P13183467347955174180.a, A056173, A056173.P15098762460861555107.a, A081387, A081387.P309949724392534057.a, A001405, A001405.P5205018418992951678.a, A056169, A056169.P17430176249366647977.a, A056175, A056175.P9200230780470454519.a, A067434, A067434.P13929793644750032362.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A055231, A055231.P8962300905713718501.a, A056057, A056057.P2194597549001614042.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008833, A008833.P11016767941717339701.f1, A008833.P11016767941717339701.a, A071773, A071773.P10551485978970375506.a]

end A081386

/-! ## A081386.P2250050656282992048

`A034973(2*(n+1))-A056175(2*(n+1))`
-/

namespace A081386.P2250050656282992048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034973 (2 * (n + 1)) - A056175 (2 * (n + 1))

end

end A081386.P2250050656282992048

namespace A081386

/-- `A034973(2*(n+1))-A056175(2*(n+1))` -/
def P2250050656282992048.Spec : Prop :=
  ∀ n, P2250050656282992048.a n = A081386 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2250050656282992048.correct : P2250050656282992048.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081386] [A081386.P2250050656282992048.a, A081386.P2869296504086485854.a] [A034973, A034973.P13183467347955174180.a, A056173, A056173.P15098762460861555107.a, A056175, A056175.P9200230780470454519.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A001405, A001405.P5205018418992951678.a, A056057, A056057.P2194597549001614042.a, A056169, A056169.P17430176249366647977.a, A008833, A008833.P11016767941717339701.f1, A008833.P11016767941717339701.a, A055231, A055231.P8962300905713718501.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A071773, A071773.P10551485978970375506.a]

end A081386

/-! ## A081386.P9369624799420041992

`log2(A056673(2*(n+1)))`
-/

namespace A081386.P9369624799420041992
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A056673 (2 * (n + 1)) : ℝ)

end

end A081386.P9369624799420041992

namespace A081386

/-- `log2(A056673(2*(n+1)))` -/
def P9369624799420041992.Spec : Prop :=
  ∀ n, P9369624799420041992.a n = (A081386 (n + 1) : ℝ)

end A081386

/-! ## A081386.P9616968007601345464

`val(A056673(2*n+2), 2)`
-/

namespace A081386.P9616968007601345464
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A056673 (2 * n + 2)).toNat 2

end

end A081386.P9616968007601345464

namespace A081386

/-- `val(A056673(2*n+2), 2)` -/
def P9616968007601345464.Spec : Prop :=
  ∀ n, (P9616968007601345464.a n : ℤ) = A081386 (n + 1)

end A081386

/-! ## A081386.P12054605115700016901

`log2(A039593(2*(n+1)))-A056175(2*(n+1))`
-/

namespace A081386.P12054605115700016901
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A039593 (2 * (n + 1)) : ℝ) - (A056175 (2 * (n + 1)) : ℝ)

end

end A081386.P12054605115700016901

namespace A081386

/-- `log2(A039593(2*(n+1)))-A056175(2*(n+1))` -/
def P12054605115700016901.Spec : Prop :=
  ∀ n, P12054605115700016901.a n = (A081386 (n + 1) : ℝ)

end A081386

/-! ## A081386.P16762590057017872841

`A182910(2*(1+n))`
-/

namespace A081386.P16762590057017872841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182910 (2 * (1 + n))

end

end A081386.P16762590057017872841

namespace A081386

/-- `A182910(2*(1+n))` -/
def P16762590057017872841.Spec : Prop :=
  ∀ n, P16762590057017872841.a n = A081386 (n + 1)

end A081386

/-!
# A081387: Number of non-unitary prime divisors of central binomial coefficient, C(2n,n) = A000984(n), i.e., number of prime factors in C(2n,n) whose exponent is greater than one.

The programs for A081387, the canonical program `A081387.P309949724392534057` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081387 has offset 1).

The definition of A081387 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067434, A081386, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A081387.P309949724392534057

`A067434(n+1)-A081386(n+1)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A081387

/-- `A067434(n+1)-A081386(n+1)` -/
def P309949724392534057.Spec : Prop :=
  ∀ n, P309949724392534057.a n = A081387 (n + 1)

theorem P309949724392534057.correct : P309949724392534057.Spec := by
  intro n
  simp only [A081387, Nat.add_sub_cancel]

end A081387

/-! ## A081387.P9170220327177085846

`A056175(2*(1+n))`
-/

namespace A081387.P9170220327177085846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056175 (2 * (1 + n))

end

end A081387.P9170220327177085846

namespace A081387

/-- `A056175(2*(1+n))` -/
def P9170220327177085846.Spec : Prop :=
  ∀ n, P9170220327177085846.a n = A081387 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9170220327177085846.correct : P9170220327177085846.Spec := by
  intro n
  simp only [A081387, Nat.add_sub_cancel, A081387.P9170220327177085846.a, A081387.P309949724392534057.a, A056175, A056175.P9200230780470454519.a, A067434, A067434.P13929793644750032362.a, A081386, A081386.P2869296504086485854.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A056057, A056057.P2194597549001614042.a, A056173, A056173.P15098762460861555107.a, A001405, A001405.P5205018418992951678.a, A008833, A008833.P11016767941717339701.f1, A008833.P11016767941717339701.a, A056169, A056169.P17430176249366647977.a, A055231, A055231.P8962300905713718501.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A081387

/-! ## A081387.P9085877907887621862

`A034973(2*(n+1))-A056173(2*(n+1))`
-/

namespace A081387.P9085877907887621862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034973 (2 * (n + 1)) - A056173 (2 * (n + 1))

end

end A081387.P9085877907887621862

namespace A081387

/-- `A034973(2*(n+1))-A056173(2*(n+1))` -/
def P9085877907887621862.Spec : Prop :=
  ∀ n, P9085877907887621862.a n = A081387 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9085877907887621862.correct : P9085877907887621862.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081387] [A081387.P9085877907887621862.a, A081387.P309949724392534057.a] [A034973, A034973.P13183467347955174180.a, A056173, A056173.P15098762460861555107.a, A067434, A067434.P13929793644750032362.a, A081386, A081386.P2869296504086485854.a, A001405, A001405.P5205018418992951678.a, A056169, A056169.P17430176249366647977.a, A056175, A056175.P9200230780470454519.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A055231, A055231.P8962300905713718501.a, A056057, A056057.P2194597549001614042.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008833, A008833.P11016767941717339701.f1, A008833.P11016767941717339701.a, A071773, A071773.P10551485978970375506.a]

end A081387

/-! ## A081387.P11882420013202048857

`∑{p}[A056056(2*(n+1)), A001222(#)]`
-/

namespace A081387.P11882420013202048857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056056 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 p

end

end A081387.P11882420013202048857

namespace A081387

/-- `∑{p}[A056056(2*(n+1)), A001222(#)]` -/
def P11882420013202048857.Spec : Prop :=
  ∀ n, P11882420013202048857.a n = A081387 (n + 1)

end A081387

/-! ## A081387.P6593705559056418257

`∑{p}[A292441(n+1), A292441(val(#, 2))]`
-/

namespace A081387.P6593705559056418257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292441 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A292441 (SequenceMachineLib.valuation p 2)

end

end A081387.P6593705559056418257

namespace A081387

/-- `∑{p}[A292441(n+1), A292441(val(#, 2))]` -/
def P6593705559056418257.Spec : Prop :=
  ∀ n, P6593705559056418257.a n = A081387 (n + 1)

end A081387

/-! ## A081387.P430691630804744110

`∑{p}[A292441(n+1), A292441(A341793(#))]`
-/

namespace A081387.P430691630804744110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292441 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A292441 (A341793 (p + 10)).toNat

end

end A081387.P430691630804744110

namespace A081387

/-- `∑{p}[A292441(n+1), A292441(A341793(#))]` -/
def P430691630804744110.Spec : Prop :=
  ∀ n, P430691630804744110.a n = A081387 (n + 1)

end A081387

/-! ## A081387.P3096261534811249062

`A001221(A292441(n+1))`
-/

namespace A081387.P3096261534811249062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A292441 (n + 1)).toNat

end

end A081387.P3096261534811249062

namespace A081387

/-- `A001221(A292441(n+1))` -/
def P3096261534811249062.Spec : Prop :=
  ∀ n, P3096261534811249062.a n = A081387 (n + 1)

end A081387

/-! ## A081387.P7098189343311728570

`∑{p}[A056057(2*(n+1)), A056057(#)]`
-/

namespace A081387.P7098189343311728570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056057 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A056057 p

end

end A081387.P7098189343311728570

namespace A081387

/-- `∑{p}[A056057(2*(n+1)), A056057(#)]` -/
def P7098189343311728570.Spec : Prop :=
  ∀ n, P7098189343311728570.a n = A081387 (n + 1)

end A081387

/-!
# A081388: Number of unitary prime divisors of the n-th Catalan number.

The programs for A081388, there is no canonical definition to state claims against.
-/

/-! ## A081388.P10940223916191405913

`A080405(n+1)-A081389(n+1)`
-/

namespace A081388.P10940223916191405913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080405 (n + 1) - A081389 (n + 1)

end

end A081388.P10940223916191405913

/-! ## A081388.P12997195721382107211

`A080405(n+1)-∑{e}[A170829(n+1), A007599(#)]`
-/

namespace A081388.P12997195721382107211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170829 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080405 (n + 1) - ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A007599 (Nat.factorization (f1 n).natAbs p)

end

end A081388.P12997195721382107211

/-! ## A081388.P5748484813665741702

`A334591(A173261(n+5)*A173285(n))`
-/

namespace A081388.P5748484813665741702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334591 (A173261 (n + 5) * A173285 n).toNat

end

end A081388.P5748484813665741702

/-! ## A081388.P736645822094367859

`A182850(A002995(n)+A001611(n))`
-/

namespace A081388.P736645822094367859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182850 (A002995 n + A001611 n).toNat

end

end A081388.P736645822094367859

/-! ## A081388.P9743432508063430965

`A001221(A133263(n)*A193147(n))`
-/

namespace A081388.P9743432508063430965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A133263 n * A193147 n).toNat

end

end A081388.P9743432508063430965

/-!
# A081389: Number of non-unitary prime divisors of Catalan numbers, i.e., number of those prime factors whose exponent is greater than one.

The programs for A081389, there is no canonical definition to state claims against.
-/

/-! ## A081389.P312676815828399898

`A080405(1+n)-A081388(n+1)`
-/

namespace A081389.P312676815828399898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080405 (1 + n) - A081388 (n + 1)

end

end A081389.P312676815828399898

/-! ## A081389.P13732124841255180323

`∑{e}[A170829(n+1), A001221(#)]`
-/

namespace A081389.P13732124841255180323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170829 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001221 (Nat.factorization (f1 n).natAbs p)

end

end A081389.P13732124841255180323

/-! ## A081389.P518036059815272445

`∑{e}[A170829(n+1), A007599(#)]`
-/

namespace A081389.P518036059815272445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170829 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A007599 (Nat.factorization (f1 n).natAbs p)

end

end A081389.P518036059815272445

/-! ## A081389.P9126954346590047636

`∑{e}[A170829(n+1), #-A000045(#)]`
-/

namespace A081389.P9126954346590047636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170829 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, ((Nat.factorization (f1 n).natAbs p : ℤ) - A000045 (Nat.factorization (f1 n).natAbs p))

end

end A081389.P9126954346590047636

/-! ## A081389.P14619969363903622133

`∑{e}[A170829(n+1), A000005(A000005(#))-1]`
-/

namespace A081389.P14619969363903622133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170829 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, (A000005 (A000005 (Nat.factorization (f1 n).natAbs p)).toNat - 1)

end

end A081389.P14619969363903622133

/-!
# A081390: Number k such that the k-th Catalan number has only one non-unitary prime divisor; all the other prime divisors have exponent one.

The programs for A081390, there is no canonical definition to state claims against.
-/

/-! ## A081390.P9216456256625438241

`eq[1, A081389(n+1)]+1`
-/

namespace A081390.P9216456256625438241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081389 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081390.P9216456256625438241

/-! ## A081390.P6714869891330918333

`eq[1, A081389(A028310(n))]`
-/

namespace A081390.P6714869891330918333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081389 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081390.P6714869891330918333

/-! ## A081390.P12072102317041152744

`A020725(eq[1, A081389(n+1)])`
-/

namespace A081390.P12072102317041152744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081389 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A081390.P12072102317041152744

/-! ## A081390.P8754306787092476873

`eq[1, A081389(A233583(n+1))]`
-/

namespace A081390.P8754306787092476873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081389 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081390.P8754306787092476873

/-! ## A081390.P14189796324626582760

`eq[1, A081389(A065033(2*n))]`
-/

namespace A081390.P14189796324626582760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081389 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081390.P14189796324626582760

/-!
# A081391: Numbers k such that the central binomial coefficient C(2*k,k) has only one prime divisor whose exponent exceeds one.

The programs for A081391, there is no canonical definition to state claims against.
-/

/-! ## A081391.P201468337443477057

`eq[1, A081387(n+1)]+1`
-/

namespace A081391.P201468337443477057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081387 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081391.P201468337443477057

/-! ## A081391.P16909240931504823080

`eq[1, A056175(2*(n+1))]+1`
-/

namespace A081391.P16909240931504823080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056175 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081391.P16909240931504823080

/-! ## A081391.P15280070629231355096

`eq[1, A056175(A004277(n))]`
-/

namespace A081391.P15280070629231355096
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056175 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081391.P15280070629231355096

/-! ## A081391.P16319118978851694268

`eq[1, A081387(A028310(n))]`
-/

namespace A081391.P16319118978851694268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081387 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081391.P16319118978851694268

/-! ## A081391.P8143462616615922527

`record[A025480(A081392(n+1))]`
-/

namespace A081391.P8143462616615922527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A081392 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A081391.P8143462616615922527

/-!
# A081392: Numbers k such that the central binomial coefficient C(k, floor(k/2)) has only one prime divisor whose exponent is greater than one.

The programs for A081392, there is no canonical definition to state claims against.
-/

/-! ## A081392.P11880528709836243054

`eq[1, A056175(n+1)]+1`
-/

namespace A081392.P11880528709836243054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056175 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081392.P11880528709836243054

/-! ## A081392.P16887553517237131485

`eq[1, A056175(A028310(n))]`
-/

namespace A081392.P16887553517237131485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056175 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081392.P16887553517237131485

/-! ## A081392.P3092565887302480920

`A020725(eq[1, A056175(n+1)])`
-/

namespace A081392.P3092565887302480920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056175 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A081392.P3092565887302480920

/-! ## A081392.P15664911568750016877

`A326178(eq[1, A056175(n+1)])`
-/

namespace A081392.P15664911568750016877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056175 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A081392.P15664911568750016877

/-! ## A081392.P13943191535514465662

`eq[1, A056175(A004277(n)-n)]`
-/

namespace A081392.P13943191535514465662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056175 (A004277 n - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081392.P13943191535514465662

/-! ## A081392.P12173223531462754597

`eq[2, A053188(a(A056175(n)))]` with `a(0)=1, a(1)=7`
-/

namespace A081392.P12173223531462754597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n f2 =>
  A053188 (f2 (A056175 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081392.P12173223531462754597

/-! ## A081392.P17516613639741441115

`eq[2, A092787(a(A056175(n)))]` with `a(0)=7, a(1)=1`
-/

namespace A081392.P17516613639741441115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [7, 1] fun n f2 =>
  A092787 (f2 (A056175 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081392.P17516613639741441115

/-! ## A081392.P4405985936780026052

`eq[7, A257668(a(A056175(n)))]` with `a(0)=2, a(1)=1`
-/

namespace A081392.P4405985936780026052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f2 =>
  A257668 (f2 (A056175 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081392.P4405985936780026052

/-! ## A081392.P2328326773731551764

`eq[1, A056175(A233583(n+1))]`
-/

namespace A081392.P2328326773731551764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056175 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A081392.P2328326773731551764

/-! ## A081392.P3545625933010705577

`eq[1, A001221(A056056(n+1))]+1`
-/

namespace A081392.P3545625933010705577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A056056 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A081392.P3545625933010705577

/-!
# A081393: a(n) is the smallest k such that number of non-unitary prime divisors of central binomial coefficient, A000984(k) = C(2*k,k) equals n.

The programs for A081393, there is no canonical definition to state claims against.
-/

/-! ## A081393.P17562353278978916067

`ceil(A081394(n)/2)`
-/

namespace A081393.P17562353278978916067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A081394 n : ℚ) / 2⌉

end

end A081393.P17562353278978916067

/-! ## A081393.P1783149549204242854

`round((A081394(n)/2)^(A000040(n+1)%2))`
-/

namespace A081393.P1783149549204242854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((A081394 n : ℚ) / 2) ^ (Int.tmod (A000040 (n + 1)) 2 : ℤ))

end

end A081393.P1783149549204242854

/-! ## A081393.P3915020488010253337

`A065033(A081394(n))`
-/

namespace A081393.P3915020488010253337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A081394 n).toNat

end

end A081393.P3915020488010253337

/-! ## A081393.P17533095745613253994

`A004526(A081394(n)+1)`
-/

namespace A081393.P17533095745613253994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A081394 n + 1).toNat

end

end A081393.P17533095745613253994

/-!
# A081395: a(n) is the smallest value of k such that number of non-unitary prime divisors of k-th Catalan number, A000108(k) = C(2*k,k)/(k+1) equals n.

The programs for A081395, there is no canonical definition to state claims against.
-/

/-! ## A081395.P16955967567843766460

`∑[A308883(∑[A279914(n+1)]-n)]-n`
-/

namespace A081395.P16955967567843766460
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279914 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308883 (∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A081395.P16955967567843766460

/-!
# A081396: Number of common prime factors (ignoring multiplicity) of sigma(n) = A000203(n) and phi(n) = A000010(n).

The programs for A081396, the canonical program `A081396.P571313652877087617` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081396 has offset 1).

The definition of A081396 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A081396.P571313652877087617

`A001221(A009223(n+1))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A081396

/-- `A001221(A009223(n+1))` -/
def P571313652877087617.Spec : Prop :=
  ∀ n, P571313652877087617.a n = A081396 (n + 1)

theorem P571313652877087617.correct : P571313652877087617.Spec := by
  intro n
  simp only [A081396, Nat.add_sub_cancel]

end A081396

/-! ## A081396.P6858456733258108291

`A001221(gcd(A000203(n+1), A000010(n+1)))`
-/

namespace A081396.P6858456733258108291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Int.gcd (A000203 (n + 1)) (A000010 (n + 1)))

end

end A081396.P6858456733258108291

namespace A081396

/-- `A001221(gcd(A000203(n+1), A000010(n+1)))` -/
def P6858456733258108291.Spec : Prop :=
  ∀ n, P6858456733258108291.a n = A081396 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6858456733258108291.correct : P6858456733258108291.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A081396] [A081396.P6858456733258108291.a, A081396.P571313652877087617.a] [A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A009223, A009223.P16138447125390320102.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A081396

/-! ## A081396.P10882319495597282563

`∑{e}[A082055(1+n), #]`
-/

namespace A081396.P10882319495597282563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082055 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A081396.P10882319495597282563

namespace A081396

/-- `∑{e}[A082055(1+n), #]` -/
def P10882319495597282563.Spec : Prop :=
  ∀ n, (P10882319495597282563.a n : ℤ) = A081396 (n + 1)

end A081396

/-! ## A081396.P2429848136323425723

`∑{e}[∏{p}[xor(-1, A009223(n+1))+1, #], #]`
-/

namespace A081396.P2429848136323425723
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-1) (A009223 (n + 1)) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A081396.P2429848136323425723

namespace A081396

/-- `∑{e}[∏{p}[xor(-1, A009223(n+1))+1, #], #]` -/
def P2429848136323425723.Spec : Prop :=
  ∀ n, (P2429848136323425723.a n : ℤ) = A081396 (n + 1)

end A081396

/-! ## A081396.P13689643852420491670

`A001222(A082055(1+n))`
-/

namespace A081396.P13689643852420491670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A082055 (1 + n)).toNat

end

end A081396.P13689643852420491670

namespace A081396

/-- `A001222(A082055(1+n))` -/
def P13689643852420491670.Spec : Prop :=
  ∀ n, P13689643852420491670.a n = A081396 (n + 1)

end A081396

/-! ## A081396.P5055816357919604432

`∑{p}[A009223(n+1), A001222(#)]`
-/

namespace A081396.P5055816357919604432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 p

end

end A081396.P5055816357919604432

namespace A081396

/-- `∑{p}[A009223(n+1), A001222(#)]` -/
def P5055816357919604432.Spec : Prop :=
  ∀ n, P5055816357919604432.a n = A081396 (n + 1)

end A081396

/-! ## A081396.P13817523370809477890

`∑{p}[A009223(n+1), A009223(A009223(#))]`
-/

namespace A081396.P13817523370809477890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A009223 (A009223 p).toNat

end

end A081396.P13817523370809477890

namespace A081396

/-- `∑{p}[A009223(n+1), A009223(A009223(#))]` -/
def P13817523370809477890.Spec : Prop :=
  ∀ n, P13817523370809477890.a n = A081396 (n + 1)

end A081396

/-! ## A081396.P3804101462495557516

`∑{p}[A082055(n+1), A082055(A082055(#))]`
-/

namespace A081396.P3804101462495557516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082055 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A082055 (A082055 p).toNat

end

end A081396.P3804101462495557516

namespace A081396

/-- `∑{p}[A082055(n+1), A082055(A082055(#))]` -/
def P3804101462495557516.Spec : Prop :=
  ∀ n, P3804101462495557516.a n = A081396 (n + 1)

end A081396

/-! ## A081396.P9428563534078356911

`A023394(n+1)%A082064(n+1)`
-/

namespace A081396.P9428563534078356911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023394 (n + 1)) (A082064 (n + 1))

end

end A081396.P9428563534078356911

namespace A081396

/-- `A023394(n+1)%A082064(n+1)` -/
def P9428563534078356911.Spec : Prop :=
  ∀ n, P9428563534078356911.a n = A081396 (n + 1)

end A081396

/-!
# A081399: Bigomega of the n-th Catalan number: a(n) = A001222(A000108(n)).

The programs for A081399, the canonical program `A081399.P317381506345155066` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A081399 has offset 0).

The definition of A081399 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2501 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A081399.P16761290776532659682

`A023816(n)-∑{e}[n+1, #]`
-/

namespace A081399.P16761290776532659682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023816 n - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)

end

end A081399.P16761290776532659682

namespace A081399

/-- `A023816(n)-∑{e}[n+1, #]` -/
def P16761290776532659682.Spec : Prop :=
  ∀ n, P16761290776532659682.a n = A081399 n

end A081399

/-! ## A081399.P14188181099030780086

`A137687(n)+A137686(n)`
-/

namespace A081399.P14188181099030780086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137687 n + A137686 n

end

end A081399.P14188181099030780086

namespace A081399

/-- `A137687(n)+A137686(n)` -/
def P14188181099030780086.Spec : Prop :=
  ∀ n, P14188181099030780086.a n = A081399 n

/-- Found by the tactic `unfold_references`. -/
theorem P14188181099030780086.correct : P14188181099030780086.Spec := by
  intro n
  simp only [A081399, Nat.add_sub_cancel, A081399.P14188181099030780086.a, A081399.P317381506345155066.f1, A081399.P317381506345155066.a, A111284, A111284.P6756907759956307917.a, A137686, A137686.P2137066375668895625.a, A137687, A137687.P10130203708334766371.a, A252736, A252736.P15775683899725067382.a, A080791, A080791.P6131873509789506769.a, A243071, A243071.P12484383641158862297.a, A007814, A007814.P13537437864234730737.a, A036987, A036987.P1789601236562705309.a, A122111, A122111.P18124015185857335041.a, A253566, A253566.P9103107584596957047.a, A001511, A001511.P17146462531039486101.a, A055010, A055010.P5809687151668349460.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A105560, A105560.P10934841406439867276.a, A252464, A252464.P3254356038760733171.a, A253564, A253564.P2152431909121566970.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A081399

/-! ## A081399.P1775716472028612583

`A023816(n)-Δ[A022559(n)]`
-/

namespace A081399.P1775716472028612583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023816 n - (f1 (n + 1) - f1 n)

end

end A081399.P1775716472028612583

namespace A081399

/-- `A023816(n)-Δ[A022559(n)]` -/
def P1775716472028612583.Spec : Prop :=
  ∀ n, P1775716472028612583.a n = A081399 n

end A081399

/-! ## A081399.P12498397452955743476

`A023816(n)-A001222(n+1)`
-/

namespace A081399.P12498397452955743476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023816 n - A001222 (n + 1)

end

end A081399.P12498397452955743476

namespace A081399

/-- `A023816(n)-A001222(n+1)` -/
def P12498397452955743476.Spec : Prop :=
  ∀ n, P12498397452955743476.a n = A081399 n

end A081399

/-! ## A081399.P8436436205770802386

`A023816(n)-log2(A061142(n+1))`
-/

namespace A081399.P8436436205770802386
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A023816 n : ℝ) - Real.logb 2 (A061142 (n + 1) : ℝ)

end

end A081399.P8436436205770802386

namespace A081399

/-- `A023816(n)-log2(A061142(n+1))` -/
def P8436436205770802386.Spec : Prop :=
  ∀ n, P8436436205770802386.a n = (A081399 n : ℝ)

end A081399

/-! ## A081399.P15624378862386914027

`A023816(n)-(A073093(n+1)-1)`
-/

namespace A081399.P15624378862386914027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023816 n - (A073093 (n + 1) - 1)

end

end A081399.P15624378862386914027

namespace A081399

/-- `A023816(n)-(A073093(n+1)-1)` -/
def P15624378862386914027.Spec : Prop :=
  ∀ n, P15624378862386914027.a n = A081399 n

end A081399

/-! ## A081399.P4688213694408909550

`A182921(2*n)-A001222(n+1)`
-/

namespace A081399.P4688213694408909550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182921 (2 * n) - A001222 (n + 1)

end

end A081399.P4688213694408909550

namespace A081399

/-- `A182921(2*n)-A001222(n+1)` -/
def P4688213694408909550.Spec : Prop :=
  ∀ n, P4688213694408909550.a n = A081399 n

end A081399

/-! ## A081399.P10979165468714221608

`A023979(n)-(A023980(n)+A001222(n+1))`
-/

namespace A081399.P10979165468714221608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023979 n - (A023980 n + A001222 (n + 1))

end

end A081399.P10979165468714221608

namespace A081399

/-- `A023979(n)-(A023980(n)+A001222(n+1))` -/
def P10979165468714221608.Spec : Prop :=
  ∀ n, P10979165468714221608.a n = A081399 n

end A081399

/-! ## A081399.P17569693267956669360

`A022559(n)+A023816(n)-A022559(n+1)`
-/

namespace A081399.P17569693267956669360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n + (A023816 n - A022559 (n + 1))

end

end A081399.P17569693267956669360

namespace A081399

/-- `A022559(n)+A023816(n)-A022559(n+1)` -/
def P17569693267956669360.Spec : Prop :=
  ∀ n, P17569693267956669360.a n = A081399 n

end A081399

/-! ## A081399.P490635586992864335

`∑[A001222(A111284(n+1))-A001222(n+1)]`
-/

namespace A081399.P490635586992864335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A111284 (n + 1)).toNat - A001222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A081399.P490635586992864335

namespace A081399

/-- `∑[A001222(A111284(n+1))-A001222(n+1)]` -/
def P490635586992864335.Spec : Prop :=
  ∀ n, P490635586992864335.a n = A081399 n

end A081399

/-! ## A081399.P17247763284032883505

`A048621(2*n+1)-A001222(2*n+1)`
-/

namespace A081399.P17247763284032883505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048621 (2 * n + 1) - A001222 (2 * n + 1)

end

end A081399.P17247763284032883505

namespace A081399

/-- `A048621(2*n+1)-A001222(2*n+1)` -/
def P17247763284032883505.Spec : Prop :=
  ∀ n, P17247763284032883505.a n = A081399 n

end A081399

/-! ## A081399.P10148816281351958942

`A048621(2*n+1)+A022559(2*n)-A022559(2*n+1)`
-/

namespace A081399.P10148816281351958942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048621 (2 * n + 1) + (A022559 (2 * n) - A022559 (2 * n + 1))

end

end A081399.P10148816281351958942

namespace A081399

/-- `A048621(2*n+1)+A022559(2*n)-A022559(2*n+1)` -/
def P10148816281351958942.Spec : Prop :=
  ∀ n, P10148816281351958942.a n = A081399 n

end A081399

/-! ## A081399.P317381506345155066

`∑[A252736(A111284(n+1))-A252736(n+1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A081399

/-- `∑[A252736(A111284(n+1))-A252736(n+1)]` -/
def P317381506345155066.Spec : Prop :=
  ∀ n, P317381506345155066.a n = A081399 n

theorem P317381506345155066.correct : P317381506345155066.Spec := by
  intro n
  simp only [A081399]

end A081399

