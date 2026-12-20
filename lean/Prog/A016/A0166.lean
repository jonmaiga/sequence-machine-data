import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C003
import Seq.B000.C005
import Seq.B000.C024
import Seq.Opaque.C018
import Seq.Opaque.C023
import Tactics.Generated.keepers_merged_references
import Tactics.common_recurrence
import Tactics.generating_function

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A016633: Expansion of g.f. 1/((1-2*x)*(1-11*x)*(1-12*x)).

The programs for A016633, the canonical program `A016633.P13745256763483574386` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016633 has offset 0).

The definition of A016633 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-25x+178x^2-264x^3))` (program `A016633.P13745256763483574386`, by `A016633.P13745256763483574386.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016633.P13745256763483574386

`ogf(1/(1-25x+178x^2-264x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016633

/-- `ogf(1/(1-25x+178x^2-264x^3))` -/
def P13745256763483574386.Spec : Prop :=
  ∀ n, P13745256763483574386.a n = A016633 n

theorem P13745256763483574386.correct : P13745256763483574386.Spec := by
  intro n
  simp only [A016633]

end A016633

/-! ## A016633.P4625797840156236992

`23*a(n-1)-132*a(n-2)+2^n` with `a(0)=1, a(1)=25`
-/

namespace A016633.P4625797840156236992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 25] fun n a =>
  23 * a (n - 1) - 132 * a (n - 2) + (2 ^ n : ℤ)

end

end A016633.P4625797840156236992

namespace A016633

/-- `23*a(n-1)-132*a(n-2)+2^n` -/
def P4625797840156236992.Spec : Prop :=
  ∀ n, P4625797840156236992.a n = A016633 n

/-- Found by the tactic `generating_function`. -/
theorem P4625797840156236992.correct : P4625797840156236992.Spec := by
  sequence_tactic Tactics.generating_function [A016633] [A016633.P4625797840156236992.a, A016633.P13745256763483574386.a] [] {numerator := [1], denominator := [1, -25, 178, -264], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016633

/-! ## A016633.P2755843804550772655

`A016136(n+1)-A016135(n+1)`
-/

namespace A016633.P2755843804550772655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016136 (n + 1) - A016135 (n + 1)

end

end A016633.P2755843804550772655

namespace A016633

/-- `A016136(n+1)-A016135(n+1)` -/
def P2755843804550772655.Spec : Prop :=
  ∀ n, P2755843804550772655.a n = A016633 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2755843804550772655.correct : P2755843804550772655.Spec := by
  sequence_tactic Tactics.common_recurrence [A016633] [A016633.P2755843804550772655.a, A016633.P13745256763483574386.a] [A016135, A016135.P11266976335477864340.a, A016136, A016136.P1139936891097867026.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 178, -264], common := [1, -25, 178, -264], part := [1, -25, 178, -264], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1], [1, -13, 22], [1, -12], 1, 0, []], [[1], [1, -14, 24], [1, -11], 1, 0, []]]}

end A016633

/-! ## A016633.P857050380458421140

`(648*12^n+2^(n+1)-5*11^(n+2))/45`
-/

namespace A016633.P857050380458421140
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((648 * 12 ^ n + 2 ^ (n + 1) : ℤ) - (5 * 11 ^ (n + 2) : ℤ) : ℚ) / 45

end

end A016633.P857050380458421140

namespace A016633

/-- `(648*12^n+2^(n+1)-5*11^(n+2))/45` -/
def P857050380458421140.Spec : Prop :=
  ∀ n, P857050380458421140.a n = (A016633 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P857050380458421140.correct : P857050380458421140.Spec := by
  sequence_tactic Tactics.generating_function [A016633] [A016633.P857050380458421140.a, A016633.P13745256763483574386.a] [] {numerator := [1], denominator := [1, -25, 178, -264], expansion := "canonical", features := ["zpow"]}

end A016633

/-! ## A016633.P9915652166086759198

`A139740(n+1)/9+12*a(n-1)` with `a(0)=1`
-/

namespace A016633.P9915652166086759198
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A139740 (n + 1) : ℚ) / 9 + 12 * a (n - 1)

end

end A016633.P9915652166086759198

namespace A016633

/-- `A139740(n+1)/9+12*a(n-1)` -/
def P9915652166086759198.Spec : Prop :=
  ∀ n, P9915652166086759198.a n = (A016633 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9915652166086759198.correct : P9915652166086759198.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016633] [A016633.P9915652166086759198.a, A016633.P13745256763483574386.a] [A139740, A139740.P17446501700137771525.a]

end A016633

/-! ## A016633.P6547488161586371271

`A016197(n+1)+a(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A016633.P6547488161586371271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016197 (n + 1) + a (n - 1) + a (n - 1)

end

end A016633.P6547488161586371271

namespace A016633

/-- `A016197(n+1)+a(n-1)+a(n-1)` -/
def P6547488161586371271.Spec : Prop :=
  ∀ n, P6547488161586371271.a n = A016633 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6547488161586371271.correct : P6547488161586371271.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016633] [A016633.P6547488161586371271.a, A016633.P13745256763483574386.a] [A016197, A016197.P3762851250638389126.a]

end A016633

/-! ## A016633.P13650417921574777268

`Δ[A016207(n)-A016206(n)]`
-/

namespace A016633.P13650417921574777268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016207 n - A016206 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016633.P13650417921574777268

namespace A016633

/-- `Δ[A016207(n)-A016206(n)]` -/
def P13650417921574777268.Spec : Prop :=
  ∀ n, P13650417921574777268.a n = A016633 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13650417921574777268.correct : P13650417921574777268.Spec := by
  sequence_tactic Tactics.common_recurrence [A016633] [A016633.P13650417921574777268.f1, A016633.P13650417921574777268.a, A016633.P13745256763483574386.a] [A016206, A016206.P1387093161979373157.a, A016207, A016207.P7933709714898111587.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 178, -264], common := [1, -39, 563, -3653, 10476, -13156, 5808], part := [1, -39, 563, -3653, 10476, -13156, 5808], cofactor := [1, -14, 35, -22], base := 6, partial_sum := 0, terms := [[[1], [1, -14, 35, -22], [1, -25, 178, -264], 0, 0, []], [[1], [1, -14, 35, -22], [1, -25, 178, -264], 1, 0, []], [[1], [1, -15, 38, -24], [1, -24, 165, -242], 0, 0, []], [[1], [1, -15, 38, -24], [1, -24, 165, -242], 1, 0, []]]}

end A016633

/-! ## A016633.P15923501898497252864

`2*A016326(n)-A016325(n)`
-/

namespace A016633.P15923501898497252864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016326 n - A016325 n

end

end A016633.P15923501898497252864

namespace A016633

/-- `2*A016326(n)-A016325(n)` -/
def P15923501898497252864.Spec : Prop :=
  ∀ n, P15923501898497252864.a n = A016633 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15923501898497252864.correct : P15923501898497252864.Spec := by
  sequence_tactic Tactics.common_recurrence [A016633] [A016633.P15923501898497252864.a, A016633.P13745256763483574386.a] [A016325, A016325.P9167250881476659031.a, A016326, A016326.P8213885468996060004.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 178, -264], common := [1, -48, 905, -8378, 38628, -79288, 58080], part := [1, -48, 905, -8378, 38628, -79288, 58080], cofactor := [1, -23, 152, -220], base := 6, partial_sum := 0, terms := [[[1], [1, -23, 152, -220], [1, -25, 178, -264], 0, 0, []], [[1], [1, -24, 164, -240], [1, -24, 165, -242], 0, 0, []]]}

end A016633

/-! ## A016633.P8896317070316518754

`A016206(n)+A021334(n)-A016207(n)`
-/

namespace A016633.P8896317070316518754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016206 n + (A021334 n - A016207 n)

end

end A016633.P8896317070316518754

namespace A016633

/-- `A016206(n)+A021334(n)-A016207(n)` -/
def P8896317070316518754.Spec : Prop :=
  ∀ n, P8896317070316518754.a n = A016633 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8896317070316518754.correct : P8896317070316518754.Spec := by
  sequence_tactic Tactics.common_recurrence [A016633] [A016633.P8896317070316518754.a, A016633.P13745256763483574386.a] [A016206, A016206.P1387093161979373157.a, A016207, A016207.P7933709714898111587.a, A021334, A021334.P6469325585543703025.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 178, -264], common := [1, -39, 563, -3653, 10476, -13156, 5808], part := [1, -39, 563, -3653, 10476, -13156, 5808], cofactor := [1, -14, 35, -22], base := 6, partial_sum := 0, terms := [[[1], [1, -14, 35, -22], [1, -25, 178, -264], 0, 0, []], [[1], [1, -15, 38, -24], [1, -24, 165, -242], 0, 0, []], [[1], [1, -26, 203, -442, 264], [1, -13, 22], 0, 0, []]]}

end A016633

/-! ## A016633.P3783540311883416952

`2*A021324(n)-A021314(n)+A016206(n)-A016207(n)`
-/

namespace A016633.P3783540311883416952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021324 n - A021314 n + (A016206 n - A016207 n)

end

end A016633.P3783540311883416952

namespace A016633

/-- `2*A021324(n)-A021314(n)+A016206(n)-A016207(n)` -/
def P3783540311883416952.Spec : Prop :=
  ∀ n, P3783540311883416952.a n = A016633 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3783540311883416952.correct : P3783540311883416952.Spec := by
  sequence_tactic Tactics.common_recurrence [A016633] [A016633.P3783540311883416952.a, A016633.P13745256763483574386.a] [A016206, A016206.P1387093161979373157.a, A016207, A016207.P7933709714898111587.a, A021314, A021314.P9584296389445846807.a, A021324, A021324.P10372275001688117466.a] {expansion := "canonical", numerator := [1], denominator := [1, -25, 178, -264], common := [1, -63, 1674, -24362, 211401, -1121871, 3637628, -7142424, 8215152, -5054896, 1277760], part := [1, -63, 1674, -24362, 211401, -1121871, 3637628, -7142424, 8215152, -5054896, 1277760], cofactor := [1, -38, 546, -3684, 12081, -19950, 15884, -4840], base := 10, partial_sum := 0, terms := [[[1], [1, -14, 35, -22], [1, -49, 953, -9283, 47006, -117916, 137368, -58080], 0, 0, []], [[1], [1, -15, 38, -24], [1, -48, 916, -8774, 43831, -109010, 126324, -53240], 0, 0, []], [[1], [1, -24, 175, -372, 220], [1, -39, 563, -3653, 10476, -13156, 5808], 0, 0, []], [[1], [1, -25, 188, -404, 240], [1, -38, 536, -3414, 9691, -12100, 5324], 0, 0, []]]}

end A016633

/-!
# A016639: Decimal expansion of log(16) = 4*log(2).

The programs for A016639, there is no canonical definition to state claims against.
-/

/-! ## A016639.P5353718427758021029

`A303658(round(acot(n)+n)-ceil(sin(n)²))`
-/

namespace A016639.P5353718427758021029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303658 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ)) - ⌈Real.sin (n : ℝ) ^ 2⌉).toNat

end

end A016639.P5353718427758021029

/-!
# A016655: Decimal expansion of log(32) = 5*log(2).

The programs for A016655, there is no canonical definition to state claims against.
-/

/-! ## A016655.P6559456280307157002

`9-A385647(n)`
-/

namespace A016655.P6559456280307157002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A385647 n

end

end A016655.P6559456280307157002

