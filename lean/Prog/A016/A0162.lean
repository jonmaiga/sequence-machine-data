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
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C048
import Seq.B000.C049
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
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
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.offset_window_closers_references
import Tactics.Generated.window7_closers_references
import Tactics.common_recurrence
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A016200: Expansion of g.f. 1/((1-x)*(1-2*x)*(1-6*x)).

The programs for A016200, the canonical program `A016200.P6171531235258922616` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016200 has offset 0).

The definition of A016200 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-9x+20x^2-12x^3))` (program `A016200.P6171531235258922616`, by `A016200.P6171531235258922616.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016200.P6171531235258922616

`ogf(1/(1-9x+20x^2-12x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016200

/-- `ogf(1/(1-9x+20x^2-12x^3))` -/
def P6171531235258922616.Spec : Prop :=
  ∀ n, P6171531235258922616.a n = A016200 n

theorem P6171531235258922616.correct : P6171531235258922616.Spec := by
  intro n
  simp only [A016200]

end A016200

/-! ## A016200.P5190234407095336991

`6*a(n-1)+2^(n+1)-1` with `a(0)=1`
-/

namespace A016200.P5190234407095336991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  6 * a (n - 1) + (2 ^ (n + 1) : ℤ) - 1

end

end A016200.P5190234407095336991

namespace A016200

/-- `6*a(n-1)+2^(n+1)-1` -/
def P5190234407095336991.Spec : Prop :=
  ∀ n, P5190234407095336991.a n = A016200 n

/-- Found by the tactic `generating_function`. -/
theorem P5190234407095336991.correct : P5190234407095336991.Spec := by
  sequence_tactic Tactics.generating_function [A016200] [A016200.P5190234407095336991.a, A016200.P6171531235258922616.a] [] {numerator := [1], denominator := [1, -9, 20, -12], expansion := "canonical", seeds := 1, shifts := [1], features := ["zpow"]}

end A016200

/-! ## A016200.P17201525254790761290

`∑{#}[n, 2^(n-1-#)*(3^(n+1-#)-1)]`
-/

namespace A016200.P17201525254790761290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (2 : ℚ) ^ ((n : ℤ) - 1 - (k : ℤ) : ℤ) * ((3 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) - 1)

end

end A016200.P17201525254790761290

namespace A016200

/-- `∑{#}[n, 2^(n-1-#)*(3^(n+1-#)-1)]` -/
def P17201525254790761290.Spec : Prop :=
  ∀ n, P17201525254790761290.a n = (A016200 n : ℚ)

end A016200

/-! ## A016200.P2501291842443124852

`(9*6^n-5*2^n+1)/5`
-/

namespace A016200.P2501291842443124852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 * 6 ^ n : ℤ) - (5 * 2 ^ n : ℤ) + 1 : ℚ) / 5

end

end A016200.P2501291842443124852

namespace A016200

/-- `(9*6^n-5*2^n+1)/5` -/
def P2501291842443124852.Spec : Prop :=
  ∀ n, P2501291842443124852.a n = (A016200 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2501291842443124852.correct : P2501291842443124852.Spec := by
  sequence_tactic Tactics.generating_function [A016200] [A016200.P2501291842443124852.a, A016200.P6171531235258922616.a] [] {numerator := [1], denominator := [1, -9, 20, -12], expansion := "canonical", features := []}

end A016200

/-! ## A016200.P10592434067308130338

`A016129(n+1)-A003464(n+2)`
-/

namespace A016200.P10592434067308130338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016129 (n + 1) - A003464 (n + 2)

end

end A016200.P10592434067308130338

namespace A016200

/-- `A016129(n+1)-A003464(n+2)` -/
def P10592434067308130338.Spec : Prop :=
  ∀ n, P10592434067308130338.a n = A016200 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10592434067308130338.correct : P10592434067308130338.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016200] [A016200.P10592434067308130338.a, A016200.P6171531235258922616.a] [A003464, A003464.P5796604965084250752.a, A016129, A016129.P10937960504158751688.a]

end A016200

/-! ## A016200.P7233543864144280898

`∑[ogf(1/(1-8x+12x^2))]`
-/

namespace A016200.P7233543864144280898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -8, 12] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016200.P7233543864144280898

namespace A016200

/-- `∑[ogf(1/(1-8x+12x^2))]` -/
def P7233543864144280898.Spec : Prop :=
  ∀ n, P7233543864144280898.a n = A016200 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7233543864144280898.correct : P7233543864144280898.Spec := by
  sequence_tactic Tactics.common_recurrence [A016200] [A016200.P7233543864144280898.f1, A016200.P7233543864144280898.a, A016200.P6171531235258922616.a] [] {expansion := "canonical", numerator := [1], denominator := [1, -9, 20, -12], common := [1, -9, 20, -12], part := [1, -8, 12], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -8, 12], [1], 0, 0, []]]}

end A016200

/-! ## A016200.P7568181050225814030

`∑[2*a(n-1)]+6*a(n-1)` with `a(0)=1`
-/

namespace A016200.P7568181050225814030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6 * a (n - 1)

end

end A016200.P7568181050225814030

namespace A016200

/-- `∑[2*a(n-1)]+6*a(n-1)` -/
def P7568181050225814030.Spec : Prop :=
  ∀ n, (P7568181050225814030.a n : ℤ) = A016200 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7568181050225814030.correct : P7568181050225814030.Spec := by
  sequence_tactic Tactics.keepers_merged [A016200] [A016200.P7568181050225814030.f1, A016200.P7568181050225814030.a, A016200.P6171531235258922616.a] []

end A016200

/-! ## A016200.P13656355974460430920

`a(n-1)+∑[6^n]+a(n-1)` with `a(0)=1`
-/

namespace A016200.P13656355974460430920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 ^ n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1))

end

end A016200.P13656355974460430920

namespace A016200

/-- `a(n-1)+∑[6^n]+a(n-1)` -/
def P13656355974460430920.Spec : Prop :=
  ∀ n, (P13656355974460430920.a n : ℤ) = A016200 n

/-- Found by the tactic `generating_function`. -/
theorem P13656355974460430920.correct : P13656355974460430920.Spec := by
  sequence_tactic Tactics.generating_function [A016200] [A016200.P13656355974460430920.f1, A016200.P13656355974460430920.a, A016200.P6171531235258922616.a] [] {numerator := [1], denominator := [1, -9, 20, -12], expansion := "canonical", seeds := 1, shifts := [1], features := ["sum"]}

end A016200

/-! ## A016200.P7293744348749563820

`∑[A016129(n)]`
-/

namespace A016200.P7293744348749563820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016200.P7293744348749563820

namespace A016200

/-- `∑[A016129(n)]` -/
def P7293744348749563820.Spec : Prop :=
  ∀ n, P7293744348749563820.a n = A016200 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7293744348749563820.correct : P7293744348749563820.Spec := by
  sequence_tactic Tactics.common_recurrence [A016200] [A016200.P7293744348749563820.f1, A016200.P7293744348749563820.a, A016200.P6171531235258922616.a] [A016129, A016129.P10937960504158751688.a] {expansion := "canonical", numerator := [1], denominator := [1, -9, 20, -12], common := [1, -9, 20, -12], part := [1, -8, 12], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -8, 12], [1], 0, 0, []]]}

end A016200

/-! ## A016200.P14204411880397843625

`A199412(n)-2^n`
-/

namespace A016200.P14204411880397843625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199412 n - (2 ^ n : ℤ)

end

end A016200.P14204411880397843625

namespace A016200

/-- `A199412(n)-2^n` -/
def P14204411880397843625.Spec : Prop :=
  ∀ n, P14204411880397843625.a n = A016200 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14204411880397843625.correct : P14204411880397843625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016200] [A016200.P14204411880397843625.a, A016200.P6171531235258922616.a] [A199412, A199412.P9193519974234596610.a]

end A016200

/-! ## A016200.P17489268715087826625

`∑[A024023(n+1)*A131577(n)]+1`
-/

namespace A016200.P17489268715087826625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024023 (n + 1) * A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A016200.P17489268715087826625

namespace A016200

/-- `∑[A024023(n+1)*A131577(n)]+1` -/
def P17489268715087826625.Spec : Prop :=
  ∀ n, P17489268715087826625.a n = A016200 n

end A016200

/-! ## A016200.P12811006348211628252

`A083066(n+1)-A000079(n+1)*A007051(n+1)`
-/

namespace A016200.P12811006348211628252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083066 (n + 1) - A000079 (n + 1) * A007051 (n + 1)

end

end A016200.P12811006348211628252

namespace A016200

/-- `A083066(n+1)-A000079(n+1)*A007051(n+1)` -/
def P12811006348211628252.Spec : Prop :=
  ∀ n, P12811006348211628252.a n = A016200 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12811006348211628252.correct : P12811006348211628252.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016200] [A016200.P12811006348211628252.a, A016200.P6171531235258922616.a] [A000079, A000079.P10855139691139572931.a, A007051, A007051.P7538091996316338365.a, A083066, A083066.P5310134503661304163.a]

end A016200

/-!
# A016201: Expansion of g.f. 1/((1-x)*(1-2*x)*(1-7*x)).

The programs for A016201, the canonical program `A016201.P10001800118573744383` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016201 has offset 0).

The definition of A016201 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+23x^2-14x^3))` (program `A016201.P10001800118573744383`, by `A016201.P10001800118573744383.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016201.P10001800118573744383

`ogf(1/(1-10x+23x^2-14x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016201

/-- `ogf(1/(1-10x+23x^2-14x^3))` -/
def P10001800118573744383.Spec : Prop :=
  ∀ n, P10001800118573744383.a n = A016201 n

theorem P10001800118573744383.correct : P10001800118573744383.Spec := by
  intro n
  simp only [A016201]

end A016201

/-! ## A016201.P3532214094778051704

`7*a(n-1)+2^(n+1)-1` with `a(0)=1`
-/

namespace A016201.P3532214094778051704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  7 * a (n - 1) + (2 ^ (n + 1) : ℤ) - 1

end

end A016201.P3532214094778051704

namespace A016201

/-- `7*a(n-1)+2^(n+1)-1` -/
def P3532214094778051704.Spec : Prop :=
  ∀ n, P3532214094778051704.a n = A016201 n

/-- Found by the tactic `generating_function`. -/
theorem P3532214094778051704.correct : P3532214094778051704.Spec := by
  sequence_tactic Tactics.generating_function [A016201] [A016201.P3532214094778051704.a, A016201.P10001800118573744383.a] [] {numerator := [1], denominator := [1, -10, 23, -14], expansion := "canonical", seeds := 1, shifts := [1], features := ["zpow"]}

end A016201

/-! ## A016201.P3519773212562372095

`A016130(n+1)-A023000(n+2)`
-/

namespace A016201.P3519773212562372095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016130 (n + 1) - A023000 (n + 2)

end

end A016201.P3519773212562372095

namespace A016201

/-- `A016130(n+1)-A023000(n+2)` -/
def P3519773212562372095.Spec : Prop :=
  ∀ n, P3519773212562372095.a n = A016201 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3519773212562372095.correct : P3519773212562372095.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016201] [A016201.P3519773212562372095.a, A016201.P10001800118573744383.a] [A016130, A016130.P3892296667253208942.a, A023000, A023000.P211291010459174643.a]

end A016201

/-! ## A016201.P18245995070458685635

`(49*7^n-24*2^n+5)/30`
-/

namespace A016201.P18245995070458685635
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((49 * 7 ^ n : ℤ) - (24 * 2 ^ n : ℤ) + 5 : ℚ) / 30

end

end A016201.P18245995070458685635

namespace A016201

/-- `(49*7^n-24*2^n+5)/30` -/
def P18245995070458685635.Spec : Prop :=
  ∀ n, P18245995070458685635.a n = (A016201 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P18245995070458685635.correct : P18245995070458685635.Spec := by
  sequence_tactic Tactics.generating_function [A016201] [A016201.P18245995070458685635.a, A016201.P10001800118573744383.a] [] {numerator := [1], denominator := [1, -10, 23, -14], expansion := "canonical", features := []}

end A016201

/-! ## A016201.P7077460138736027525

`∑[ogf(1/(1-9x+14x^2))]`
-/

namespace A016201.P7077460138736027525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -9, 14] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016201.P7077460138736027525

namespace A016201

/-- `∑[ogf(1/(1-9x+14x^2))]` -/
def P7077460138736027525.Spec : Prop :=
  ∀ n, P7077460138736027525.a n = A016201 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7077460138736027525.correct : P7077460138736027525.Spec := by
  sequence_tactic Tactics.common_recurrence [A016201] [A016201.P7077460138736027525.f1, A016201.P7077460138736027525.a, A016201.P10001800118573744383.a] [] {expansion := "canonical", numerator := [1], denominator := [1, -10, 23, -14], common := [1, -10, 23, -14], part := [1, -9, 14], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -9, 14], [1], 0, 0, []]]}

end A016201

/-! ## A016201.P7469961081861314029

`∑[2^n+7*a(n-1)]` with `a(0)=1`
-/

namespace A016201.P7469961081861314029
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 ^ n + 7 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016201.P7469961081861314029

namespace A016201

/-- `∑[2^n+7*a(n-1)]` -/
def P7469961081861314029.Spec : Prop :=
  ∀ n, (P7469961081861314029.a n : ℤ) = A016201 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7469961081861314029.correct : P7469961081861314029.Spec := by
  sequence_tactic Tactics.keepers_merged [A016201] [A016201.P7469961081861314029.f1, A016201.P7469961081861314029.a, A016201.P10001800118573744383.a] []

end A016201

/-! ## A016201.P5772926424151964750

`∑[lcm(7, a(n-1))+2^n]` with `a(0)=1`
-/

namespace A016201.P5772926424151964750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.lcm 7 (f1 (n - 1)) + 2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016201.P5772926424151964750

namespace A016201

/-- `∑[lcm(7, a(n-1))+2^n]` -/
def P5772926424151964750.Spec : Prop :=
  ∀ n, (P5772926424151964750.a n : ℤ) = A016201 n

end A016201

/-! ## A016201.P8905903973840255568

`∑[2*a(n-1)]+7*a(n-1)` with `a(0)=1`
-/

namespace A016201.P8905903973840255568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 7 * a (n - 1)

end

end A016201.P8905903973840255568

namespace A016201

/-- `∑[2*a(n-1)]+7*a(n-1)` -/
def P8905903973840255568.Spec : Prop :=
  ∀ n, (P8905903973840255568.a n : ℤ) = A016201 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8905903973840255568.correct : P8905903973840255568.Spec := by
  sequence_tactic Tactics.keepers_merged [A016201] [A016201.P8905903973840255568.f1, A016201.P8905903973840255568.a, A016201.P10001800118573744383.a] []

end A016201

/-! ## A016201.P5859065918710030547

`a(n-1)+∑[7^n]+a(n-1)` with `a(0)=1`
-/

namespace A016201.P5859065918710030547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 ^ n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1))

end

end A016201.P5859065918710030547

namespace A016201

/-- `a(n-1)+∑[7^n]+a(n-1)` -/
def P5859065918710030547.Spec : Prop :=
  ∀ n, (P5859065918710030547.a n : ℤ) = A016201 n

/-- Found by the tactic `generating_function`. -/
theorem P5859065918710030547.correct : P5859065918710030547.Spec := by
  sequence_tactic Tactics.generating_function [A016201] [A016201.P5859065918710030547.f1, A016201.P5859065918710030547.a, A016201.P10001800118573744383.a] [] {numerator := [1], denominator := [1, -10, 23, -14], expansion := "canonical", seeds := 1, shifts := [1], features := ["sum"]}

end A016201

/-! ## A016201.P14813349630772183405

`∑[A016130(n)]`
-/

namespace A016201.P14813349630772183405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016130 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016201.P14813349630772183405

namespace A016201

/-- `∑[A016130(n)]` -/
def P14813349630772183405.Spec : Prop :=
  ∀ n, P14813349630772183405.a n = A016201 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14813349630772183405.correct : P14813349630772183405.Spec := by
  sequence_tactic Tactics.common_recurrence [A016201] [A016201.P14813349630772183405.f1, A016201.P14813349630772183405.a, A016201.P10001800118573744383.a] [A016130, A016130.P3892296667253208942.a] {expansion := "canonical", numerator := [1], denominator := [1, -10, 23, -14], common := [1, -10, 23, -14], part := [1, -9, 14], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -9, 14], [1], 0, 0, []]]}

end A016201

/-! ## A016201.P8949408776327668940

`A126646(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A016201.P8949408776327668940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A126646 n + 7 * a (n - 1)

end

end A016201.P8949408776327668940

namespace A016201

/-- `A126646(n)+7*a(n-1)` -/
def P8949408776327668940.Spec : Prop :=
  ∀ n, P8949408776327668940.a n = A016201 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8949408776327668940.correct : P8949408776327668940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016201] [A016201.P8949408776327668940.a, A016201.P10001800118573744383.a] [A126646, A126646.P3746310572697910447.a]

end A016201

/-! ## A016201.P6631896789198601973

`2*A016212(n)-A016276(n)`
-/

namespace A016201.P6631896789198601973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016212 n - A016276 n

end

end A016201.P6631896789198601973

namespace A016201

/-- `2*A016212(n)-A016276(n)` -/
def P6631896789198601973.Spec : Prop :=
  ∀ n, P6631896789198601973.a n = A016201 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6631896789198601973.correct : P6631896789198601973.Spec := by
  sequence_tactic Tactics.common_recurrence [A016201] [A016201.P6631896789198601973.a, A016201.P10001800118573744383.a] [A016212, A016212.P2905293140480455599.a, A016276, A016276.P12987353142247608090.a] {expansion := "canonical", numerator := [1], denominator := [1, -10, 23, -14], common := [1, -21, 164, -598, 1077, -917, 294], part := [1, -21, 164, -598, 1077, -917, 294], cofactor := [1, -11, 31, -21], base := 6, partial_sum := 0, terms := [[[1], [1, -11, 31, -21], [1, -10, 23, -14], 0, 0, []], [[1], [1, -12, 41, -42], [1, -9, 15, -7], 0, 0, []]]}

end A016201

/-!
# A016202: Inverse of 2193rd cyclotomic polynomial.

The programs for A016202, there is no canonical definition to state claims against.
-/

/-! ## A016202.P4652193983990894791

`A015896(n*A161618(n+1))`
-/

namespace A016202.P4652193983990894791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015896 ((n : ℤ) * A161618 (n + 1)).toNat

end

end A016202.P4652193983990894791

/-!
# A016203: Expansion of g.f. 1/((1-x)*(1-2*x)*(1-8*x)).

The programs for A016203, the canonical program `A016203.P7126407393667645327` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016203 has offset 0).

The definition of A016203 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-11x+26x^2-16x^3))` (program `A016203.P7126407393667645327`, by `A016203.P7126407393667645327.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016203.P7126407393667645327

`ogf(1/(1-11x+26x^2-16x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016203

/-- `ogf(1/(1-11x+26x^2-16x^3))` -/
def P7126407393667645327.Spec : Prop :=
  ∀ n, P7126407393667645327.a n = A016203 n

theorem P7126407393667645327.correct : P7126407393667645327.Spec := by
  intro n
  simp only [A016203]

end A016203

/-! ## A016203.P10858156780492124739

`8*a(n-1)+2^(n+1)-1` with `a(0)=1`
-/

namespace A016203.P10858156780492124739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  8 * a (n - 1) + (2 ^ (n + 1) : ℤ) - 1

end

end A016203.P10858156780492124739

namespace A016203

/-- `8*a(n-1)+2^(n+1)-1` -/
def P10858156780492124739.Spec : Prop :=
  ∀ n, P10858156780492124739.a n = A016203 n

/-- Found by the tactic `generating_function`. -/
theorem P10858156780492124739.correct : P10858156780492124739.Spec := by
  sequence_tactic Tactics.generating_function [A016203] [A016203.P10858156780492124739.a, A016203.P7126407393667645327.a] [] {numerator := [1], denominator := [1, -11, 26, -16], expansion := "canonical", seeds := 1, shifts := [1], features := ["zpow"]}

end A016203

/-! ## A016203.P6208469196373841706

`(4*8^(n+1)-7*2^(n+1)+3)/21`
-/

namespace A016203.P6208469196373841706
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * 8 ^ (n + 1) : ℤ) - (7 * 2 ^ (n + 1) : ℤ) + 3 : ℚ) / 21

end

end A016203.P6208469196373841706

namespace A016203

/-- `(4*8^(n+1)-7*2^(n+1)+3)/21` -/
def P6208469196373841706.Spec : Prop :=
  ∀ n, P6208469196373841706.a n = (A016203 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6208469196373841706.correct : P6208469196373841706.Spec := by
  sequence_tactic Tactics.generating_function [A016203] [A016203.P6208469196373841706.a, A016203.P7126407393667645327.a] [] {numerator := [1], denominator := [1, -11, 26, -16], expansion := "canonical", features := ["zpow"]}

end A016203

/-! ## A016203.P7754638942783879195

`A016131(n+1)-A023001(n+2)`
-/

namespace A016203.P7754638942783879195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016131 (n + 1) - A023001 (n + 2)

end

end A016203.P7754638942783879195

namespace A016203

/-- `A016131(n+1)-A023001(n+2)` -/
def P7754638942783879195.Spec : Prop :=
  ∀ n, P7754638942783879195.a n = A016203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7754638942783879195.correct : P7754638942783879195.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016203] [A016203.P7754638942783879195.a, A016203.P7126407393667645327.a] [A016131, A016131.P14985716557385400033.a, A023001, A023001.P9482498461707251472.a]

end A016203

/-! ## A016203.P6156948246332290594

`∑[ogf(1/(1-10x+16x^2))]`
-/

namespace A016203.P6156948246332290594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 16] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016203.P6156948246332290594

namespace A016203

/-- `∑[ogf(1/(1-10x+16x^2))]` -/
def P6156948246332290594.Spec : Prop :=
  ∀ n, P6156948246332290594.a n = A016203 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6156948246332290594.correct : P6156948246332290594.Spec := by
  sequence_tactic Tactics.common_recurrence [A016203] [A016203.P6156948246332290594.f1, A016203.P6156948246332290594.a, A016203.P7126407393667645327.a] [] {expansion := "canonical", numerator := [1], denominator := [1, -11, 26, -16], common := [1, -11, 26, -16], part := [1, -10, 16], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -10, 16], [1], 0, 0, []]]}

end A016203

/-! ## A016203.P8481390610304551975

`∑[2*a(n-1)]+8*a(n-1)` with `a(0)=1`
-/

namespace A016203.P8481390610304551975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 8 * a (n - 1)

end

end A016203.P8481390610304551975

namespace A016203

/-- `∑[2*a(n-1)]+8*a(n-1)` -/
def P8481390610304551975.Spec : Prop :=
  ∀ n, (P8481390610304551975.a n : ℤ) = A016203 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8481390610304551975.correct : P8481390610304551975.Spec := by
  sequence_tactic Tactics.keepers_merged [A016203] [A016203.P8481390610304551975.f1, A016203.P8481390610304551975.a, A016203.P7126407393667645327.a] []

end A016203

/-! ## A016203.P4669683112791507526

`a(n-1)+∑[8^n]+a(n-1)` with `a(0)=1`
-/

namespace A016203.P4669683112791507526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 ^ n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1))

end

end A016203.P4669683112791507526

namespace A016203

/-- `a(n-1)+∑[8^n]+a(n-1)` -/
def P4669683112791507526.Spec : Prop :=
  ∀ n, (P4669683112791507526.a n : ℤ) = A016203 n

/-- Found by the tactic `generating_function`. -/
theorem P4669683112791507526.correct : P4669683112791507526.Spec := by
  sequence_tactic Tactics.generating_function [A016203] [A016203.P4669683112791507526.f1, A016203.P4669683112791507526.a, A016203.P7126407393667645327.a] [] {numerator := [1], denominator := [1, -11, 26, -16], expansion := "canonical", seeds := 1, shifts := [1], features := ["sum"]}

end A016203

/-! ## A016203.P18094075684247564541

`∑[A016131(n)]`
-/

namespace A016203.P18094075684247564541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016131 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016203.P18094075684247564541

namespace A016203

/-- `∑[A016131(n)]` -/
def P18094075684247564541.Spec : Prop :=
  ∀ n, P18094075684247564541.a n = A016203 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18094075684247564541.correct : P18094075684247564541.Spec := by
  sequence_tactic Tactics.common_recurrence [A016203] [A016203.P18094075684247564541.f1, A016203.P18094075684247564541.a, A016203.P7126407393667645327.a] [A016131, A016131.P14985716557385400033.a] {expansion := "canonical", numerator := [1], denominator := [1, -11, 26, -16], common := [1, -11, 26, -16], part := [1, -10, 16], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -10, 16], [1], 0, 0, []]]}

end A016203

/-! ## A016203.P2525906322973650595

`∑[A083333(2*n+1)]`
-/

namespace A016203.P2525906322973650595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083333 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016203.P2525906322973650595

namespace A016203

/-- `∑[A083333(2*n+1)]` -/
def P2525906322973650595.Spec : Prop :=
  ∀ n, P2525906322973650595.a n = A016203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2525906322973650595.correct : P2525906322973650595.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016203] [A016203.P2525906322973650595.f1, A016203.P2525906322973650595.a, A016203.P7126407393667645327.a] [A083333, A083333.P9238128976164811416.a]

end A016203

/-! ## A016203.P4076833500516450114

`A000225(n+1)+8*a(n-1)` with `a(0)=1`
-/

namespace A016203.P4076833500516450114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000225 (n + 1) + 8 * a (n - 1)

end

end A016203.P4076833500516450114

namespace A016203

/-- `A000225(n+1)+8*a(n-1)` -/
def P4076833500516450114.Spec : Prop :=
  ∀ n, P4076833500516450114.a n = A016203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4076833500516450114.correct : P4076833500516450114.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016203] [A016203.P4076833500516450114.a, A016203.P7126407393667645327.a] [A000225, A000225.P6535533121115206393.a]

end A016203

/-! ## A016203.P8394665629171759310

`∑[A000079(3*n)]+2*a(n-1)` with `a(0)=1`
-/

namespace A016203.P8394665629171759310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * a (n - 1)

end

end A016203.P8394665629171759310

namespace A016203

/-- `∑[A000079(3*n)]+2*a(n-1)` -/
def P8394665629171759310.Spec : Prop :=
  ∀ n, P8394665629171759310.a n = A016203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8394665629171759310.correct : P8394665629171759310.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016203] [A016203.P8394665629171759310.f1, A016203.P8394665629171759310.a, A016203.P7126407393667645327.a] [A000079, A000079.P10855139691139572931.a]

end A016203

/-! ## A016203.P7292634425957181154

`A016290(n)-∑[A160873(n+1)]`
-/

namespace A016203.P7292634425957181154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160873 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016290 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016203.P7292634425957181154

namespace A016203

/-- `A016290(n)-∑[A160873(n+1)]` -/
def P7292634425957181154.Spec : Prop :=
  ∀ n, P7292634425957181154.a n = A016203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7292634425957181154.correct : P7292634425957181154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016203] [A016203.P7292634425957181154.f1, A016203.P7292634425957181154.a, A016203.P7126407393667645327.a] [A016290, A016290.P7348309858514203977.a, A160873, A160873.P17207499099020996969.a]

end A016203

/-! ## A016203.P18371180102281836331

`∑[A147538(n+1)]-A006096(n+3)`
-/

namespace A016203.P18371180102281836331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A006096 (n + 3)

end

end A016203.P18371180102281836331

namespace A016203

/-- `∑[A147538(n+1)]-A006096(n+3)` -/
def P18371180102281836331.Spec : Prop :=
  ∀ n, P18371180102281836331.a n = A016203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18371180102281836331.correct : P18371180102281836331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016203] [A016203.P18371180102281836331.f1, A016203.P18371180102281836331.a, A016203.P7126407393667645327.a] [A006096, A006096.P6894611748865664046.a, A147538, A147538.P3948891018729714867.a]

end A016203

/-! ## A016203.P15407682316169866236

`∑[A001045(3*n+2)]-A000975(n)`
-/

namespace A016203.P15407682316169866236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000975 n

end

end A016203.P15407682316169866236

namespace A016203

/-- `∑[A001045(3*n+2)]-A000975(n)` -/
def P15407682316169866236.Spec : Prop :=
  ∀ n, P15407682316169866236.a n = A016203 n

end A016203

/-! ## A016203.P18235953632848078885

`∑[A167167(3*n+2)]-A000975(n)`
-/

namespace A016203.P18235953632848078885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167167 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000975 n

end

end A016203.P18235953632848078885

namespace A016203

/-- `∑[A167167(3*n+2)]-A000975(n)` -/
def P18235953632848078885.Spec : Prop :=
  ∀ n, P18235953632848078885.a n = A016203 n

end A016203

/-! ## A016203.P10895790205199117649

`∑[C(2^(n+1)+1, 3)]`
-/

namespace A016203.P10895790205199117649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 ^ (n + 1) + 1) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016203.P10895790205199117649

namespace A016203

/-- `∑[C(2^(n+1)+1, 3)]` -/
def P10895790205199117649.Spec : Prop :=
  ∀ n, (P10895790205199117649.a n : ℤ) = A016203 n

/-- Found by the tactic `generating_function`. -/
theorem P10895790205199117649.correct : P10895790205199117649.Spec := by
  sequence_tactic Tactics.generating_function [A016203] [A016203.P10895790205199117649.f1, A016203.P10895790205199117649.a, A016203.P7126407393667645327.a] [] {numerator := [1], denominator := [1, -11, 26, -16], expansion := "canonical", features := ["choose", "sum"]}

end A016203

/-!
# A016204: Expansion of 1/((1-x)*(1-2*x)*(1-9*x)).

The programs for A016204, the canonical program `A016204.P13434533595164248605` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016204 has offset 0).

The definition of A016204 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-12x+29x^2-18x^3))` (program `A016204.P13434533595164248605`, by `A016204.P13434533595164248605.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016204.P13434533595164248605

`ogf(1/(1-12x+29x^2-18x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016204

/-- `ogf(1/(1-12x+29x^2-18x^3))` -/
def P13434533595164248605.Spec : Prop :=
  ∀ n, P13434533595164248605.a n = A016204 n

theorem P13434533595164248605.correct : P13434533595164248605.Spec := by
  intro n
  simp only [A016204]

end A016204

/-! ## A016204.P13156318196728743247

`9*a(n-1)+2^(n+1)-1` with `a(0)=1`
-/

namespace A016204.P13156318196728743247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  9 * a (n - 1) + (2 ^ (n + 1) : ℤ) - 1

end

end A016204.P13156318196728743247

namespace A016204

/-- `9*a(n-1)+2^(n+1)-1` -/
def P13156318196728743247.Spec : Prop :=
  ∀ n, P13156318196728743247.a n = A016204 n

/-- Found by the tactic `generating_function`. -/
theorem P13156318196728743247.correct : P13156318196728743247.Spec := by
  sequence_tactic Tactics.generating_function [A016204] [A016204.P13156318196728743247.a, A016204.P13434533595164248605.a] [] {numerator := [1], denominator := [1, -12, 29, -18], expansion := "canonical", seeds := 1, shifts := [1], features := ["zpow"]}

end A016204

/-! ## A016204.P16670991089574366601

`(9^(n+2)-2^(n+5)+7)/56`
-/

namespace A016204.P16670991089574366601
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (n + 2) : ℤ) - (2 ^ (n + 5) : ℤ) + 7 : ℚ) / 56

end

end A016204.P16670991089574366601

namespace A016204

/-- `(9^(n+2)-2^(n+5)+7)/56` -/
def P16670991089574366601.Spec : Prop :=
  ∀ n, P16670991089574366601.a n = (A016204 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16670991089574366601.correct : P16670991089574366601.Spec := by
  sequence_tactic Tactics.generating_function [A016204] [A016204.P16670991089574366601.a, A016204.P13434533595164248605.a] [] {numerator := [1], denominator := [1, -12, 29, -18], expansion := "canonical", features := ["zpow"]}

end A016204

/-! ## A016204.P14322616663782410586

`∑[ogf(1/(1-11x+18x^2))]`
-/

namespace A016204.P14322616663782410586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -11, 18] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016204.P14322616663782410586

namespace A016204

/-- `∑[ogf(1/(1-11x+18x^2))]` -/
def P14322616663782410586.Spec : Prop :=
  ∀ n, P14322616663782410586.a n = A016204 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14322616663782410586.correct : P14322616663782410586.Spec := by
  sequence_tactic Tactics.common_recurrence [A016204] [A016204.P14322616663782410586.f1, A016204.P14322616663782410586.a, A016204.P13434533595164248605.a] [] {expansion := "canonical", numerator := [1], denominator := [1, -12, 29, -18], common := [1, -12, 29, -18], part := [1, -11, 18], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -11, 18], [1], 0, 0, []]]}

end A016204

/-! ## A016204.P5386717735392102362

`∑[2*a(n-1)+9^n]` with `a(0)=1`
-/

namespace A016204.P5386717735392102362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1) + 9 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016204.P5386717735392102362

namespace A016204

/-- `∑[2*a(n-1)+9^n]` -/
def P5386717735392102362.Spec : Prop :=
  ∀ n, (P5386717735392102362.a n : ℤ) = A016204 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5386717735392102362.correct : P5386717735392102362.Spec := by
  sequence_tactic Tactics.keepers_merged [A016204] [A016204.P5386717735392102362.f1, A016204.P5386717735392102362.a, A016204.P13434533595164248605.a] []

end A016204

/-! ## A016204.P17598120263354451134

`∑[lcm(9, a(n-1))+2^n]` with `a(0)=1`
-/

namespace A016204.P17598120263354451134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.lcm 9 (f1 (n - 1)) + 2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016204.P17598120263354451134

namespace A016204

/-- `∑[lcm(9, a(n-1))+2^n]` -/
def P17598120263354451134.Spec : Prop :=
  ∀ n, (P17598120263354451134.a n : ℤ) = A016204 n

end A016204

/-! ## A016204.P4318208190640736076

`∑[9*a(n-1)]+2*a(n-1)` with `a(0)=1`
-/

namespace A016204.P4318208190640736076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  9 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * a (n - 1)

end

end A016204.P4318208190640736076

namespace A016204

/-- `∑[9*a(n-1)]+2*a(n-1)` -/
def P4318208190640736076.Spec : Prop :=
  ∀ n, (P4318208190640736076.a n : ℤ) = A016204 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4318208190640736076.correct : P4318208190640736076.Spec := by
  sequence_tactic Tactics.keepers_merged [A016204] [A016204.P4318208190640736076.f1, A016204.P4318208190640736076.a, A016204.P13434533595164248605.a] []

end A016204

/-! ## A016204.P2385510034661401617

`a(n-1)+∑[9^n]+a(n-1)` with `a(0)=1`
-/

namespace A016204.P2385510034661401617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 ^ n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1))

end

end A016204.P2385510034661401617

namespace A016204

/-- `a(n-1)+∑[9^n]+a(n-1)` -/
def P2385510034661401617.Spec : Prop :=
  ∀ n, (P2385510034661401617.a n : ℤ) = A016204 n

/-- Found by the tactic `generating_function`. -/
theorem P2385510034661401617.correct : P2385510034661401617.Spec := by
  sequence_tactic Tactics.generating_function [A016204] [A016204.P2385510034661401617.f1, A016204.P2385510034661401617.a, A016204.P13434533595164248605.a] [] {numerator := [1], denominator := [1, -12, 29, -18], expansion := "canonical", seeds := 1, shifts := [1], features := ["sum"]}

end A016204

/-! ## A016204.P1409631203360350903

`∑[A016133(n)]`
-/

namespace A016204.P1409631203360350903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016133 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016204.P1409631203360350903

namespace A016204

/-- `∑[A016133(n)]` -/
def P1409631203360350903.Spec : Prop :=
  ∀ n, P1409631203360350903.a n = A016204 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1409631203360350903.correct : P1409631203360350903.Spec := by
  sequence_tactic Tactics.common_recurrence [A016204] [A016204.P1409631203360350903.f1, A016204.P1409631203360350903.a, A016204.P13434533595164248605.a] [A016133, A016133.P5590822613162043042.a] {expansion := "canonical", numerator := [1], denominator := [1, -12, 29, -18], common := [1, -12, 29, -18], part := [1, -11, 18], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -11, 18], [1], 0, 0, []]]}

end A016204

/-! ## A016204.P2179600585237147900

`∑[A135247(2*n)]`
-/

namespace A016204.P2179600585237147900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135247 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016204.P2179600585237147900

namespace A016204

/-- `∑[A135247(2*n)]` -/
def P2179600585237147900.Spec : Prop :=
  ∀ n, P2179600585237147900.a n = A016204 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2179600585237147900.correct : P2179600585237147900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016204] [A016204.P2179600585237147900.f1, A016204.P2179600585237147900.a, A016204.P13434533595164248605.a] [A135247, A135247.P7324931491348887505.a]

end A016204

/-! ## A016204.P6959381517117271387

`∑[A001019(n)]+2*a(n-1)` with `a(0)=1`
-/

namespace A016204.P6959381517117271387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001019 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * a (n - 1)

end

end A016204.P6959381517117271387

namespace A016204

/-- `∑[A001019(n)]+2*a(n-1)` -/
def P6959381517117271387.Spec : Prop :=
  ∀ n, P6959381517117271387.a n = A016204 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6959381517117271387.correct : P6959381517117271387.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016204] [A016204.P6959381517117271387.f1, A016204.P6959381517117271387.a, A016204.P13434533595164248605.a] [A001019, A001019.P4632907595368420400.a]

end A016204

/-! ## A016204.P7838702217965329669

`∑[A000079(n)]+9*a(n-1)` with `a(0)=1`
-/

namespace A016204.P7838702217965329669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 9 * a (n - 1)

end

end A016204.P7838702217965329669

namespace A016204

/-- `∑[A000079(n)]+9*a(n-1)` -/
def P7838702217965329669.Spec : Prop :=
  ∀ n, P7838702217965329669.a n = A016204 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7838702217965329669.correct : P7838702217965329669.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016204] [A016204.P7838702217965329669.f1, A016204.P7838702217965329669.a, A016204.P13434533595164248605.a] [A000079, A000079.P10855139691139572931.a]

end A016204

/-! ## A016204.P1535262496414924401

`∑[∑[A011782(n)]]+9*a(n-1)` with `a(0)=1`
-/

namespace A016204.P1535262496414924401
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 9 * a (n - 1)

end

end A016204.P1535262496414924401

namespace A016204

/-- `∑[∑[A011782(n)]]+9*a(n-1)` -/
def P1535262496414924401.Spec : Prop :=
  ∀ n, P1535262496414924401.a n = A016204 n

end A016204

/-! ## A016204.P3676761996455165079

`2*A002451(n)-A021084(n)`
-/

namespace A016204.P3676761996455165079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002451 n - A021084 n

end

end A016204.P3676761996455165079

namespace A016204

/-- `2*A002451(n)-A021084(n)` -/
def P3676761996455165079.Spec : Prop :=
  ∀ n, P3676761996455165079.a n = A016204 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3676761996455165079.correct : P3676761996455165079.Spec := by
  sequence_tactic Tactics.common_recurrence [A016204] [A016204.P3676761996455165079.a, A016204.P13434533595164248605.a] [A002451, A002451.P3369278863301505239.a, A021084, A021084.P18326648266188707244.a] {expansion := "canonical", numerator := [1], denominator := [1, -12, 29, -18], common := [1, -26, 246, -1048, 2105, -1926, 648], part := [1, -26, 246, -1048, 2105, -1926, 648], cofactor := [1, -14, 49, -36], base := 6, partial_sum := 0, terms := [[[1], [1, -14, 49, -36], [1, -12, 29, -18], 0, 0, []], [[1], [1, -16, 77, -134, 72], [1, -10, 9], 0, 0, []]]}

end A016204

/-!
# A016205: Expansion of g.f. 1/((1-x)*(1-2*x)*(1-10*x)).

The programs for A016205, the canonical program `A016205.P10468132449793103415` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016205 has offset 0).

The definition of A016205 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-13x+32x^2-20x^3))` (program `A016205.P10468132449793103415`, by `A016205.P10468132449793103415.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016205.P10468132449793103415

`ogf(1/(1-13x+32x^2-20x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016205

/-- `ogf(1/(1-13x+32x^2-20x^3))` -/
def P10468132449793103415.Spec : Prop :=
  ∀ n, P10468132449793103415.a n = A016205 n

theorem P10468132449793103415.correct : P10468132449793103415.Spec := by
  intro n
  simp only [A016205]

end A016205

/-! ## A016205.P409179774075211988

`10*a(n-1)+2^(n+1)-1` with `a(0)=1`
-/

namespace A016205.P409179774075211988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  10 * a (n - 1) + (2 ^ (n + 1) : ℤ) - 1

end

end A016205.P409179774075211988

namespace A016205

/-- `10*a(n-1)+2^(n+1)-1` -/
def P409179774075211988.Spec : Prop :=
  ∀ n, P409179774075211988.a n = A016205 n

/-- Found by the tactic `generating_function`. -/
theorem P409179774075211988.correct : P409179774075211988.Spec := by
  sequence_tactic Tactics.generating_function [A016205] [A016205.P409179774075211988.a, A016205.P10468132449793103415.a] [] {numerator := [1], denominator := [1, -13, 32, -20], expansion := "canonical", seeds := 1, shifts := [1], features := ["zpow"]}

end A016205

/-! ## A016205.P3892293880982780008

`(25*10^n-9*2^n+2)/18`
-/

namespace A016205.P3892293880982780008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((25 * 10 ^ n : ℤ) - (9 * 2 ^ n : ℤ) + 2 : ℚ) / 18

end

end A016205.P3892293880982780008

namespace A016205

/-- `(25*10^n-9*2^n+2)/18` -/
def P3892293880982780008.Spec : Prop :=
  ∀ n, P3892293880982780008.a n = (A016205 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3892293880982780008.correct : P3892293880982780008.Spec := by
  sequence_tactic Tactics.generating_function [A016205] [A016205.P3892293880982780008.a, A016205.P10468132449793103415.a] [] {numerator := [1], denominator := [1, -13, 32, -20], expansion := "canonical", features := []}

end A016205

/-! ## A016205.P12464916031133777589

`A016134(n+1)-A002275(n+2)`
-/

namespace A016205.P12464916031133777589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016134 (n + 1) - A002275 (n + 2)

end

end A016205.P12464916031133777589

namespace A016205

/-- `A016134(n+1)-A002275(n+2)` -/
def P12464916031133777589.Spec : Prop :=
  ∀ n, P12464916031133777589.a n = A016205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12464916031133777589.correct : P12464916031133777589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016205] [A016205.P12464916031133777589.a, A016205.P10468132449793103415.a] [A002275, A002275.P11331712682657475845.a, A016134, A016134.P6392671410781912586.a]

end A016205

/-! ## A016205.P755946769913708807

`∑[ogf(1/(1-12x+20x^2))]`
-/

namespace A016205.P755946769913708807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -12, 20] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016205.P755946769913708807

namespace A016205

/-- `∑[ogf(1/(1-12x+20x^2))]` -/
def P755946769913708807.Spec : Prop :=
  ∀ n, P755946769913708807.a n = A016205 n

/-- Found by the tactic `common_recurrence`. -/
theorem P755946769913708807.correct : P755946769913708807.Spec := by
  sequence_tactic Tactics.common_recurrence [A016205] [A016205.P755946769913708807.f1, A016205.P755946769913708807.a, A016205.P10468132449793103415.a] [] {expansion := "canonical", numerator := [1], denominator := [1, -13, 32, -20], common := [1, -13, 32, -20], part := [1, -12, 20], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -12, 20], [1], 0, 0, []]]}

end A016205

/-! ## A016205.P7245734587216566112

`∑[2*5*a(n-1)]+2*a(n-1)` with `a(0)=1`
-/

namespace A016205.P7245734587216566112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * (5 * f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * a (n - 1)

end

end A016205.P7245734587216566112

namespace A016205

/-- `∑[2*5*a(n-1)]+2*a(n-1)` -/
def P7245734587216566112.Spec : Prop :=
  ∀ n, (P7245734587216566112.a n : ℤ) = A016205 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7245734587216566112.correct : P7245734587216566112.Spec := by
  sequence_tactic Tactics.keepers_merged [A016205] [A016205.P7245734587216566112.f1, A016205.P7245734587216566112.a, A016205.P10468132449793103415.a] []

end A016205

/-! ## A016205.P4283211272531585827

`∑[A016134(n)]`
-/

namespace A016205.P4283211272531585827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016134 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016205.P4283211272531585827

namespace A016205

/-- `∑[A016134(n)]` -/
def P4283211272531585827.Spec : Prop :=
  ∀ n, P4283211272531585827.a n = A016205 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4283211272531585827.correct : P4283211272531585827.Spec := by
  sequence_tactic Tactics.common_recurrence [A016205] [A016205.P4283211272531585827.f1, A016205.P4283211272531585827.a, A016205.P10468132449793103415.a] [A016134, A016134.P6392671410781912586.a] {expansion := "canonical", numerator := [1], denominator := [1, -13, 32, -20], common := [1, -13, 32, -20], part := [1, -12, 20], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -12, 20], [1], 0, 0, []]]}

end A016205

/-! ## A016205.P8878979093417601813

`A126646(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A016205.P8878979093417601813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A126646 n + 10 * a (n - 1)

end

end A016205.P8878979093417601813

namespace A016205

/-- `A126646(n)+10*a(n-1)` -/
def P8878979093417601813.Spec : Prop :=
  ∀ n, P8878979093417601813.a n = A016205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8878979093417601813.correct : P8878979093417601813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016205] [A016205.P8878979093417601813.a, A016205.P10468132449793103415.a] [A126646, A126646.P3746310572697910447.a]

end A016205

/-! ## A016205.P9693026849725200628

`∑[A011557(n)]+2*a(n-1)` with `a(0)=1`
-/

namespace A016205.P9693026849725200628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * a (n - 1)

end

end A016205.P9693026849725200628

namespace A016205

/-- `∑[A011557(n)]+2*a(n-1)` -/
def P9693026849725200628.Spec : Prop :=
  ∀ n, P9693026849725200628.a n = A016205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9693026849725200628.correct : P9693026849725200628.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016205] [A016205.P9693026849725200628.f1, A016205.P9693026849725200628.a, A016205.P10468132449793103415.a] [A011557, A011557.P11220211478167790856.a]

end A016205

/-! ## A016205.P9916423836935737202

`∑[A000079(n)]+10*a(n-1)` with `a(0)=1`
-/

namespace A016205.P9916423836935737202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 10 * a (n - 1)

end

end A016205.P9916423836935737202

namespace A016205

/-- `∑[A000079(n)]+10*a(n-1)` -/
def P9916423836935737202.Spec : Prop :=
  ∀ n, P9916423836935737202.a n = A016205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9916423836935737202.correct : P9916423836935737202.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016205] [A016205.P9916423836935737202.f1, A016205.P9916423836935737202.a, A016205.P10468132449793103415.a] [A000079, A000079.P10855139691139572931.a]

end A016205

/-! ## A016205.P18295011496244310973

`A000042(n+1)+2*a(n-1)` with `a(0)=1`
-/

namespace A016205.P18295011496244310973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000042 (n + 1) + 2 * a (n - 1)

end

end A016205.P18295011496244310973

namespace A016205

/-- `A000042(n+1)+2*a(n-1)` -/
def P18295011496244310973.Spec : Prop :=
  ∀ n, P18295011496244310973.a n = A016205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18295011496244310973.correct : P18295011496244310973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016205] [A016205.P18295011496244310973.a, A016205.P10468132449793103415.a] [A000042, A000042.P15089885815703470759.a]

end A016205

/-! ## A016205.P1634959821278852034

`A002275(n+1)+2*a(n-1)` with `a(0)=1`
-/

namespace A016205.P1634959821278852034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002275 (n + 1) + 2 * a (n - 1)

end

end A016205.P1634959821278852034

namespace A016205

/-- `A002275(n+1)+2*a(n-1)` -/
def P1634959821278852034.Spec : Prop :=
  ∀ n, P1634959821278852034.a n = A016205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1634959821278852034.correct : P1634959821278852034.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016205] [A016205.P1634959821278852034.a, A016205.P10468132449793103415.a] [A002275, A002275.P11331712682657475845.a]

end A016205

/-! ## A016205.P10808467087626490366

`A000225(n+1)+10*a(n-1)` with `a(0)=1`
-/

namespace A016205.P10808467087626490366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000225 (n + 1) + 10 * a (n - 1)

end

end A016205.P10808467087626490366

namespace A016205

/-- `A000225(n+1)+10*a(n-1)` -/
def P10808467087626490366.Spec : Prop :=
  ∀ n, P10808467087626490366.a n = A016205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10808467087626490366.correct : P10808467087626490366.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016205] [A016205.P10808467087626490366.a, A016205.P10468132449793103415.a] [A000225, A000225.P6535533121115206393.a]

end A016205

/-! ## A016205.P10022794261478432988

`2*A016215(n)-A016279(n)`
-/

namespace A016205.P10022794261478432988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016215 n - A016279 n

end

end A016205.P10022794261478432988

namespace A016205

/-- `2*A016215(n)-A016279(n)` -/
def P10022794261478432988.Spec : Prop :=
  ∀ n, P10022794261478432988.a n = A016205 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10022794261478432988.correct : P10022794261478432988.Spec := by
  sequence_tactic Tactics.common_recurrence [A016205] [A016205.P10022794261478432988.a, A016205.P10468132449793103415.a] [A016215, A016215.P9365550559352683158.a, A016279, A016279.P18218203448534516739.a] {expansion := "canonical", numerator := [1], denominator := [1, -13, 32, -20], common := [1, -27, 257, -1057, 2046, -1820, 600], part := [1, -27, 257, -1057, 2046, -1820, 600], cofactor := [1, -14, 43, -30], base := 6, partial_sum := 0, terms := [[[1], [1, -14, 43, -30], [1, -13, 32, -20], 0, 0, []], [[1], [1, -15, 56, -60], [1, -12, 21, -10], 0, 0, []]]}

end A016205

/-! ## A016205.P12827985339517413628

`2*A016225(n)-A021092(n)`
-/

namespace A016205.P12827985339517413628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016225 n - A021092 n

end

end A016205.P12827985339517413628

namespace A016205

/-- `2*A016225(n)-A021092(n)` -/
def P12827985339517413628.Spec : Prop :=
  ∀ n, P12827985339517413628.a n = A016205 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12827985339517413628.correct : P12827985339517413628.Spec := by
  sequence_tactic Tactics.common_recurrence [A016205] [A016205.P12827985339517413628.a, A016205.P10468132449793103415.a] [A016225, A016225.P13761311199362023966.a, A021092, A021092.P7941050826969412147.a] {expansion := "canonical", numerator := [1], denominator := [1, -13, 32, -20], common := [1, -28, 281, -1242, 2548, -2360, 800], part := [1, -28, 281, -1242, 2548, -2360, 800], cofactor := [1, -15, 54, -40], base := 6, partial_sum := 0, terms := [[[1], [1, -15, 54, -40], [1, -13, 32, -20], 0, 0, []], [[1], [1, -17, 84, -148, 80], [1, -11, 10], 0, 0, []]]}

end A016205

/-!
# A016206: Expansion of 1/((1-x)*(1-2x)*(1-11x)).

The programs for A016206, the canonical program `A016206.P1387093161979373157` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016206 has offset 0).

The definition of A016206 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+35x^2-22x^3))` (program `A016206.P1387093161979373157`, by `A016206.P1387093161979373157.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016206.P1387093161979373157

`ogf(1/(1-14x+35x^2-22x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016206

/-- `ogf(1/(1-14x+35x^2-22x^3))` -/
def P1387093161979373157.Spec : Prop :=
  ∀ n, P1387093161979373157.a n = A016206 n

theorem P1387093161979373157.correct : P1387093161979373157.Spec := by
  intro n
  simp only [A016206]

end A016206

/-! ## A016206.P13466425216225332674

`11*a(n-1)+2^(n+1)-1` with `a(0)=1`
-/

namespace A016206.P13466425216225332674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  11 * a (n - 1) + (2 ^ (n + 1) : ℤ) - 1

end

end A016206.P13466425216225332674

namespace A016206

/-- `11*a(n-1)+2^(n+1)-1` -/
def P13466425216225332674.Spec : Prop :=
  ∀ n, P13466425216225332674.a n = A016206 n

/-- Found by the tactic `generating_function`. -/
theorem P13466425216225332674.correct : P13466425216225332674.Spec := by
  sequence_tactic Tactics.generating_function [A016206] [A016206.P13466425216225332674.a, A016206.P1387093161979373157.a] [] {numerator := [1], denominator := [1, -14, 35, -22], expansion := "canonical", seeds := 1, shifts := [1], features := ["zpow"]}

end A016206

/-! ## A016206.P10484639703929935064

`(121*11^n-40*2^n+9)/90`
-/

namespace A016206.P10484639703929935064
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((121 * 11 ^ n : ℤ) - (40 * 2 ^ n : ℤ) + 9 : ℚ) / 90

end

end A016206.P10484639703929935064

namespace A016206

/-- `(121*11^n-40*2^n+9)/90` -/
def P10484639703929935064.Spec : Prop :=
  ∀ n, P10484639703929935064.a n = (A016206 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10484639703929935064.correct : P10484639703929935064.Spec := by
  sequence_tactic Tactics.generating_function [A016206] [A016206.P10484639703929935064.a, A016206.P1387093161979373157.a] [] {numerator := [1], denominator := [1, -14, 35, -22], expansion := "canonical", features := []}

end A016206

/-! ## A016206.P16667360575788673585

`∑[ogf(1/(1-13x+22x^2))]`
-/

namespace A016206.P16667360575788673585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -13, 22] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016206.P16667360575788673585

namespace A016206

/-- `∑[ogf(1/(1-13x+22x^2))]` -/
def P16667360575788673585.Spec : Prop :=
  ∀ n, P16667360575788673585.a n = A016206 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16667360575788673585.correct : P16667360575788673585.Spec := by
  sequence_tactic Tactics.common_recurrence [A016206] [A016206.P16667360575788673585.f1, A016206.P16667360575788673585.a, A016206.P1387093161979373157.a] [] {expansion := "canonical", numerator := [1], denominator := [1, -14, 35, -22], common := [1, -14, 35, -22], part := [1, -13, 22], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -13, 22], [1], 0, 0, []]]}

end A016206

/-! ## A016206.P17794852281454948571

`∑[2*a(n-1)+11^n]` with `a(0)=1`
-/

namespace A016206.P17794852281454948571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1) + 11 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016206.P17794852281454948571

namespace A016206

/-- `∑[2*a(n-1)+11^n]` -/
def P17794852281454948571.Spec : Prop :=
  ∀ n, (P17794852281454948571.a n : ℤ) = A016206 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17794852281454948571.correct : P17794852281454948571.Spec := by
  sequence_tactic Tactics.keepers_merged [A016206] [A016206.P17794852281454948571.f1, A016206.P17794852281454948571.a, A016206.P1387093161979373157.a] []

end A016206

/-! ## A016206.P2817544919482076173

`∑[11^n+a(n-1)+a(n-1)]` with `a(0)=1`
-/

namespace A016206.P2817544919482076173
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  11 ^ n + (f1 (n - 1) + f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016206.P2817544919482076173

namespace A016206

/-- `∑[11^n+a(n-1)+a(n-1)]` -/
def P2817544919482076173.Spec : Prop :=
  ∀ n, (P2817544919482076173.a n : ℤ) = A016206 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2817544919482076173.correct : P2817544919482076173.Spec := by
  sequence_tactic Tactics.offset_window_closers [A016206] [A016206.P2817544919482076173.f1, A016206.P2817544919482076173.a, A016206.P1387093161979373157.a] []

end A016206

/-! ## A016206.P9702435513715502121

`∑[A016135(n)]`
-/

namespace A016206.P9702435513715502121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016135 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016206.P9702435513715502121

namespace A016206

/-- `∑[A016135(n)]` -/
def P9702435513715502121.Spec : Prop :=
  ∀ n, P9702435513715502121.a n = A016206 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9702435513715502121.correct : P9702435513715502121.Spec := by
  sequence_tactic Tactics.common_recurrence [A016206] [A016206.P9702435513715502121.f1, A016206.P9702435513715502121.a, A016206.P1387093161979373157.a] [A016135, A016135.P11266976335477864340.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 35, -22], common := [1, -14, 35, -22], part := [1, -13, 22], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -13, 22], [1], 0, 0, []]]}

end A016206

/-! ## A016206.P6478730270605018394

`∑[A139740(n+1)/9]`
-/

namespace A016206.P6478730270605018394
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139740 (n + 1) : ℚ) / 9

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016206.P6478730270605018394

namespace A016206

/-- `∑[A139740(n+1)/9]` -/
def P6478730270605018394.Spec : Prop :=
  ∀ n, P6478730270605018394.a n = (A016206 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P6478730270605018394.correct : P6478730270605018394.Spec := by
  sequence_tactic Tactics.common_recurrence [A016206] [A016206.P6478730270605018394.f1, A016206.P6478730270605018394.a, A016206.P1387093161979373157.a] [A139740, A139740.P17446501700137771525.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 35, -22], common := [1, -14, 35, -22], part := [1, -13, 22], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016206

/-! ## A016206.P324211563460280977

`A126646(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A016206.P324211563460280977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A126646 n + 11 * a (n - 1)

end

end A016206.P324211563460280977

namespace A016206

/-- `A126646(n)+11*a(n-1)` -/
def P324211563460280977.Spec : Prop :=
  ∀ n, P324211563460280977.a n = A016206 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P324211563460280977.correct : P324211563460280977.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016206] [A016206.P324211563460280977.a, A016206.P1387093161979373157.a] [A126646, A126646.P3746310572697910447.a]

end A016206

/-! ## A016206.P7300749007145786235

`∑[A001020(n)+2*a(n-1)]` with `a(0)=1`
-/

namespace A016206.P7300749007145786235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A001020 n + 2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016206.P7300749007145786235

namespace A016206

/-- `∑[A001020(n)+2*a(n-1)]` -/
def P7300749007145786235.Spec : Prop :=
  ∀ n, P7300749007145786235.a n = A016206 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7300749007145786235.correct : P7300749007145786235.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016206] [A016206.P7300749007145786235.f1, A016206.P7300749007145786235.a, A016206.P1387093161979373157.a] [A001020, A001020.P6110418391945528251.a]

end A016206

/-!
# A016207: Expansion of g.f. 1/((1-x)*(1-2*x)*(1-12*x)).

The programs for A016207, the canonical program `A016207.P7933709714898111587` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016207 has offset 0).

The definition of A016207 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+38x^2-24x^3))` (program `A016207.P7933709714898111587`, by `A016207.P7933709714898111587.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016207.P7933709714898111587

`ogf(1/(1-15x+38x^2-24x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016207

/-- `ogf(1/(1-15x+38x^2-24x^3))` -/
def P7933709714898111587.Spec : Prop :=
  ∀ n, P7933709714898111587.a n = A016207 n

theorem P7933709714898111587.correct : P7933709714898111587.Spec := by
  intro n
  simp only [A016207]

end A016207

/-! ## A016207.P168413300872251632

`12*a(n-1)+2^(n+1)-1` with `a(0)=1`
-/

namespace A016207.P168413300872251632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  12 * a (n - 1) + (2 ^ (n + 1) : ℤ) - 1

end

end A016207.P168413300872251632

namespace A016207

/-- `12*a(n-1)+2^(n+1)-1` -/
def P168413300872251632.Spec : Prop :=
  ∀ n, P168413300872251632.a n = A016207 n

/-- Found by the tactic `generating_function`. -/
theorem P168413300872251632.correct : P168413300872251632.Spec := by
  sequence_tactic Tactics.generating_function [A016207] [A016207.P168413300872251632.a, A016207.P7933709714898111587.a] [] {numerator := [1], denominator := [1, -15, 38, -24], expansion := "canonical", seeds := 1, shifts := [1], features := ["zpow"]}

end A016207

/-! ## A016207.P13639242332627186175

`A016136(n+1)-A016125(n+1)`
-/

namespace A016207.P13639242332627186175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016136 (n + 1) - A016125 (n + 1)

end

end A016207.P13639242332627186175

namespace A016207

/-- `A016136(n+1)-A016125(n+1)` -/
def P13639242332627186175.Spec : Prop :=
  ∀ n, P13639242332627186175.a n = A016207 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13639242332627186175.correct : P13639242332627186175.Spec := by
  sequence_tactic Tactics.common_recurrence [A016207] [A016207.P13639242332627186175.a, A016207.P7933709714898111587.a] [A016125, A016125.P3021173108386415644.a, A016136, A016136.P1139936891097867026.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 38, -24], common := [1, -15, 38, -24], part := [1, -15, 38, -24], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1], [1, -13, 12], [1, -2], 1, 0, []], [[1], [1, -14, 24], [1, -1], 1, 0, []]]}

end A016207

/-! ## A016207.P5390845413822541090

`(72*12^n-22*2^n+5)/55`
-/

namespace A016207.P5390845413822541090
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((72 * 12 ^ n : ℤ) - (22 * 2 ^ n : ℤ) + 5 : ℚ) / 55

end

end A016207.P5390845413822541090

namespace A016207

/-- `(72*12^n-22*2^n+5)/55` -/
def P5390845413822541090.Spec : Prop :=
  ∀ n, P5390845413822541090.a n = (A016207 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5390845413822541090.correct : P5390845413822541090.Spec := by
  sequence_tactic Tactics.generating_function [A016207] [A016207.P5390845413822541090.a, A016207.P7933709714898111587.a] [] {numerator := [1], denominator := [1, -15, 38, -24], expansion := "canonical", features := []}

end A016207

/-! ## A016207.P1403700464792606801

`∑[ogf(1/(1-14x+24x^2))]`
-/

namespace A016207.P1403700464792606801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -14, 24] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016207.P1403700464792606801

namespace A016207

/-- `∑[ogf(1/(1-14x+24x^2))]` -/
def P1403700464792606801.Spec : Prop :=
  ∀ n, P1403700464792606801.a n = A016207 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1403700464792606801.correct : P1403700464792606801.Spec := by
  sequence_tactic Tactics.common_recurrence [A016207] [A016207.P1403700464792606801.f1, A016207.P1403700464792606801.a, A016207.P7933709714898111587.a] [] {expansion := "canonical", numerator := [1], denominator := [1, -15, 38, -24], common := [1, -15, 38, -24], part := [1, -14, 24], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -14, 24], [1], 0, 0, []]]}

end A016207

/-! ## A016207.P15381746547552409061

`∑[A016136(n)]`
-/

namespace A016207.P15381746547552409061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016136 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016207.P15381746547552409061

namespace A016207

/-- `∑[A016136(n)]` -/
def P15381746547552409061.Spec : Prop :=
  ∀ n, P15381746547552409061.a n = A016207 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15381746547552409061.correct : P15381746547552409061.Spec := by
  sequence_tactic Tactics.common_recurrence [A016207] [A016207.P15381746547552409061.f1, A016207.P15381746547552409061.a, A016207.P7933709714898111587.a] [A016136, A016136.P1139936891097867026.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 38, -24], common := [1, -15, 38, -24], part := [1, -14, 24], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -14, 24], [1], 0, 0, []]]}

end A016207

/-! ## A016207.P13530055819193940505

`A016125(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016207.P13530055819193940505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016125 n + 2 * a (n - 1)

end

end A016207.P13530055819193940505

namespace A016207

/-- `A016125(n)+2*a(n-1)` -/
def P13530055819193940505.Spec : Prop :=
  ∀ n, P13530055819193940505.a n = A016207 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13530055819193940505.correct : P13530055819193940505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016207] [A016207.P13530055819193940505.a, A016207.P7933709714898111587.a] [A016125, A016125.P3021173108386415644.a]

end A016207

/-! ## A016207.P18031716893455353009

`A126646(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A016207.P18031716893455353009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A126646 n + 12 * a (n - 1)

end

end A016207.P18031716893455353009

namespace A016207

/-- `A126646(n)+12*a(n-1)` -/
def P18031716893455353009.Spec : Prop :=
  ∀ n, P18031716893455353009.a n = A016207 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18031716893455353009.correct : P18031716893455353009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016207] [A016207.P18031716893455353009.a, A016207.P7933709714898111587.a] [A126646, A126646.P3746310572697910447.a]

end A016207

/-!
# A016208: Expansion of 1/((1-x)*(1-3*x)*(1-4*x)).

The programs for A016208, the canonical program `A016208.P12265354449877673901` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016208 has offset 0).

The definition of A016208 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+19x^2-12x^3))` (program `A016208.P12265354449877673901`, by `A016208.P12265354449877673901.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016208.P12265354449877673901

`ogf(1/(1-8x+19x^2-12x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016208

/-- `ogf(1/(1-8x+19x^2-12x^3))` -/
def P12265354449877673901.Spec : Prop :=
  ∀ n, P12265354449877673901.a n = A016208 n

theorem P12265354449877673901.correct : P12265354449877673901.Spec := by
  intro n
  simp only [A016208]

end A016208

/-! ## A016208.P2990751310479461956

`7*a(n-1)-12*a(n-2)+1` with `a(0)=1, a(1)=8`
-/

namespace A016208.P2990751310479461956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  7 * a (n - 1) - 12 * a (n - 2) + 1

end

end A016208.P2990751310479461956

namespace A016208

/-- `7*a(n-1)-12*a(n-2)+1` -/
def P2990751310479461956.Spec : Prop :=
  ∀ n, P2990751310479461956.a n = A016208 n

/-- Found by the tactic `generating_function`. -/
theorem P2990751310479461956.correct : P2990751310479461956.Spec := by
  sequence_tactic Tactics.generating_function [A016208] [A016208.P2990751310479461956.a, A016208.P12265354449877673901.a] [] {numerator := [1], denominator := [1, -8, 19, -12], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016208

/-! ## A016208.P4049864259930698855

`16*4^n/3+1/6-9*3^n/2`
-/

namespace A016208.P4049864259930698855
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (16 * 4 ^ n : ℚ) / 3 + (1 : ℚ) / 6 - (9 * 3 ^ n : ℚ) / 2

end

end A016208.P4049864259930698855

namespace A016208

/-- `16*4^n/3+1/6-9*3^n/2` -/
def P4049864259930698855.Spec : Prop :=
  ∀ n, P4049864259930698855.a n = (A016208 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4049864259930698855.correct : P4049864259930698855.Spec := by
  sequence_tactic Tactics.generating_function [A016208] [A016208.P4049864259930698855.a, A016208.P12265354449877673901.a] [] {numerator := [1], denominator := [1, -8, 19, -12], expansion := "canonical", features := []}

end A016208

/-! ## A016208.P11979459517733272629

`∑[ogf(1/(1-7x+12x^2))]`
-/

namespace A016208.P11979459517733272629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -7, 12] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016208.P11979459517733272629

namespace A016208

/-- `∑[ogf(1/(1-7x+12x^2))]` -/
def P11979459517733272629.Spec : Prop :=
  ∀ n, P11979459517733272629.a n = A016208 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11979459517733272629.correct : P11979459517733272629.Spec := by
  sequence_tactic Tactics.common_recurrence [A016208] [A016208.P11979459517733272629.f1, A016208.P11979459517733272629.a, A016208.P12265354449877673901.a] [] {expansion := "canonical", numerator := [1], denominator := [1, -8, 19, -12], common := [1, -8, 19, -12], part := [1, -7, 12], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -7, 12], [1], 0, 0, []]]}

end A016208

/-! ## A016208.P1897537656859991655

`∑[3*a(n-1)+4^n]` with `a(0)=1`
-/

namespace A016208.P1897537656859991655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1) + 4 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016208.P1897537656859991655

namespace A016208

/-- `∑[3*a(n-1)+4^n]` -/
def P1897537656859991655.Spec : Prop :=
  ∀ n, (P1897537656859991655.a n : ℤ) = A016208 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1897537656859991655.correct : P1897537656859991655.Spec := by
  sequence_tactic Tactics.keepers_merged [A016208] [A016208.P1897537656859991655.f1, A016208.P1897537656859991655.a, A016208.P12265354449877673901.a] []

end A016208

/-! ## A016208.P4222832898406303748

`∑[∑{#}[n, 3^(n-#)*4^#]]`
-/

namespace A016208.P4222832898406303748
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (4 ^ k : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016208.P4222832898406303748

namespace A016208

/-- `∑[∑{#}[n, 3^(n-#)*4^#]]` -/
def P4222832898406303748.Spec : Prop :=
  ∀ n, P4222832898406303748.a n = (A016208 n : ℚ)

end A016208

/-! ## A016208.P1835453439271106875

`∑[3*a(n-1)]+4*a(n-1)` with `a(0)=1`
-/

namespace A016208.P1835453439271106875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4 * a (n - 1)

end

end A016208.P1835453439271106875

namespace A016208

/-- `∑[3*a(n-1)]+4*a(n-1)` -/
def P1835453439271106875.Spec : Prop :=
  ∀ n, (P1835453439271106875.a n : ℤ) = A016208 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1835453439271106875.correct : P1835453439271106875.Spec := by
  sequence_tactic Tactics.keepers_merged [A016208] [A016208.P1835453439271106875.f1, A016208.P1835453439271106875.a, A016208.P12265354449877673901.a] []

end A016208

/-! ## A016208.P17416800385866616388

`a(n-1)+4^(n+1)-3^(n+1)` with `a(0)=1`
-/

namespace A016208.P17416800385866616388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (4 ^ (n + 1) : ℤ) - (3 ^ (n + 1) : ℤ)

end

end A016208.P17416800385866616388

namespace A016208

/-- `a(n-1)+4^(n+1)-3^(n+1)` -/
def P17416800385866616388.Spec : Prop :=
  ∀ n, P17416800385866616388.a n = A016208 n

/-- Found by the tactic `generating_function`. -/
theorem P17416800385866616388.correct : P17416800385866616388.Spec := by
  sequence_tactic Tactics.generating_function [A016208] [A016208.P17416800385866616388.a, A016208.P12265354449877673901.a] [] {numerator := [1], denominator := [1, -8, 19, -12], expansion := "canonical", seeds := 1, shifts := [1], features := ["zpow"]}

end A016208

/-! ## A016208.P442638556509845102

`∑[∑[A255463(n)]]`
-/

namespace A016208.P442638556509845102
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255463 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016208.P442638556509845102

namespace A016208

/-- `∑[∑[A255463(n)]]` -/
def P442638556509845102.Spec : Prop :=
  ∀ n, P442638556509845102.a n = A016208 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P442638556509845102.correct : P442638556509845102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016208] [A016208.P442638556509845102.f2, A016208.P442638556509845102.f1, A016208.P442638556509845102.a, A016208.P12265354449877673901.a] [A255463, A255463.P6563478060669698748.a]

end A016208

/-! ## A016208.P3713562656770976650

`∑[A005061(n+1)]`
-/

namespace A016208.P3713562656770976650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005061 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016208.P3713562656770976650

namespace A016208

/-- `∑[A005061(n+1)]` -/
def P3713562656770976650.Spec : Prop :=
  ∀ n, P3713562656770976650.a n = A016208 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3713562656770976650.correct : P3713562656770976650.Spec := by
  sequence_tactic Tactics.common_recurrence [A016208] [A016208.P3713562656770976650.f1, A016208.P3713562656770976650.a, A016208.P12265354449877673901.a] [A005061, A005061.P16496871994776631977.a] {expansion := "canonical", numerator := [1], denominator := [1, -8, 19, -12], common := [1, -8, 19, -12], part := [1, -7, 12], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016208

/-! ## A016208.P1181363557733010612

`A000773(2*n+5)`
-/

namespace A016208.P1181363557733010612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000773 (2 * n + 5)

end

end A016208.P1181363557733010612

namespace A016208

/-- `A000773(2*n+5)` -/
def P1181363557733010612.Spec : Prop :=
  ∀ n, P1181363557733010612.a n = A016208 n

end A016208

/-! ## A016208.P12812370657794851137

`∑[A155609(n+1)-1]`
-/

namespace A016208.P12812370657794851137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155609 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016208.P12812370657794851137

namespace A016208

/-- `∑[A155609(n+1)-1]` -/
def P12812370657794851137.Spec : Prop :=
  ∀ n, P12812370657794851137.a n = A016208 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12812370657794851137.correct : P12812370657794851137.Spec := by
  sequence_tactic Tactics.common_recurrence [A016208] [A016208.P12812370657794851137.f1, A016208.P12812370657794851137.a, A016208.P12265354449877673901.a] [A155609, A155609.P4227555059231911855.a] {expansion := "canonical", numerator := [1], denominator := [1, -8, 19, -12], common := [1, -8, 19, -12], part := [1, -7, 12], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016208

/-! ## A016208.P15924190887264414597

`∑[A360876(n+1)-2]`
-/

namespace A016208.P15924190887264414597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360876 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016208.P15924190887264414597

namespace A016208

/-- `∑[A360876(n+1)-2]` -/
def P15924190887264414597.Spec : Prop :=
  ∀ n, P15924190887264414597.a n = A016208 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15924190887264414597.correct : P15924190887264414597.Spec := by
  sequence_tactic Tactics.common_recurrence [A016208] [A016208.P15924190887264414597.f1, A016208.P15924190887264414597.a, A016208.P12265354449877673901.a] [A360876, A360876.P16985465090734843350.a] {expansion := "canonical", numerator := [1], denominator := [1, -8, 19, -12], common := [1, -8, 19, -12], part := [1, -7, 12], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016208

/-! ## A016208.P13104116543935418771

`∑[A167762(2*(n+1))]`
-/

namespace A016208.P13104116543935418771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167762 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016208.P13104116543935418771

namespace A016208

/-- `∑[A167762(2*(n+1))]` -/
def P13104116543935418771.Spec : Prop :=
  ∀ n, P13104116543935418771.a n = A016208 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P13104116543935418771.correct : P13104116543935418771.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A016208] [A016208.P13104116543935418771.f1, A016208.P13104116543935418771.a, A016208.P12265354449877673901.a] [A167762, A167762.P16084922370431159347.a]

end A016208

/-! ## A016208.P2807323710271618221

`∑[A167936(2*(n+1))]`
-/

namespace A016208.P2807323710271618221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167936 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016208.P2807323710271618221

namespace A016208

/-- `∑[A167936(2*(n+1))]` -/
def P2807323710271618221.Spec : Prop :=
  ∀ n, P2807323710271618221.a n = A016208 n

end A016208

/-! ## A016208.P13747655665200017624

`∑[A145544(n+1)/4]`
-/

namespace A016208.P13747655665200017624
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145544 (n + 1) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016208.P13747655665200017624

namespace A016208

/-- `∑[A145544(n+1)/4]` -/
def P13747655665200017624.Spec : Prop :=
  ∀ n, P13747655665200017624.a n = (A016208 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13747655665200017624.correct : P13747655665200017624.Spec := by
  sequence_tactic Tactics.common_recurrence [A016208] [A016208.P13747655665200017624.f1, A016208.P13747655665200017624.a, A016208.P12265354449877673901.a] [A145544, A145544.P9258553219898118840.a] {expansion := "canonical", numerator := [1], denominator := [1, -8, 19, -12], common := [1, -8, 19, -12], part := [1, -7, 12], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016208

/-! ## A016208.P13240560540298462361

`A304974(2*n+5)/2`
-/

namespace A016208.P13240560540298462361
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A304974 (2 * n + 5) : ℚ) / 2

end

end A016208.P13240560540298462361

namespace A016208

/-- `A304974(2*n+5)/2` -/
def P13240560540298462361.Spec : Prop :=
  ∀ n, P13240560540298462361.a n = (A016208 n : ℚ)

end A016208

/-! ## A016208.P17013028725077854350

`∑{#}[n, C(n, #)*A085277(#)]`
-/

namespace A016208.P17013028725077854350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A085277 k

end

end A016208.P17013028725077854350

namespace A016208

/-- `∑{#}[n, C(n, #)*A085277(#)]` -/
def P17013028725077854350.Spec : Prop :=
  ∀ n, P17013028725077854350.a n = A016208 n

end A016208

/-! ## A016208.P140063682863705848

`∑[A284850(n+1)+n+1]`
-/

namespace A016208.P140063682863705848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284850 (n + 1) + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016208.P140063682863705848

namespace A016208

/-- `∑[A284850(n+1)+n+1]` -/
def P140063682863705848.Spec : Prop :=
  ∀ n, P140063682863705848.a n = A016208 n

/-- Found by the tactic `common_recurrence`. -/
theorem P140063682863705848.correct : P140063682863705848.Spec := by
  sequence_tactic Tactics.common_recurrence [A016208] [A016208.P140063682863705848.f1, A016208.P140063682863705848.a, A016208.P12265354449877673901.a] [A284850, A284850.P16744737997228673768.a] {expansion := "canonical", numerator := [1], denominator := [1, -8, 19, -12], common := [1, -8, 19, -12], part := [1, -7, 12], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016208

/-! ## A016208.P15926374821139371138

`(A171477(n)+A016269(n))/2`
-/

namespace A016208.P15926374821139371138
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A171477 n + A016269 n : ℚ) / 2

end

end A016208.P15926374821139371138

namespace A016208

/-- `(A171477(n)+A016269(n))/2` -/
def P15926374821139371138.Spec : Prop :=
  ∀ n, P15926374821139371138.a n = (A016208 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15926374821139371138.correct : P15926374821139371138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016208] [A016208.P15926374821139371138.a, A016208.P12265354449877673901.a] [A016269, A016269.P629723056826128420.a, A171477, A171477.P14400577644854713326.a]

end A016208

/-!
# A016209: Expansion of 1/((1-x)(1-3x)(1-5x)).

The programs for A016209, the canonical program `A016209.P3978607685772921139` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016209 has offset 0).

The definition of A016209 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-9x+23x^2-15x^3))` (program `A016209.P3978607685772921139`, by `A016209.P3978607685772921139.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016209.P3978607685772921139

`ogf(1/(1-9x+23x^2-15x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016209

/-- `ogf(1/(1-9x+23x^2-15x^3))` -/
def P3978607685772921139.Spec : Prop :=
  ∀ n, P3978607685772921139.a n = A016209 n

theorem P3978607685772921139.correct : P3978607685772921139.Spec := by
  intro n
  simp only [A016209]

end A016209

/-! ## A016209.P10071193789235118769

`8*a(n-1)-15*a(n-2)+1` with `a(0)=1, a(1)=9`
-/

namespace A016209.P10071193789235118769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9] fun n a =>
  8 * a (n - 1) - 15 * a (n - 2) + 1

end

end A016209.P10071193789235118769

namespace A016209

/-- `8*a(n-1)-15*a(n-2)+1` -/
def P10071193789235118769.Spec : Prop :=
  ∀ n, P10071193789235118769.a n = A016209 n

/-- Found by the tactic `generating_function`. -/
theorem P10071193789235118769.correct : P10071193789235118769.Spec := by
  sequence_tactic Tactics.generating_function [A016209] [A016209.P10071193789235118769.a, A016209.P3978607685772921139.a] [] {numerator := [1], denominator := [1, -9, 23, -15], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016209

/-! ## A016209.P14602303880103816740

`a(n-1)+A005059(n+1)` with `a(0)=1`
-/

namespace A016209.P14602303880103816740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A005059 (n + 1)

end

end A016209.P14602303880103816740

namespace A016209

/-- `a(n-1)+A005059(n+1)` -/
def P14602303880103816740.Spec : Prop :=
  ∀ n, P14602303880103816740.a n = A016209 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14602303880103816740.correct : P14602303880103816740.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016209] [A016209.P14602303880103816740.a, A016209.P3978607685772921139.a] [A005059, A005059.P6285211703840618083.a]

end A016209

/-! ## A016209.P3411250898741376956

`(5^(n+2)-2*3^(n+2)+1)/8`
-/

namespace A016209.P3411250898741376956
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 ^ (n + 2) : ℤ) - (2 * 3 ^ (n + 2) : ℤ) + 1 : ℚ) / 8

end

end A016209.P3411250898741376956

namespace A016209

/-- `(5^(n+2)-2*3^(n+2)+1)/8` -/
def P3411250898741376956.Spec : Prop :=
  ∀ n, P3411250898741376956.a n = (A016209 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3411250898741376956.correct : P3411250898741376956.Spec := by
  sequence_tactic Tactics.generating_function [A016209] [A016209.P3411250898741376956.a, A016209.P3978607685772921139.a] [] {numerator := [1], denominator := [1, -9, 23, -15], expansion := "canonical", features := ["zpow"]}

end A016209

/-! ## A016209.P12828749220507577589

`∑[ogf(1/(1-8x+15x^2))]`
-/

namespace A016209.P12828749220507577589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -8, 15] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016209.P12828749220507577589

namespace A016209

/-- `∑[ogf(1/(1-8x+15x^2))]` -/
def P12828749220507577589.Spec : Prop :=
  ∀ n, P12828749220507577589.a n = A016209 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12828749220507577589.correct : P12828749220507577589.Spec := by
  sequence_tactic Tactics.common_recurrence [A016209] [A016209.P12828749220507577589.f1, A016209.P12828749220507577589.a, A016209.P3978607685772921139.a] [] {expansion := "canonical", numerator := [1], denominator := [1, -9, 23, -15], common := [1, -9, 23, -15], part := [1, -8, 15], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -8, 15], [1], 0, 0, []]]}

end A016209

/-! ## A016209.P7951268493221468060

`∑[3^n+5*a(n-1)]` with `a(0)=1`
-/

namespace A016209.P7951268493221468060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 ^ n + 5 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016209.P7951268493221468060

namespace A016209

/-- `∑[3^n+5*a(n-1)]` -/
def P7951268493221468060.Spec : Prop :=
  ∀ n, (P7951268493221468060.a n : ℤ) = A016209 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7951268493221468060.correct : P7951268493221468060.Spec := by
  sequence_tactic Tactics.keepers_merged [A016209] [A016209.P7951268493221468060.f1, A016209.P7951268493221468060.a, A016209.P3978607685772921139.a] []

end A016209

/-! ## A016209.P7056560370854747778

`∑[3*a(n-1)]+5*a(n-1)` with `a(0)=1`
-/

namespace A016209.P7056560370854747778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 5 * a (n - 1)

end

end A016209.P7056560370854747778

namespace A016209

/-- `∑[3*a(n-1)]+5*a(n-1)` -/
def P7056560370854747778.Spec : Prop :=
  ∀ n, (P7056560370854747778.a n : ℤ) = A016209 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7056560370854747778.correct : P7056560370854747778.Spec := by
  sequence_tactic Tactics.keepers_merged [A016209] [A016209.P7056560370854747778.f1, A016209.P7056560370854747778.a, A016209.P3978607685772921139.a] []

end A016209

/-! ## A016209.P1528729174927466043

`∑[∑[A081625(n)]]`
-/

namespace A016209.P1528729174927466043
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081625 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016209.P1528729174927466043

namespace A016209

/-- `∑[∑[A081625(n)]]` -/
def P1528729174927466043.Spec : Prop :=
  ∀ n, P1528729174927466043.a n = A016209 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1528729174927466043.correct : P1528729174927466043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016209] [A016209.P1528729174927466043.f2, A016209.P1528729174927466043.f1, A016209.P1528729174927466043.a, A016209.P3978607685772921139.a] [A081625, A081625.P15993094883941142123.a]

end A016209

/-! ## A016209.P8329238592337659783

`∑[A005059(n+1)]`
-/

namespace A016209.P8329238592337659783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005059 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016209.P8329238592337659783

namespace A016209

/-- `∑[A005059(n+1)]` -/
def P8329238592337659783.Spec : Prop :=
  ∀ n, P8329238592337659783.a n = A016209 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8329238592337659783.correct : P8329238592337659783.Spec := by
  sequence_tactic Tactics.common_recurrence [A016209] [A016209.P8329238592337659783.f1, A016209.P8329238592337659783.a, A016209.P3978607685772921139.a] [A005059, A005059.P6285211703840618083.a] {expansion := "canonical", numerator := [1], denominator := [1, -9, 23, -15], common := [1, -9, 23, -15], part := [1, -8, 15], cofactor := [1], base := 3, partial_sum := 1, terms := [[[0, 0], [1, -8, 15], [1], 1, 0, [2, 1, 2]]]}

end A016209

/-! ## A016209.P11618780974364580376

`A080961(n)+a(n-2)` with `a(0)=1, a(1)=9`
-/

namespace A016209.P11618780974364580376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9] fun n a =>
  A080961 n + a (n - 2)

end

end A016209.P11618780974364580376

namespace A016209

/-- `A080961(n)+a(n-2)` -/
def P11618780974364580376.Spec : Prop :=
  ∀ n, P11618780974364580376.a n = A016209 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11618780974364580376.correct : P11618780974364580376.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016209] [A016209.P11618780974364580376.a, A016209.P3978607685772921139.a] [A080961, A080961.P1114474454142421684.a]

end A016209

/-! ## A016209.P507122586468371056

`3*a(n-1)+A104891(n)+1` with `a(0)=1`
-/

namespace A016209.P507122586468371056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + (A104891 n + 1)

end

end A016209.P507122586468371056

namespace A016209

/-- `3*a(n-1)+A104891(n)+1` -/
def P507122586468371056.Spec : Prop :=
  ∀ n, P507122586468371056.a n = A016209 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P507122586468371056.correct : P507122586468371056.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016209] [A016209.P507122586468371056.a, A016209.P3978607685772921139.a] [A104891, A104891.P2863939410417364905.a]

end A016209

/-! ## A016209.P8526344631740962331

`2*A014827(n+1)-A000340(n)`
-/

namespace A016209.P8526344631740962331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014827 (n + 1) - A000340 n

end

end A016209.P8526344631740962331

namespace A016209

/-- `2*A014827(n+1)-A000340(n)` -/
def P8526344631740962331.Spec : Prop :=
  ∀ n, P8526344631740962331.a n = A016209 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8526344631740962331.correct : P8526344631740962331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016209] [A016209.P8526344631740962331.a, A016209.P3978607685772921139.a] [A000340, A000340.P8002258449431788932.a, A014827, A014827.P12182837730254525356.a]

end A016209

/-! ## A016209.P5272952576965623773

`A005059(n+1)+A007798(n+1)/2`
-/

namespace A016209.P5272952576965623773
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005059 (n + 1) : ℚ) + (A007798 (n + 1) : ℚ) / 2

end

end A016209.P5272952576965623773

namespace A016209

/-- `A005059(n+1)+A007798(n+1)/2` -/
def P5272952576965623773.Spec : Prop :=
  ∀ n, P5272952576965623773.a n = (A016209 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5272952576965623773.correct : P5272952576965623773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016209] [A016209.P5272952576965623773.a, A016209.P3978607685772921139.a] [A005059, A005059.P6285211703840618083.a, A007798, A007798.P3646928430632063612.a]

end A016209

/-! ## A016209.P835236521784475019

`A016273(n)+A016273(n)-∑[A016273(n)]`
-/

namespace A016209.P835236521784475019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016273 n + (A016273 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016209.P835236521784475019

namespace A016209

/-- `A016273(n)+A016273(n)-∑[A016273(n)]` -/
def P835236521784475019.Spec : Prop :=
  ∀ n, P835236521784475019.a n = A016209 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P835236521784475019.correct : P835236521784475019.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016209] [A016209.P835236521784475019.f1, A016209.P835236521784475019.a, A016209.P3978607685772921139.a] [A016273, A016273.P7529474171696526174.a]

end A016209

/-! ## A016209.P16246793909535308342

`2*A016273(n)-∑[A016273(n)]`
-/

namespace A016209.P16246793909535308342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016273 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016209.P16246793909535308342

namespace A016209

/-- `2*A016273(n)-∑[A016273(n)]` -/
def P16246793909535308342.Spec : Prop :=
  ∀ n, P16246793909535308342.a n = A016209 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16246793909535308342.correct : P16246793909535308342.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016209] [A016209.P16246793909535308342.f1, A016209.P16246793909535308342.a, A016209.P3978607685772921139.a] [A016273, A016273.P7529474171696526174.a]

end A016209

/-!
# A016210: Inverse of 2201st cyclotomic polynomial.

The programs for A016210, there is no canonical definition to state claims against.
-/

/-! ## A016210.P12772792739932827623

`A016272(comp[A326683(2*n+3)+A198778(3*n+2)])`
-/

namespace A016210.P12772792739932827623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326683 (2 * n + 3) + A198778 (3 * n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016272 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A016210.P12772792739932827623

/-! ## A016210.P17274210782075520784

`A016272(n+2)^(A015952(3*n+4)+1)`
-/

namespace A016210.P17274210782075520784
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016272 (n + 2) : ℚ) ^ (A015952 (3 * n + 4) + 1 : ℤ)

end

end A016210.P17274210782075520784

/-! ## A016210.P1089143405082765703

`A016068(A233583(n+1)-A341281(n+1))`
-/

namespace A016210.P1089143405082765703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016068 (A233583 (n + 1) - A341281 (n + 1)).toNat

end

end A016210.P1089143405082765703

/-! ## A016210.P7759858275495763192

`A016272(comp[A198778(3*n+2)+A198778(3*n+2)])`
-/

namespace A016210.P7759858275495763192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198778 (3 * n + 2) + A198778 (3 * n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016272 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A016210.P7759858275495763192

/-! ## A016210.P2613941274197528269

`A016272(comp[A309496(n+1)+A198778(3*n+2)])`
-/

namespace A016210.P2613941274197528269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309496 (n + 1) + A198778 (3 * n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016272 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A016210.P2613941274197528269

/-! ## A016210.P7065081586851392189

`A016272(comp[A198778(3*n+2)+n])`
-/

namespace A016210.P7065081586851392189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198778 (3 * n + 2) + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016272 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A016210.P7065081586851392189

/-! ## A016210.P2696833985581795021

`∑[A014034(A001222(n+1)*A181802(n+1))]`
-/

namespace A016210.P2696833985581795021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014034 (A001222 (n + 1) * A181802 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016210.P2696833985581795021

/-! ## A016210.P3665899767123877826

`1-∑[val(1+A400134(n+2), 16)]`
-/

namespace A016210.P3665899767123877826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 + A400134 (n + 2)).toNat 16

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A016210.P3665899767123877826

/-! ## A016210.P17317411521104889937

`1-∑[char[A293659(∑[T(n-1,k)+2])]]%3` with `a(0)=4, a(1)=-2, a(2)=1`
-/

namespace A016210.P17317411521104889937
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [4, -2, 1] fun n f3 =>
  SequenceMachineLib.triUp f3 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293659 (∑ j ∈ Finset.range (n + 1), f3 j).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (((∑ j ∈ Finset.range (n + 1), f1 j) % 3 : ℕ) : ℤ)

end

end A016210.P17317411521104889937

/-! ## A016210.P305678967764383081

`1-∑[char[A293659(A321405(n+3))]]`
-/

namespace A016210.P305678967764383081
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293659 (A321405 (n + 3)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A016210.P305678967764383081

/-!
# A016211: Expansion of 1/((1-x)(1-3x)(1-6x)).

The programs for A016211, the canonical program `A016211.P5068018464670714855` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016211 has offset 0).

The definition of A016211 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+27x^2-18x^3))` (program `A016211.P5068018464670714855`, by `A016211.P5068018464670714855.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016211.P5068018464670714855

`ogf(1/(1-10x+27x^2-18x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016211

/-- `ogf(1/(1-10x+27x^2-18x^3))` -/
def P5068018464670714855.Spec : Prop :=
  ∀ n, P5068018464670714855.a n = A016211 n

theorem P5068018464670714855.correct : P5068018464670714855.Spec := by
  intro n
  simp only [A016211]

end A016211

/-! ## A016211.P18368459461635959628

`∑{#}[n, 2^(#-1)*(3^(n+1)-3^#)]`
-/

namespace A016211.P18368459461635959628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (2 : ℚ) ^ ((k : ℤ) - 1 : ℤ) * ((3 ^ (n + 1) : ℤ) - (3 ^ k : ℤ) : ℚ)

end

end A016211.P18368459461635959628

namespace A016211

/-- `∑{#}[n, 2^(#-1)*(3^(n+1)-3^#)]` -/
def P18368459461635959628.Spec : Prop :=
  ∀ n, P18368459461635959628.a n = (A016211 n : ℚ)

end A016211

/-! ## A016211.P965501781453294862

`9*a(n-1)-18*a(n-2)+1` with `a(0)=1, a(1)=10`
-/

namespace A016211.P965501781453294862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  9 * a (n - 1) - 18 * a (n - 2) + 1

end

end A016211.P965501781453294862

namespace A016211

/-- `9*a(n-1)-18*a(n-2)+1` -/
def P965501781453294862.Spec : Prop :=
  ∀ n, P965501781453294862.a n = A016211 n

/-- Found by the tactic `generating_function`. -/
theorem P965501781453294862.correct : P965501781453294862.Spec := by
  sequence_tactic Tactics.generating_function [A016211] [A016211.P965501781453294862.a, A016211.P5068018464670714855.a] [] {numerator := [1], denominator := [1, -10, 27, -18], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016211

/-! ## A016211.P4383436198388018729

`2*6^(n+1)/5-3^(n+1)/2+1/10`
-/

namespace A016211.P4383436198388018729
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * 6 ^ (n + 1) : ℚ) / 5 - (3 ^ (n + 1) : ℚ) / 2 + (1 : ℚ) / 10

end

end A016211.P4383436198388018729

namespace A016211

/-- `2*6^(n+1)/5-3^(n+1)/2+1/10` -/
def P4383436198388018729.Spec : Prop :=
  ∀ n, P4383436198388018729.a n = (A016211 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4383436198388018729.correct : P4383436198388018729.Spec := by
  sequence_tactic Tactics.generating_function [A016211] [A016211.P4383436198388018729.a, A016211.P5068018464670714855.a] [] {numerator := [1], denominator := [1, -10, 27, -18], expansion := "canonical", features := []}

end A016211

/-! ## A016211.P2233807483198779444

`∑[ogf(1/(1-9x+18x^2))]`
-/

namespace A016211.P2233807483198779444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -9, 18] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016211.P2233807483198779444

namespace A016211

/-- `∑[ogf(1/(1-9x+18x^2))]` -/
def P2233807483198779444.Spec : Prop :=
  ∀ n, P2233807483198779444.a n = A016211 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2233807483198779444.correct : P2233807483198779444.Spec := by
  sequence_tactic Tactics.common_recurrence [A016211] [A016211.P2233807483198779444.f1, A016211.P2233807483198779444.a, A016211.P5068018464670714855.a] [] {expansion := "canonical", numerator := [1], denominator := [1, -10, 27, -18], common := [1, -10, 27, -18], part := [1, -9, 18], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -9, 18], [1], 0, 0, []]]}

end A016211

/-! ## A016211.P14492592031330395799

`∑[3*a(n-1)]+6*a(n-1)` with `a(0)=1`
-/

namespace A016211.P14492592031330395799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6 * a (n - 1)

end

end A016211.P14492592031330395799

namespace A016211

/-- `∑[3*a(n-1)]+6*a(n-1)` -/
def P14492592031330395799.Spec : Prop :=
  ∀ n, (P14492592031330395799.a n : ℤ) = A016211 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14492592031330395799.correct : P14492592031330395799.Spec := by
  sequence_tactic Tactics.keepers_merged [A016211] [A016211.P14492592031330395799.f1, A016211.P14492592031330395799.a, A016211.P5068018464670714855.a] []

end A016211

/-! ## A016211.P5809183322370259284

`∑[A016137(n)]`
-/

namespace A016211.P5809183322370259284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016137 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016211.P5809183322370259284

namespace A016211

/-- `∑[A016137(n)]` -/
def P5809183322370259284.Spec : Prop :=
  ∀ n, P5809183322370259284.a n = A016211 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5809183322370259284.correct : P5809183322370259284.Spec := by
  sequence_tactic Tactics.common_recurrence [A016211] [A016211.P5809183322370259284.f1, A016211.P5809183322370259284.a, A016211.P5068018464670714855.a] [A016137, A016137.P7110789781281524155.a] {expansion := "canonical", numerator := [1], denominator := [1, -10, 27, -18], common := [1, -10, 27, -18], part := [1, -9, 18], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -9, 18], [1], 0, 0, []]]}

end A016211

/-! ## A016211.P16135460497692189198

`∑[A060589(n+1)]/2`
-/

namespace A016211.P16135460497692189198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060589 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A016211.P16135460497692189198

namespace A016211

/-- `∑[A060589(n+1)]/2` -/
def P16135460497692189198.Spec : Prop :=
  ∀ n, P16135460497692189198.a n = (A016211 n : ℚ)

end A016211

/-! ## A016211.P1279268229403556973

`A080248(A000217(n+2)+2)`
-/

namespace A016211.P1279268229403556973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080248 (A000217 (n + 2) + 2).toNat

end

end A016211.P1279268229403556973

namespace A016211

/-- `A080248(A000217(n+2)+2)` -/
def P1279268229403556973.Spec : Prop :=
  ∀ n, P1279268229403556973.a n = A016211 n

end A016211

/-!
# A016212: Expansion of 1/((1-x)*(1-3*x)*(1-7*x)).

The programs for A016212, the canonical program `A016212.P2905293140480455599` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016212 has offset 0).

The definition of A016212 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-11x+31x^2-21x^3))` (program `A016212.P2905293140480455599`, by `A016212.P2905293140480455599.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016212.P2905293140480455599

`ogf(1/(1-11x+31x^2-21x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016212

/-- `ogf(1/(1-11x+31x^2-21x^3))` -/
def P2905293140480455599.Spec : Prop :=
  ∀ n, P2905293140480455599.a n = A016212 n

theorem P2905293140480455599.correct : P2905293140480455599.Spec := by
  intro n
  simp only [A016212]

end A016212

/-! ## A016212.P596155912573033295

`1+10*a(n-1)-21*a(n-2)` with `a(0)=1, a(1)=11`
-/

namespace A016212.P596155912573033295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n a =>
  1 + (10 * a (n - 1) - 21 * a (n - 2))

end

end A016212.P596155912573033295

namespace A016212

/-- `1+10*a(n-1)-21*a(n-2)` -/
def P596155912573033295.Spec : Prop :=
  ∀ n, P596155912573033295.a n = A016212 n

/-- Found by the tactic `generating_function`. -/
theorem P596155912573033295.correct : P596155912573033295.Spec := by
  sequence_tactic Tactics.generating_function [A016212] [A016212.P596155912573033295.a, A016212.P2905293140480455599.a] [] {numerator := [1], denominator := [1, -11, 31, -21], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016212

/-! ## A016212.P3790649634388057759

`(7^(n+2)-3^(n+3)+2)/24`
-/

namespace A016212.P3790649634388057759
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ (n + 2) : ℤ) - (3 ^ (n + 3) : ℤ) + 2 : ℚ) / 24

end

end A016212.P3790649634388057759

namespace A016212

/-- `(7^(n+2)-3^(n+3)+2)/24` -/
def P3790649634388057759.Spec : Prop :=
  ∀ n, P3790649634388057759.a n = (A016212 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3790649634388057759.correct : P3790649634388057759.Spec := by
  sequence_tactic Tactics.generating_function [A016212] [A016212.P3790649634388057759.a, A016212.P2905293140480455599.a] [] {numerator := [1], denominator := [1, -11, 31, -21], expansion := "canonical", features := ["zpow"]}

end A016212

/-! ## A016212.P12563629889575904705

`∑[ogf(1/(1-10x+21x^2))]`
-/

namespace A016212.P12563629889575904705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 21] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016212.P12563629889575904705

namespace A016212

/-- `∑[ogf(1/(1-10x+21x^2))]` -/
def P12563629889575904705.Spec : Prop :=
  ∀ n, P12563629889575904705.a n = A016212 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12563629889575904705.correct : P12563629889575904705.Spec := by
  sequence_tactic Tactics.common_recurrence [A016212] [A016212.P12563629889575904705.f1, A016212.P12563629889575904705.a, A016212.P2905293140480455599.a] [] {expansion := "canonical", numerator := [1], denominator := [1, -11, 31, -21], common := [1, -11, 31, -21], part := [1, -10, 21], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -10, 21], [1], 0, 0, []]]}

end A016212

/-! ## A016212.P10123227272441281169

`∑[3*a(n-1)+7^n]` with `a(0)=1`
-/

namespace A016212.P10123227272441281169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1) + 7 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016212.P10123227272441281169

namespace A016212

/-- `∑[3*a(n-1)+7^n]` -/
def P10123227272441281169.Spec : Prop :=
  ∀ n, (P10123227272441281169.a n : ℤ) = A016212 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10123227272441281169.correct : P10123227272441281169.Spec := by
  sequence_tactic Tactics.keepers_merged [A016212] [A016212.P10123227272441281169.f1, A016212.P10123227272441281169.a, A016212.P2905293140480455599.a] []

end A016212

/-! ## A016212.P5079740427328341552

`∑[lcm(7, a(n-1))+3^n]` with `a(0)=1`
-/

namespace A016212.P5079740427328341552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.lcm 7 (f1 (n - 1)) + 3 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016212.P5079740427328341552

namespace A016212

/-- `∑[lcm(7, a(n-1))+3^n]` -/
def P5079740427328341552.Spec : Prop :=
  ∀ n, (P5079740427328341552.a n : ℤ) = A016212 n

end A016212

/-! ## A016212.P18107859122059724830

`∑[3*a(n-1)]+7*a(n-1)` with `a(0)=1`
-/

namespace A016212.P18107859122059724830
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 7 * a (n - 1)

end

end A016212.P18107859122059724830

namespace A016212

/-- `∑[3*a(n-1)]+7*a(n-1)` -/
def P18107859122059724830.Spec : Prop :=
  ∀ n, (P18107859122059724830.a n : ℤ) = A016212 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18107859122059724830.correct : P18107859122059724830.Spec := by
  sequence_tactic Tactics.keepers_merged [A016212] [A016212.P18107859122059724830.f1, A016212.P18107859122059724830.a, A016212.P2905293140480455599.a] []

end A016212

/-! ## A016212.P1406323074298285966

`∑[A016138(n)]`
-/

namespace A016212.P1406323074298285966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016138 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016212.P1406323074298285966

namespace A016212

/-- `∑[A016138(n)]` -/
def P1406323074298285966.Spec : Prop :=
  ∀ n, P1406323074298285966.a n = A016212 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1406323074298285966.correct : P1406323074298285966.Spec := by
  sequence_tactic Tactics.common_recurrence [A016212] [A016212.P1406323074298285966.f1, A016212.P1406323074298285966.a, A016212.P2905293140480455599.a] [A016138, A016138.P16394303589190341108.a] {expansion := "canonical", numerator := [1], denominator := [1, -11, 31, -21], common := [1, -11, 31, -21], part := [1, -10, 21], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -10, 21], [1], 0, 0, []]]}

end A016212

/-! ## A016212.P16715293516792753210

`∑[∑[A165147(n)]]`
-/

namespace A016212.P16715293516792753210
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165147 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016212.P16715293516792753210

namespace A016212

/-- `∑[∑[A165147(n)]]` -/
def P16715293516792753210.Spec : Prop :=
  ∀ n, P16715293516792753210.a n = A016212 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16715293516792753210.correct : P16715293516792753210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016212] [A016212.P16715293516792753210.f2, A016212.P16715293516792753210.f1, A016212.P16715293516792753210.a, A016212.P2905293140480455599.a] [A165147, A165147.P4868264087400839866.a]

end A016212

/-! ## A016212.P1188212365807130389

`A081657(n)+a(n-2)` with `a(0)=1, a(1)=11`
-/

namespace A016212.P1188212365807130389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n a =>
  A081657 n + a (n - 2)

end

end A016212.P1188212365807130389

namespace A016212

/-- `A081657(n)+a(n-2)` -/
def P1188212365807130389.Spec : Prop :=
  ∀ n, P1188212365807130389.a n = A016212 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1188212365807130389.correct : P1188212365807130389.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016212] [A016212.P1188212365807130389.a, A016212.P2905293140480455599.a] [A081657, A081657.P11449257467338019090.a]

end A016212

/-! ## A016212.P15870941718428694005

`A109020(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A016212.P15870941718428694005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A109020 (n + 1) - a (n - 1)

end

end A016212.P15870941718428694005

namespace A016212

/-- `A109020(n+1)-a(n-1)` -/
def P15870941718428694005.Spec : Prop :=
  ∀ n, P15870941718428694005.a n = A016212 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15870941718428694005.correct : P15870941718428694005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016212] [A016212.P15870941718428694005.a, A016212.P2905293140480455599.a] [A109020, A109020.P8949039612476367640.a]

end A016212

/-!
# A016213: Inverse of 2204th cyclotomic polynomial.

The programs for A016213, there is no canonical definition to state claims against.
-/

/-! ## A016213.P10457856265971583217

`∑[A014067(A063176(n+2))-a(n-2)]` with `a(0)=1, a(1)=-1, a(2)=-1, a(3)=1`
-/

namespace A016213.P10457856265971583217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -1, -1, 1] fun n f1 =>
  A014067 (A063176 (n + 2)).toNat - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016213.P10457856265971583217

/-! ## A016213.P713224966545818224

`A056594(lt[A087909(n+4), A298223(n+1)])`
-/

namespace A016213.P713224966545818224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087909 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A016213.P713224966545818224

/-! ## A016213.P1073732089772460832

`A302110(n+1)^A034487(n+1)*A056594(n)`
-/

namespace A016213.P1073732089772460832
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A302110 (n + 1) : ℚ) ^ (A034487 (n + 1) : ℤ) * (A056594 n : ℚ)

end

end A016213.P1073732089772460832

/-!
# A016214: Expansion of g.f. 1/((1-x)*(1-3*x)(1-8*x)).

The programs for A016214, the canonical program `A016214.P5556812510382951738` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016214 has offset 0).

The definition of A016214 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-12x+35x^2-24x^3))` (program `A016214.P5556812510382951738`, by `A016214.P5556812510382951738.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016214.P5556812510382951738

`ogf(1/(1-12x+35x^2-24x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016214

/-- `ogf(1/(1-12x+35x^2-24x^3))` -/
def P5556812510382951738.Spec : Prop :=
  ∀ n, P5556812510382951738.a n = A016214 n

theorem P5556812510382951738.correct : P5556812510382951738.Spec := by
  intro n
  simp only [A016214]

end A016214

/-! ## A016214.P17983846970214983047

`11*a(n-1)-24*a(n-2)+1` with `a(0)=1, a(1)=12`
-/

namespace A016214.P17983846970214983047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  11 * a (n - 1) - 24 * a (n - 2) + 1

end

end A016214.P17983846970214983047

namespace A016214

/-- `11*a(n-1)-24*a(n-2)+1` -/
def P17983846970214983047.Spec : Prop :=
  ∀ n, P17983846970214983047.a n = A016214 n

/-- Found by the tactic `generating_function`. -/
theorem P17983846970214983047.correct : P17983846970214983047.Spec := by
  sequence_tactic Tactics.generating_function [A016214] [A016214.P17983846970214983047.a, A016214.P5556812510382951738.a] [] {numerator := [1], denominator := [1, -12, 35, -24], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016214

/-! ## A016214.P14056928319123784524

`(2*8^(n+2)-7*3^(n+2)+5)/70`
-/

namespace A016214.P14056928319123784524
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 8 ^ (n + 2) : ℤ) - (7 * 3 ^ (n + 2) : ℤ) + 5 : ℚ) / 70

end

end A016214.P14056928319123784524

namespace A016214

/-- `(2*8^(n+2)-7*3^(n+2)+5)/70` -/
def P14056928319123784524.Spec : Prop :=
  ∀ n, P14056928319123784524.a n = (A016214 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14056928319123784524.correct : P14056928319123784524.Spec := by
  sequence_tactic Tactics.generating_function [A016214] [A016214.P14056928319123784524.a, A016214.P5556812510382951738.a] [] {numerator := [1], denominator := [1, -12, 35, -24], expansion := "canonical", features := ["zpow"]}

end A016214

/-! ## A016214.P13488915635872240519

`∑[ogf(1/(1-11x+24x^2))]`
-/

namespace A016214.P13488915635872240519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -11, 24] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016214.P13488915635872240519

namespace A016214

/-- `∑[ogf(1/(1-11x+24x^2))]` -/
def P13488915635872240519.Spec : Prop :=
  ∀ n, P13488915635872240519.a n = A016214 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13488915635872240519.correct : P13488915635872240519.Spec := by
  sequence_tactic Tactics.common_recurrence [A016214] [A016214.P13488915635872240519.f1, A016214.P13488915635872240519.a, A016214.P5556812510382951738.a] [] {expansion := "canonical", numerator := [1], denominator := [1, -12, 35, -24], common := [1, -12, 35, -24], part := [1, -11, 24], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -11, 24], [1], 0, 0, []]]}

end A016214

/-! ## A016214.P16981097278137859116

`∑[3*a(n-1)+8^n]` with `a(0)=1`
-/

namespace A016214.P16981097278137859116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1) + 8 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016214.P16981097278137859116

namespace A016214

/-- `∑[3*a(n-1)+8^n]` -/
def P16981097278137859116.Spec : Prop :=
  ∀ n, (P16981097278137859116.a n : ℤ) = A016214 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16981097278137859116.correct : P16981097278137859116.Spec := by
  sequence_tactic Tactics.keepers_merged [A016214] [A016214.P16981097278137859116.f1, A016214.P16981097278137859116.a, A016214.P5556812510382951738.a] []

end A016214

/-! ## A016214.P16269347102517879330

`∑[3*a(n-1)]+8*a(n-1)` with `a(0)=1`
-/

namespace A016214.P16269347102517879330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 8 * a (n - 1)

end

end A016214.P16269347102517879330

namespace A016214

/-- `∑[3*a(n-1)]+8*a(n-1)` -/
def P16269347102517879330.Spec : Prop :=
  ∀ n, (P16269347102517879330.a n : ℤ) = A016214 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16269347102517879330.correct : P16269347102517879330.Spec := by
  sequence_tactic Tactics.keepers_merged [A016214] [A016214.P16269347102517879330.f1, A016214.P16269347102517879330.a, A016214.P5556812510382951738.a] []

end A016214

/-! ## A016214.P4562847645478123449

`∑[A016140(n)]`
-/

namespace A016214.P4562847645478123449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016140 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016214.P4562847645478123449

namespace A016214

/-- `∑[A016140(n)]` -/
def P4562847645478123449.Spec : Prop :=
  ∀ n, P4562847645478123449.a n = A016214 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4562847645478123449.correct : P4562847645478123449.Spec := by
  sequence_tactic Tactics.common_recurrence [A016214] [A016214.P4562847645478123449.f1, A016214.P4562847645478123449.a, A016214.P5556812510382951738.a] [A016140, A016140.P9756361888958634665.a] {expansion := "canonical", numerator := [1], denominator := [1, -12, 35, -24], common := [1, -12, 35, -24], part := [1, -11, 24], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -11, 24], [1], 0, 0, []]]}

end A016214

/-! ## A016214.P5923346494436707130

`2*A016277(n)-∑[A016277(n)]`
-/

namespace A016214.P5923346494436707130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016277 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016214.P5923346494436707130

namespace A016214

/-- `2*A016277(n)-∑[A016277(n)]` -/
def P5923346494436707130.Spec : Prop :=
  ∀ n, P5923346494436707130.a n = A016214 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5923346494436707130.correct : P5923346494436707130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016214] [A016214.P5923346494436707130.f1, A016214.P5923346494436707130.a, A016214.P5556812510382951738.a] [A016277, A016277.P16052130479154128871.a]

end A016214

/-! ## A016214.P16203708881777895307

`∑[A190543(n+1)/5]`
-/

namespace A016214.P16203708881777895307
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A190543 (n + 1) : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016214.P16203708881777895307

namespace A016214

/-- `∑[A190543(n+1)/5]` -/
def P16203708881777895307.Spec : Prop :=
  ∀ n, P16203708881777895307.a n = (A016214 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16203708881777895307.correct : P16203708881777895307.Spec := by
  sequence_tactic Tactics.common_recurrence [A016214] [A016214.P16203708881777895307.f1, A016214.P16203708881777895307.a, A016214.P5556812510382951738.a] [A190543, A190543.P2556492805714874723.a] {expansion := "canonical", numerator := [1], denominator := [1, -12, 35, -24], common := [1, -12, 35, -24], part := [1, -11, 24], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016214

/-! ## A016214.P13060567276454290764

`∑[A271939(n+1)/8]`
-/

namespace A016214.P13060567276454290764
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A271939 (n + 1) : ℚ) / 8

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016214.P13060567276454290764

namespace A016214

/-- `∑[A271939(n+1)/8]` -/
def P13060567276454290764.Spec : Prop :=
  ∀ n, P13060567276454290764.a n = (A016214 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13060567276454290764.correct : P13060567276454290764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016214] [A016214.P13060567276454290764.f1, A016214.P13060567276454290764.a, A016214.P5556812510382951738.a] [A271939, A271939.P13032797244633498826.a]

end A016214

/-!
# A016215: Expansion of 1 / ((1-x) * (1-3*x) * (1-10*x)).

The programs for A016215, the canonical program `A016215.P9365550559352683158` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016215 has offset 0).

The definition of A016215 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+43x^2-30x^3))` (program `A016215.P9365550559352683158`, by `A016215.P9365550559352683158.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016215.P9365550559352683158

`ogf(1/(1-14x+43x^2-30x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016215

/-- `ogf(1/(1-14x+43x^2-30x^3))` -/
def P9365550559352683158.Spec : Prop :=
  ∀ n, P9365550559352683158.a n = A016215 n

theorem P9365550559352683158.correct : P9365550559352683158.Spec := by
  intro n
  simp only [A016215]

end A016215

/-! ## A016215.P17220415220920157818

`13*a(n-1)-30*a(n-2)+1` with `a(0)=1, a(1)=14`
-/

namespace A016215.P17220415220920157818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14] fun n a =>
  13 * a (n - 1) - 30 * a (n - 2) + 1

end

end A016215.P17220415220920157818

namespace A016215

/-- `13*a(n-1)-30*a(n-2)+1` -/
def P17220415220920157818.Spec : Prop :=
  ∀ n, P17220415220920157818.a n = A016215 n

/-- Found by the tactic `generating_function`. -/
theorem P17220415220920157818.correct : P17220415220920157818.Spec := by
  sequence_tactic Tactics.generating_function [A016215] [A016215.P17220415220920157818.a, A016215.P9365550559352683158.a] [] {numerator := [1], denominator := [1, -14, 43, -30], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016215

/-! ## A016215.P1788744225978737014

`1/18-9/14*3^n+100/63*10^n`
-/

namespace A016215.P1788744225978737014
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 18 - (9 : ℚ) / 14 * (3 ^ n : ℚ) + (100 : ℚ) / 63 * (10 ^ n : ℚ)

end

end A016215.P1788744225978737014

namespace A016215

/-- `1/18-9/14*3^n+100/63*10^n` -/
def P1788744225978737014.Spec : Prop :=
  ∀ n, P1788744225978737014.a n = (A016215 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1788744225978737014.correct : P1788744225978737014.Spec := by
  sequence_tactic Tactics.generating_function [A016215] [A016215.P1788744225978737014.a, A016215.P9365550559352683158.a] [] {numerator := [1], denominator := [1, -14, 43, -30], expansion := "canonical", features := []}

end A016215

/-! ## A016215.P5524889270010307441

`∑[3*a(n-1)+10^n]` with `a(0)=1`
-/

namespace A016215.P5524889270010307441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1) + 10 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016215.P5524889270010307441

namespace A016215

/-- `∑[3*a(n-1)+10^n]` -/
def P5524889270010307441.Spec : Prop :=
  ∀ n, (P5524889270010307441.a n : ℤ) = A016215 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5524889270010307441.correct : P5524889270010307441.Spec := by
  sequence_tactic Tactics.keepers_merged [A016215] [A016215.P5524889270010307441.f1, A016215.P5524889270010307441.a, A016215.P9365550559352683158.a] []

end A016215

/-! ## A016215.P8104758646390090923

`∑[lcm(3, a(n-1))+10^n]` with `a(0)=1`
-/

namespace A016215.P8104758646390090923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.lcm 3 (f1 (n - 1)) + 10 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016215.P8104758646390090923

namespace A016215

/-- `∑[lcm(3, a(n-1))+10^n]` -/
def P8104758646390090923.Spec : Prop :=
  ∀ n, (P8104758646390090923.a n : ℤ) = A016215 n

end A016215

/-! ## A016215.P18354034573091356512

`∑[A016145(n)]`
-/

namespace A016215.P18354034573091356512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016145 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016215.P18354034573091356512

namespace A016215

/-- `∑[A016145(n)]` -/
def P18354034573091356512.Spec : Prop :=
  ∀ n, P18354034573091356512.a n = A016215 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18354034573091356512.correct : P18354034573091356512.Spec := by
  sequence_tactic Tactics.common_recurrence [A016215] [A016215.P18354034573091356512.f1, A016215.P18354034573091356512.a, A016215.P9365550559352683158.a] [A016145, A016145.P7602505323060837533.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 43, -30], common := [1, -14, 43, -30], part := [1, -13, 30], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -13, 30], [1], 0, 0, []]]}

end A016215

/-! ## A016215.P1073624672948831450

`(A016279(n)+A016205(n))/2`
-/

namespace A016215.P1073624672948831450
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016279 n + A016205 n : ℚ) / 2

end

end A016215.P1073624672948831450

namespace A016215

/-- `(A016279(n)+A016205(n))/2` -/
def P1073624672948831450.Spec : Prop :=
  ∀ n, P1073624672948831450.a n = (A016215 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P1073624672948831450.correct : P1073624672948831450.Spec := by
  sequence_tactic Tactics.common_recurrence [A016215] [A016215.P1073624672948831450.a, A016215.P9365550559352683158.a] [A016205, A016205.P10468132449793103415.a, A016279, A016279.P18218203448534516739.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 43, -30], common := [1, -27, 257, -1057, 2046, -1820, 600], part := [1, -27, 257, -1057, 2046, -1820, 600], cofactor := [1, -13, 32, -20], base := 6, partial_sum := 0, terms := [[[1], [1, -13, 32, -20], [1, -14, 43, -30], 0, 0, []], [[1], [1, -15, 56, -60], [1, -12, 21, -10], 0, 0, []]]}

end A016215

/-!
# A016216: Expansion of 1 / ((1-x) * (1-3*x) * (1-11*x)).

The programs for A016216, the canonical program `A016216.P16162817680465499595` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016216 has offset 0).

The definition of A016216 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+47x^2-33x^3))` (program `A016216.P16162817680465499595`, by `A016216.P16162817680465499595.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016216.P16162817680465499595

`ogf(1/(1-15x+47x^2-33x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016216

/-- `ogf(1/(1-15x+47x^2-33x^3))` -/
def P16162817680465499595.Spec : Prop :=
  ∀ n, P16162817680465499595.a n = A016216 n

theorem P16162817680465499595.correct : P16162817680465499595.Spec := by
  intro n
  simp only [A016216]

end A016216

/-! ## A016216.P17537571875872902551

`14*a(n-1)-33*a(n-2)+1` with `a(0)=1, a(1)=15`
-/

namespace A016216.P17537571875872902551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  14 * a (n - 1) - 33 * a (n - 2) + 1

end

end A016216.P17537571875872902551

namespace A016216

/-- `14*a(n-1)-33*a(n-2)+1` -/
def P17537571875872902551.Spec : Prop :=
  ∀ n, P17537571875872902551.a n = A016216 n

/-- Found by the tactic `generating_function`. -/
theorem P17537571875872902551.correct : P17537571875872902551.Spec := by
  sequence_tactic Tactics.generating_function [A016216] [A016216.P17537571875872902551.a, A016216.P16162817680465499595.a] [] {numerator := [1], denominator := [1, -15, 47, -33], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016216

/-! ## A016216.P15181146186453864421

`1/20-9/16*3^n+121/80*11^n`
-/

namespace A016216.P15181146186453864421
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 20 - (9 : ℚ) / 16 * (3 ^ n : ℚ) + (121 : ℚ) / 80 * (11 ^ n : ℚ)

end

end A016216.P15181146186453864421

namespace A016216

/-- `1/20-9/16*3^n+121/80*11^n` -/
def P15181146186453864421.Spec : Prop :=
  ∀ n, P15181146186453864421.a n = (A016216 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15181146186453864421.correct : P15181146186453864421.Spec := by
  sequence_tactic Tactics.generating_function [A016216] [A016216.P15181146186453864421.a, A016216.P16162817680465499595.a] [] {numerator := [1], denominator := [1, -15, 47, -33], expansion := "canonical", features := []}

end A016216

/-! ## A016216.P5142450263748556391

`∑[11^n+3*a(n-1)]` with `a(0)=1`
-/

namespace A016216.P5142450263748556391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  11 ^ n + 3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016216.P5142450263748556391

namespace A016216

/-- `∑[11^n+3*a(n-1)]` -/
def P5142450263748556391.Spec : Prop :=
  ∀ n, (P5142450263748556391.a n : ℤ) = A016216 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5142450263748556391.correct : P5142450263748556391.Spec := by
  sequence_tactic Tactics.keepers_merged [A016216] [A016216.P5142450263748556391.f1, A016216.P5142450263748556391.a, A016216.P16162817680465499595.a] []

end A016216

/-! ## A016216.P535129026226178691

`∑[lcm(11, a(n-1))+3^n]` with `a(0)=1`
-/

namespace A016216.P535129026226178691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.lcm 11 (f1 (n - 1)) + 3 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016216.P535129026226178691

namespace A016216

/-- `∑[lcm(11, a(n-1))+3^n]` -/
def P535129026226178691.Spec : Prop :=
  ∀ n, (P535129026226178691.a n : ℤ) = A016216 n

end A016216

/-! ## A016216.P2659824025189249098

`∑[A016146(n)]`
-/

namespace A016216.P2659824025189249098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016146 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016216.P2659824025189249098

namespace A016216

/-- `∑[A016146(n)]` -/
def P2659824025189249098.Spec : Prop :=
  ∀ n, P2659824025189249098.a n = A016216 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2659824025189249098.correct : P2659824025189249098.Spec := by
  sequence_tactic Tactics.common_recurrence [A016216] [A016216.P2659824025189249098.f1, A016216.P2659824025189249098.a, A016216.P16162817680465499595.a] [A016146, A016146.P3732498993138726248.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 47, -33], common := [1, -15, 47, -33], part := [1, -14, 33], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -14, 33], [1], 0, 0, []]]}

end A016216

/-! ## A016216.P677043598540157647

`∑[A139741(n+1)/8]`
-/

namespace A016216.P677043598540157647
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139741 (n + 1) : ℚ) / 8

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016216.P677043598540157647

namespace A016216

/-- `∑[A139741(n+1)/8]` -/
def P677043598540157647.Spec : Prop :=
  ∀ n, P677043598540157647.a n = (A016216 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P677043598540157647.correct : P677043598540157647.Spec := by
  sequence_tactic Tactics.common_recurrence [A016216] [A016216.P677043598540157647.f1, A016216.P677043598540157647.a, A016216.P16162817680465499595.a] [A139741, A139741.P17176577733514973666.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 47, -33], common := [1, -15, 47, -33], part := [1, -14, 33], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016216

/-!
# A016217: Expansion of 1 / ((1-x) * (1-3*x) * (1-12*x)).

The programs for A016217, the canonical program `A016217.P16398442337173217841` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016217 has offset 0).

The definition of A016217 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+51x^2-36x^3))` (program `A016217.P16398442337173217841`, by `A016217.P16398442337173217841.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016217.P16398442337173217841

`ogf(1/(1-16x+51x^2-36x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016217

/-- `ogf(1/(1-16x+51x^2-36x^3))` -/
def P16398442337173217841.Spec : Prop :=
  ∀ n, P16398442337173217841.a n = A016217 n

theorem P16398442337173217841.correct : P16398442337173217841.Spec := by
  intro n
  simp only [A016217]

end A016217

/-! ## A016217.P1505898715404463281

`15*a(n-1)-36*a(n-2)+1` with `a(0)=1, a(1)=16`
-/

namespace A016217.P1505898715404463281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n a =>
  15 * a (n - 1) - 36 * a (n - 2) + 1

end

end A016217.P1505898715404463281

namespace A016217

/-- `15*a(n-1)-36*a(n-2)+1` -/
def P1505898715404463281.Spec : Prop :=
  ∀ n, P1505898715404463281.a n = A016217 n

/-- Found by the tactic `generating_function`. -/
theorem P1505898715404463281.correct : P1505898715404463281.Spec := by
  sequence_tactic Tactics.generating_function [A016217] [A016217.P1505898715404463281.a, A016217.P16398442337173217841.a] [] {numerator := [1], denominator := [1, -16, 51, -36], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016217

/-! ## A016217.P3547707477889603153

`1/22-1/2*3^n+16/11*12^n`
-/

namespace A016217.P3547707477889603153
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 22 - (1 : ℚ) / 2 * (3 ^ n : ℚ) + (16 : ℚ) / 11 * (12 ^ n : ℚ)

end

end A016217.P3547707477889603153

namespace A016217

/-- `1/22-1/2*3^n+16/11*12^n` -/
def P3547707477889603153.Spec : Prop :=
  ∀ n, P3547707477889603153.a n = (A016217 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3547707477889603153.correct : P3547707477889603153.Spec := by
  sequence_tactic Tactics.generating_function [A016217] [A016217.P3547707477889603153.a, A016217.P16398442337173217841.a] [] {numerator := [1], denominator := [1, -16, 51, -36], expansion := "canonical", features := []}

end A016217

/-! ## A016217.P592824649452481180

`∑[∑{#}[n, 3^n*4^#]]`
-/

namespace A016217.P592824649452481180
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), 3 ^ n * 4 ^ k

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016217.P592824649452481180

namespace A016217

/-- `∑[∑{#}[n, 3^n*4^#]]` -/
def P592824649452481180.Spec : Prop :=
  ∀ n, (P592824649452481180.a n : ℤ) = A016217 n

end A016217

/-! ## A016217.P5620581688226808323

`∑[12^n+3*a(n-1)]` with `a(0)=1`
-/

namespace A016217.P5620581688226808323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  12 ^ n + 3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016217.P5620581688226808323

namespace A016217

/-- `∑[12^n+3*a(n-1)]` -/
def P5620581688226808323.Spec : Prop :=
  ∀ n, (P5620581688226808323.a n : ℤ) = A016217 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5620581688226808323.correct : P5620581688226808323.Spec := by
  sequence_tactic Tactics.keepers_merged [A016217] [A016217.P5620581688226808323.f1, A016217.P5620581688226808323.a, A016217.P16398442337173217841.a] []

end A016217

/-! ## A016217.P18247152895210847384

`∑[A016147(n)]`
-/

namespace A016217.P18247152895210847384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016147 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016217.P18247152895210847384

namespace A016217

/-- `∑[A016147(n)]` -/
def P18247152895210847384.Spec : Prop :=
  ∀ n, P18247152895210847384.a n = A016217 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18247152895210847384.correct : P18247152895210847384.Spec := by
  sequence_tactic Tactics.common_recurrence [A016217] [A016217.P18247152895210847384.f1, A016217.P18247152895210847384.a, A016217.P16398442337173217841.a] [A016147, A016147.P10969337429018647893.a] {expansion := "canonical", numerator := [1], denominator := [1, -16, 51, -36], common := [1, -16, 51, -36], part := [1, -15, 36], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -15, 36], [1], 0, 0, []]]}

end A016217

/-! ## A016217.P7011845989908417184

`∑[∑[A000302(n)]*3^n]`
-/

namespace A016217.P7011845989908417184
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * (3 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016217.P7011845989908417184

namespace A016217

/-- `∑[∑[A000302(n)]*3^n]` -/
def P7011845989908417184.Spec : Prop :=
  ∀ n, P7011845989908417184.a n = A016217 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7011845989908417184.correct : P7011845989908417184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016217] [A016217.P7011845989908417184.f2, A016217.P7011845989908417184.f1, A016217.P7011845989908417184.a, A016217.P16398442337173217841.a] [A000302, A000302.P5166485833484575275.a]

end A016217

/-! ## A016217.P3308703686920893041

`∑[∑[A000079(n)²]*3^n]`
-/

namespace A016217.P3308703686920893041
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * (3 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016217.P3308703686920893041

namespace A016217

/-- `∑[∑[A000079(n)²]*3^n]` -/
def P3308703686920893041.Spec : Prop :=
  ∀ n, P3308703686920893041.a n = A016217 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3308703686920893041.correct : P3308703686920893041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016217] [A016217.P3308703686920893041.f2, A016217.P3308703686920893041.f1, A016217.P3308703686920893041.a, A016217.P16398442337173217841.a] [A000079, A000079.P10855139691139572931.a]

end A016217

/-! ## A016217.P6824538489589218720

`∑[∑[A000079(2*n)]*3^n]`
-/

namespace A016217.P6824538489589218720
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * (3 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016217.P6824538489589218720

namespace A016217

/-- `∑[∑[A000079(2*n)]*3^n]` -/
def P6824538489589218720.Spec : Prop :=
  ∀ n, P6824538489589218720.a n = A016217 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6824538489589218720.correct : P6824538489589218720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016217] [A016217.P6824538489589218720.f2, A016217.P6824538489589218720.f1, A016217.P6824538489589218720.a, A016217.P16398442337173217841.a] [A000079, A000079.P10855139691139572931.a]

end A016217

/-! ## A016217.P15730073660995300609

`∑[A000244(n)*A000975(2*n+1)]`
-/

namespace A016217.P15730073660995300609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n * A000975 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016217.P15730073660995300609

namespace A016217

/-- `∑[A000244(n)*A000975(2*n+1)]` -/
def P15730073660995300609.Spec : Prop :=
  ∀ n, P15730073660995300609.a n = A016217 n

end A016217

/-!
# A016218: Expansion of 1/((1-x)*(1-4*x)*(1-5*x)).

The programs for A016218, the canonical program `A016218.P1662710567458199228` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016218 has offset 0).

The definition of A016218 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+29x^2-20x^3))` (program `A016218.P1662710567458199228`, by `A016218.P1662710567458199228.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016218.P1662710567458199228

`ogf(1/(1-10x+29x^2-20x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016218

/-- `ogf(1/(1-10x+29x^2-20x^3))` -/
def P1662710567458199228.Spec : Prop :=
  ∀ n, P1662710567458199228.a n = A016218 n

theorem P1662710567458199228.correct : P1662710567458199228.Spec := by
  intro n
  simp only [A016218]

end A016218

/-! ## A016218.P10568900049475109367

`9*a(n-1)-20*a(n-2)+1` with `a(0)=1, a(1)=10`
-/

namespace A016218.P10568900049475109367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  9 * a (n - 1) - 20 * a (n - 2) + 1

end

end A016218.P10568900049475109367

namespace A016218

/-- `9*a(n-1)-20*a(n-2)+1` -/
def P10568900049475109367.Spec : Prop :=
  ∀ n, P10568900049475109367.a n = A016218 n

/-- Found by the tactic `generating_function`. -/
theorem P10568900049475109367.correct : P10568900049475109367.Spec := by
  sequence_tactic Tactics.generating_function [A016218] [A016218.P10568900049475109367.a, A016218.P1662710567458199228.a] [] {numerator := [1], denominator := [1, -10, 29, -20], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016218

/-! ## A016218.P9710795864911774758

`a(n-1)+5^(n+1)-4^(n+1)` with `a(0)=1`
-/

namespace A016218.P9710795864911774758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (5 ^ (n + 1) : ℤ) - (4 ^ (n + 1) : ℤ)

end

end A016218.P9710795864911774758

namespace A016218

/-- `a(n-1)+5^(n+1)-4^(n+1)` -/
def P9710795864911774758.Spec : Prop :=
  ∀ n, P9710795864911774758.a n = A016218 n

/-- Found by the tactic `generating_function`. -/
theorem P9710795864911774758.correct : P9710795864911774758.Spec := by
  sequence_tactic Tactics.generating_function [A016218] [A016218.P9710795864911774758.a, A016218.P1662710567458199228.a] [] {numerator := [1], denominator := [1, -10, 29, -20], expansion := "canonical", seeds := 1, shifts := [1], features := ["zpow"]}

end A016218

/-! ## A016218.P7100893849675460517

`1/12-4^(n+2)/3+5^(n+2)/4`
-/

namespace A016218.P7100893849675460517
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 12 - (4 ^ (n + 2) : ℚ) / 3 + (5 ^ (n + 2) : ℚ) / 4

end

end A016218.P7100893849675460517

namespace A016218

/-- `1/12-4^(n+2)/3+5^(n+2)/4` -/
def P7100893849675460517.Spec : Prop :=
  ∀ n, P7100893849675460517.a n = (A016218 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7100893849675460517.correct : P7100893849675460517.Spec := by
  sequence_tactic Tactics.generating_function [A016218] [A016218.P7100893849675460517.a, A016218.P1662710567458199228.a] [] {numerator := [1], denominator := [1, -10, 29, -20], expansion := "canonical", features := []}

end A016218

/-! ## A016218.P16621439310468456570

`∑[ogf(1/(1-9x+20x^2))]`
-/

namespace A016218.P16621439310468456570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -9, 20] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016218.P16621439310468456570

namespace A016218

/-- `∑[ogf(1/(1-9x+20x^2))]` -/
def P16621439310468456570.Spec : Prop :=
  ∀ n, P16621439310468456570.a n = A016218 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16621439310468456570.correct : P16621439310468456570.Spec := by
  sequence_tactic Tactics.common_recurrence [A016218] [A016218.P16621439310468456570.f1, A016218.P16621439310468456570.a, A016218.P1662710567458199228.a] [] {expansion := "canonical", numerator := [1], denominator := [1, -10, 29, -20], common := [1, -10, 29, -20], part := [1, -9, 20], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -9, 20], [1], 0, 0, []]]}

end A016218

/-! ## A016218.P14446436902460708478

`∑[4*a(n-1)]+5*a(n-1)` with `a(0)=1`
-/

namespace A016218.P14446436902460708478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 5 * a (n - 1)

end

end A016218.P14446436902460708478

namespace A016218

/-- `∑[4*a(n-1)]+5*a(n-1)` -/
def P14446436902460708478.Spec : Prop :=
  ∀ n, (P14446436902460708478.a n : ℤ) = A016218 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14446436902460708478.correct : P14446436902460708478.Spec := by
  sequence_tactic Tactics.keepers_merged [A016218] [A016218.P14446436902460708478.f1, A016218.P14446436902460708478.a, A016218.P1662710567458199228.a] []

end A016218

/-! ## A016218.P3138666738066475743

`∑[∑[A257285(n)]]`
-/

namespace A016218.P3138666738066475743
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257285 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016218.P3138666738066475743

namespace A016218

/-- `∑[∑[A257285(n)]]` -/
def P3138666738066475743.Spec : Prop :=
  ∀ n, P3138666738066475743.a n = A016218 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3138666738066475743.correct : P3138666738066475743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016218] [A016218.P3138666738066475743.f2, A016218.P3138666738066475743.f1, A016218.P3138666738066475743.a, A016218.P1662710567458199228.a] [A257285, A257285.P2550582451569983230.a]

end A016218

/-! ## A016218.P7064938614940309274

`∑[A005060(n+1)]`
-/

namespace A016218.P7064938614940309274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005060 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016218.P7064938614940309274

namespace A016218

/-- `∑[A005060(n+1)]` -/
def P7064938614940309274.Spec : Prop :=
  ∀ n, P7064938614940309274.a n = A016218 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7064938614940309274.correct : P7064938614940309274.Spec := by
  sequence_tactic Tactics.common_recurrence [A016218] [A016218.P7064938614940309274.f1, A016218.P7064938614940309274.a, A016218.P1662710567458199228.a] [A005060, A005060.P7488201636543484447.a] {expansion := "canonical", numerator := [1], denominator := [1, -10, 29, -20], common := [1, -10, 29, -20], part := [1, -9, 20], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016218

/-! ## A016218.P6432698986072835708

`∑[A189053(2*n+1)]`
-/

namespace A016218.P6432698986072835708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189053 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016218.P6432698986072835708

namespace A016218

/-- `∑[A189053(2*n+1)]` -/
def P6432698986072835708.Spec : Prop :=
  ∀ n, P6432698986072835708.a n = A016218 n

end A016218

/-!
# A016219: Inverse of 2210th cyclotomic polynomial.

The programs for A016219, there is no canonical definition to state claims against.
-/

/-! ## A016219.P7582604946401779241

`(-1)^n*A015114(n)`
-/

namespace A016219.P7582604946401779241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A015114 n

end

end A016219.P7582604946401779241

/-! ## A016219.P2177034094108266645

`A015114(n)*A033999(n)`
-/

namespace A016219.P2177034094108266645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015114 n * A033999 n

end

end A016219.P2177034094108266645

/-!
# A016221: Inverse of 2212th cyclotomic polynomial.

The programs for A016221, there is no canonical definition to state claims against.
-/

/-! ## A016221.P7863245463088210453

`A015148(A000933(n+1))*A015157(n)`
-/

namespace A016221.P7863245463088210453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015148 (A000933 (n + 1)).toNat * A015157 n

end

end A016221.P7863245463088210453

/-! ## A016221.P589219042464774640

`-(row(C(2, A326595(n)))*a(n-2))` with `a(0)=1, a(1)=0`
-/

namespace A016221.P589219042464774640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  -((SequenceMachineLib.triRow (Nat.choose 2 (A326595 n).toNat) : ℤ) * a (n - 2))

end

end A016221.P589219042464774640

/-! ## A016221.P16834373354170141844

`A015130(A069905(n))*A015157(n)`
-/

namespace A016221.P16834373354170141844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015130 (A069905 n).toNat * A015157 n

end

end A016221.P16834373354170141844

/-! ## A016221.P17708417518797749945

`A015493(lt[A065717(n+1), A340785(n+1)])`
-/

namespace A016221.P17708417518797749945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065717 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340785 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015493 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A016221.P17708417518797749945

/-! ## A016221.P5370677115118215035

`A014757(A308920((row(n)-3)²))²*A015997(n)`
-/

namespace A016221.P5370677115118215035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014757 (A308920 (((SequenceMachineLib.triRow n : ℤ) - 3) ^ 2).toNat).toNat ^ 2 * A015997 n

end

end A016221.P5370677115118215035

/-! ## A016221.P18160495143531790263

`A015366(A001399(n))*A015373(n)`
-/

namespace A016221.P18160495143531790263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015366 (A001399 n).toNat * A015373 n

end

end A016221.P18160495143531790263

/-! ## A016221.P6881634663435302592

`A015918(A001399(n))*A016245(n)`
-/

namespace A016221.P6881634663435302592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015918 (A001399 n).toNat * A016245 n

end

end A016221.P6881634663435302592

/-! ## A016221.P14030059041205404047

`A015717(A265351(n)%A295990(3*(n+1)))`
-/

namespace A016221.P14030059041205404047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015717 (Int.tmod (A265351 n) (A295990 (3 * (n + 1)))).toNat

end

end A016221.P14030059041205404047

/-!
# A016222: Expansion of 1/((1-x)(1-4x)(1-6x)).

The programs for A016222, the canonical program `A016222.P9048036607457873513` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016222 has offset 0).

The definition of A016222 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-11x+34x^2-24x^3))` (program `A016222.P9048036607457873513`, by `A016222.P9048036607457873513.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016222.P9048036607457873513

`ogf(1/(1-11x+34x^2-24x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016222

/-- `ogf(1/(1-11x+34x^2-24x^3))` -/
def P9048036607457873513.Spec : Prop :=
  ∀ n, P9048036607457873513.a n = A016222 n

theorem P9048036607457873513.correct : P9048036607457873513.Spec := by
  intro n
  simp only [A016222]

end A016222

/-! ## A016222.P5568941224731043652

`1+10*a(n-1)-24*a(n-2)` with `a(0)=1, a(1)=11`
-/

namespace A016222.P5568941224731043652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n a =>
  1 + (10 * a (n - 1) - 24 * a (n - 2))

end

end A016222.P5568941224731043652

namespace A016222

/-- `1+10*a(n-1)-24*a(n-2)` -/
def P5568941224731043652.Spec : Prop :=
  ∀ n, P5568941224731043652.a n = A016222 n

/-- Found by the tactic `generating_function`. -/
theorem P5568941224731043652.correct : P5568941224731043652.Spec := by
  sequence_tactic Tactics.generating_function [A016222] [A016222.P5568941224731043652.a, A016222.P9048036607457873513.a] [] {numerator := [1], denominator := [1, -11, 34, -24], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016222

/-! ## A016222.P11972841652278523819

`1/15-8/3*4^n+18/5*6^n`
-/

namespace A016222.P11972841652278523819
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 15 - (8 : ℚ) / 3 * (4 ^ n : ℚ) + (18 : ℚ) / 5 * (6 ^ n : ℚ)

end

end A016222.P11972841652278523819

namespace A016222

/-- `1/15-8/3*4^n+18/5*6^n` -/
def P11972841652278523819.Spec : Prop :=
  ∀ n, P11972841652278523819.a n = (A016222 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11972841652278523819.correct : P11972841652278523819.Spec := by
  sequence_tactic Tactics.generating_function [A016222] [A016222.P11972841652278523819.a, A016222.P9048036607457873513.a] [] {numerator := [1], denominator := [1, -11, 34, -24], expansion := "canonical", features := []}

end A016222

/-! ## A016222.P10973080909028750110

`∑[ogf(1/(1-10x+24x^2))]`
-/

namespace A016222.P10973080909028750110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 24] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016222.P10973080909028750110

namespace A016222

/-- `∑[ogf(1/(1-10x+24x^2))]` -/
def P10973080909028750110.Spec : Prop :=
  ∀ n, P10973080909028750110.a n = A016222 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10973080909028750110.correct : P10973080909028750110.Spec := by
  sequence_tactic Tactics.common_recurrence [A016222] [A016222.P10973080909028750110.f1, A016222.P10973080909028750110.a, A016222.P9048036607457873513.a] [] {expansion := "canonical", numerator := [1], denominator := [1, -11, 34, -24], common := [1, -11, 34, -24], part := [1, -10, 24], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -10, 24], [1], 0, 0, []]]}

end A016222

/-! ## A016222.P662811406386774879

`∑[4*a(n-1)+6^n]` with `a(0)=1`
-/

namespace A016222.P662811406386774879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 * f1 (n - 1) + 6 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016222.P662811406386774879

namespace A016222

/-- `∑[4*a(n-1)+6^n]` -/
def P662811406386774879.Spec : Prop :=
  ∀ n, (P662811406386774879.a n : ℤ) = A016222 n

/-- Found by the tactic `keepers_merged`. -/
theorem P662811406386774879.correct : P662811406386774879.Spec := by
  sequence_tactic Tactics.keepers_merged [A016222] [A016222.P662811406386774879.f1, A016222.P662811406386774879.a, A016222.P9048036607457873513.a] []

end A016222

/-! ## A016222.P4054309694524964783

`∑[4*a(n-1)]+6*a(n-1)` with `a(0)=1`
-/

namespace A016222.P4054309694524964783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6 * a (n - 1)

end

end A016222.P4054309694524964783

namespace A016222

/-- `∑[4*a(n-1)]+6*a(n-1)` -/
def P4054309694524964783.Spec : Prop :=
  ∀ n, (P4054309694524964783.a n : ℤ) = A016222 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4054309694524964783.correct : P4054309694524964783.Spec := by
  sequence_tactic Tactics.keepers_merged [A016222] [A016222.P4054309694524964783.f1, A016222.P4054309694524964783.a, A016222.P9048036607457873513.a] []

end A016222

/-! ## A016222.P6546060708810727572

`∑[A016149(n)]`
-/

namespace A016222.P6546060708810727572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016149 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016222.P6546060708810727572

namespace A016222

/-- `∑[A016149(n)]` -/
def P6546060708810727572.Spec : Prop :=
  ∀ n, P6546060708810727572.a n = A016222 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6546060708810727572.correct : P6546060708810727572.Spec := by
  sequence_tactic Tactics.common_recurrence [A016222] [A016222.P6546060708810727572.f1, A016222.P6546060708810727572.a, A016222.P9048036607457873513.a] [A016149, A016149.P6860525270807941389.a] {expansion := "canonical", numerator := [1], denominator := [1, -11, 34, -24], common := [1, -11, 34, -24], part := [1, -10, 24], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -10, 24], [1], 0, 0, []]]}

end A016222

/-! ## A016222.P12939410258823733782

`∑[A081199(n+1)]`
-/

namespace A016222.P12939410258823733782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081199 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016222.P12939410258823733782

namespace A016222

/-- `∑[A081199(n+1)]` -/
def P12939410258823733782.Spec : Prop :=
  ∀ n, P12939410258823733782.a n = A016222 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12939410258823733782.correct : P12939410258823733782.Spec := by
  sequence_tactic Tactics.common_recurrence [A016222] [A016222.P12939410258823733782.f1, A016222.P12939410258823733782.a, A016222.P9048036607457873513.a] [A081199, A081199.P13504535584202629676.a] {expansion := "canonical", numerator := [1], denominator := [1, -11, 34, -24], common := [1, -11, 34, -24], part := [1, -10, 24], cofactor := [1], base := 3, partial_sum := 1, terms := [[[0, 0], [1, -10, 24], [1], 1, 0, [2, 1, 2]]]}

end A016222

/-! ## A016222.P5486449310772755556

`(A016228(n)+A016218(n))/2`
-/

namespace A016222.P5486449310772755556
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016228 n + A016218 n : ℚ) / 2

end

end A016222.P5486449310772755556

namespace A016222

/-- `(A016228(n)+A016218(n))/2` -/
def P5486449310772755556.Spec : Prop :=
  ∀ n, P5486449310772755556.a n = (A016222 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5486449310772755556.correct : P5486449310772755556.Spec := by
  sequence_tactic Tactics.common_recurrence [A016222] [A016222.P5486449310772755556.a, A016222.P9048036607457873513.a] [A016218, A016218.P1662710567458199228.a, A016228, A016228.P16867048909392698774.a] {expansion := "canonical", numerator := [1], denominator := [1, -11, 34, -24], common := [1, -21, 173, -703, 1446, -1376, 480], part := [1, -21, 173, -703, 1446, -1376, 480], cofactor := [1, -10, 29, -20], base := 6, partial_sum := 0, terms := [[[1], [1, -10, 29, -20], [1, -11, 34, -24], 0, 0, []], [[1], [1, -12, 41, -30], [1, -9, 24, -16], 0, 0, []]]}

end A016222

/-! ## A016222.P4997548836282120184

`A016320(n)/2^n`
-/

namespace A016222.P4997548836282120184
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016320 n : ℚ) / (2 ^ n : ℚ)

end

end A016222.P4997548836282120184

namespace A016222

/-- `A016320(n)/2^n` -/
def P4997548836282120184.Spec : Prop :=
  ∀ n, P4997548836282120184.a n = (A016222 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P4997548836282120184.correct : P4997548836282120184.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A016222] [A016222.P4997548836282120184.a, A016222.P9048036607457873513.a] [A016320, A016320.P3697052398729804665.a]

end A016222

/-!
# A016223: Expansion of 1/((1-x) * (1-4*x) * (1-7*x)).

The programs for A016223, the canonical program `A016223.P164311373200678122` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016223 has offset 0).

The definition of A016223 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-12x+39x^2-28x^3))` (program `A016223.P164311373200678122`, by `A016223.P164311373200678122.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016223.P164311373200678122

`ogf(1/(1-12x+39x^2-28x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016223

/-- `ogf(1/(1-12x+39x^2-28x^3))` -/
def P164311373200678122.Spec : Prop :=
  ∀ n, P164311373200678122.a n = A016223 n

theorem P164311373200678122.correct : P164311373200678122.Spec := by
  intro n
  simp only [A016223]

end A016223

/-! ## A016223.P7020946870744572259

`11*a(n-1)-28*a(n-2)+1` with `a(0)=1, a(1)=12`
-/

namespace A016223.P7020946870744572259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  11 * a (n - 1) - 28 * a (n - 2) + 1

end

end A016223.P7020946870744572259

namespace A016223

/-- `11*a(n-1)-28*a(n-2)+1` -/
def P7020946870744572259.Spec : Prop :=
  ∀ n, P7020946870744572259.a n = A016223 n

/-- Found by the tactic `generating_function`. -/
theorem P7020946870744572259.correct : P7020946870744572259.Spec := by
  sequence_tactic Tactics.generating_function [A016223] [A016223.P7020946870744572259.a, A016223.P164311373200678122.a] [] {numerator := [1], denominator := [1, -12, 39, -28], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016223

/-! ## A016223.P14479364171070490810

`1/18-16/9*4^n+49/18*7^n`
-/

namespace A016223.P14479364171070490810
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 18 - (16 : ℚ) / 9 * (4 ^ n : ℚ) + (49 : ℚ) / 18 * (7 ^ n : ℚ)

end

end A016223.P14479364171070490810

namespace A016223

/-- `1/18-16/9*4^n+49/18*7^n` -/
def P14479364171070490810.Spec : Prop :=
  ∀ n, P14479364171070490810.a n = (A016223 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14479364171070490810.correct : P14479364171070490810.Spec := by
  sequence_tactic Tactics.generating_function [A016223] [A016223.P14479364171070490810.a, A016223.P164311373200678122.a] [] {numerator := [1], denominator := [1, -12, 39, -28], expansion := "canonical", features := []}

end A016223

/-! ## A016223.P4753486231351595960

`∑[4*a(n-1)+7^n]` with `a(0)=1`
-/

namespace A016223.P4753486231351595960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 * f1 (n - 1) + 7 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016223.P4753486231351595960

namespace A016223

/-- `∑[4*a(n-1)+7^n]` -/
def P4753486231351595960.Spec : Prop :=
  ∀ n, (P4753486231351595960.a n : ℤ) = A016223 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4753486231351595960.correct : P4753486231351595960.Spec := by
  sequence_tactic Tactics.keepers_merged [A016223] [A016223.P4753486231351595960.f1, A016223.P4753486231351595960.a, A016223.P164311373200678122.a] []

end A016223

/-! ## A016223.P3458032655905339229

`∑[lcm(7, a(n-1))+4^n]` with `a(0)=1`
-/

namespace A016223.P3458032655905339229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.lcm 7 (f1 (n - 1)) + 4 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016223.P3458032655905339229

namespace A016223

/-- `∑[lcm(7, a(n-1))+4^n]` -/
def P3458032655905339229.Spec : Prop :=
  ∀ n, (P3458032655905339229.a n : ℤ) = A016223 n

end A016223

/-! ## A016223.P10712675461206050720

`∑[4*a(n-1)]+7*a(n-1)` with `a(0)=1`
-/

namespace A016223.P10712675461206050720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 7 * a (n - 1)

end

end A016223.P10712675461206050720

namespace A016223

/-- `∑[4*a(n-1)]+7*a(n-1)` -/
def P10712675461206050720.Spec : Prop :=
  ∀ n, (P10712675461206050720.a n : ℤ) = A016223 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10712675461206050720.correct : P10712675461206050720.Spec := by
  sequence_tactic Tactics.keepers_merged [A016223] [A016223.P10712675461206050720.f1, A016223.P10712675461206050720.a, A016223.P164311373200678122.a] []

end A016223

/-! ## A016223.P14508077146212552234

`∑[A016150(n)]`
-/

namespace A016223.P14508077146212552234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016150 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016223.P14508077146212552234

namespace A016223

/-- `∑[A016150(n)]` -/
def P14508077146212552234.Spec : Prop :=
  ∀ n, P14508077146212552234.a n = A016223 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14508077146212552234.correct : P14508077146212552234.Spec := by
  sequence_tactic Tactics.common_recurrence [A016223] [A016223.P14508077146212552234.f1, A016223.P14508077146212552234.a, A016223.P164311373200678122.a] [A016150, A016150.P12149897730432912728.a] {expansion := "canonical", numerator := [1], denominator := [1, -12, 39, -28], common := [1, -12, 39, -28], part := [1, -11, 28], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -11, 28], [1], 0, 0, []]]}

end A016223

/-! ## A016223.P17551361836137374581

`∑[∑[A109808(n+1)-A000079(n)²]]`
-/

namespace A016223.P17551361836137374581
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109808 (n + 1) - A000079 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016223.P17551361836137374581

namespace A016223

/-- `∑[∑[A109808(n+1)-A000079(n)²]]` -/
def P17551361836137374581.Spec : Prop :=
  ∀ n, P17551361836137374581.a n = A016223 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17551361836137374581.correct : P17551361836137374581.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016223] [A016223.P17551361836137374581.f2, A016223.P17551361836137374581.f1, A016223.P17551361836137374581.a, A016223.P164311373200678122.a] [A000079, A000079.P10855139691139572931.a, A109808, A109808.P10761423487218282710.a]

end A016223

/-! ## A016223.P6760861013494351613

`∑[A125725(n+2)-∑[A122803(n)²]]`
-/

namespace A016223.P6760861013494351613
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122803 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125725 (n + 2) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016223.P6760861013494351613

namespace A016223

/-- `∑[A125725(n+2)-∑[A122803(n)²]]` -/
def P6760861013494351613.Spec : Prop :=
  ∀ n, P6760861013494351613.a n = A016223 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6760861013494351613.correct : P6760861013494351613.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016223] [A016223.P6760861013494351613.f2, A016223.P6760861013494351613.f1, A016223.P6760861013494351613.a, A016223.P164311373200678122.a] [A122803, A122803.P220057073400853330.a, A125725, A125725.P5826183713211194758.a]

end A016223

/-! ## A016223.P3969404662730900339

`∑[A125725(n+2)-∑[A122803(2*n)]]`
-/

namespace A016223.P3969404662730900339
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122803 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125725 (n + 2) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016223.P3969404662730900339

namespace A016223

/-- `∑[A125725(n+2)-∑[A122803(2*n)]]` -/
def P3969404662730900339.Spec : Prop :=
  ∀ n, P3969404662730900339.a n = A016223 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3969404662730900339.correct : P3969404662730900339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016223] [A016223.P3969404662730900339.f2, A016223.P3969404662730900339.f1, A016223.P3969404662730900339.a, A016223.P164311373200678122.a] [A122803, A122803.P220057073400853330.a, A125725, A125725.P5826183713211194758.a]

end A016223

/-!
# A016224: Expansion of 1/((1-x)(1-4x)(1-8x)).

The programs for A016224, the canonical program `A016224.P11325149692284013813` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016224 has offset 0).

The definition of A016224 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-13x+44x^2-32x^3))` (program `A016224.P11325149692284013813`, by `A016224.P11325149692284013813.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016224.P11325149692284013813

`ogf(1/(1-13x+44x^2-32x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016224

/-- `ogf(1/(1-13x+44x^2-32x^3))` -/
def P11325149692284013813.Spec : Prop :=
  ∀ n, P11325149692284013813.a n = A016224 n

theorem P11325149692284013813.correct : P11325149692284013813.Spec := by
  intro n
  simp only [A016224]

end A016224

/-! ## A016224.P16507242285458443353

`12*a(n-1)-32*a(n-2)+1` with `a(0)=1, a(1)=13`
-/

namespace A016224.P16507242285458443353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13] fun n a =>
  12 * a (n - 1) - 32 * a (n - 2) + 1

end

end A016224.P16507242285458443353

namespace A016224

/-- `12*a(n-1)-32*a(n-2)+1` -/
def P16507242285458443353.Spec : Prop :=
  ∀ n, P16507242285458443353.a n = A016224 n

/-- Found by the tactic `generating_function`. -/
theorem P16507242285458443353.correct : P16507242285458443353.Spec := by
  sequence_tactic Tactics.generating_function [A016224] [A016224.P16507242285458443353.a, A016224.P11325149692284013813.a] [] {numerator := [1], denominator := [1, -13, 44, -32], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016224

/-! ## A016224.P13548876157260451882

`1/21-4/3*4^n+16/7*8^n`
-/

namespace A016224.P13548876157260451882
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 21 - (4 : ℚ) / 3 * (4 ^ n : ℚ) + (16 : ℚ) / 7 * (8 ^ n : ℚ)

end

end A016224.P13548876157260451882

namespace A016224

/-- `1/21-4/3*4^n+16/7*8^n` -/
def P13548876157260451882.Spec : Prop :=
  ∀ n, P13548876157260451882.a n = (A016224 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13548876157260451882.correct : P13548876157260451882.Spec := by
  sequence_tactic Tactics.generating_function [A016224] [A016224.P13548876157260451882.a, A016224.P11325149692284013813.a] [] {numerator := [1], denominator := [1, -13, 44, -32], expansion := "canonical", features := []}

end A016224

/-! ## A016224.P15105928541395456650

`∑[∑{#}[n, 4^n*2^#]]`
-/

namespace A016224.P15105928541395456650
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), 4 ^ n * 2 ^ k

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016224.P15105928541395456650

namespace A016224

/-- `∑[∑{#}[n, 4^n*2^#]]` -/
def P15105928541395456650.Spec : Prop :=
  ∀ n, (P15105928541395456650.a n : ℤ) = A016224 n

end A016224

/-! ## A016224.P8046217664886042400

`∑[4*a(n-1)]+8*a(n-1)` with `a(0)=1`
-/

namespace A016224.P8046217664886042400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 8 * a (n - 1)

end

end A016224.P8046217664886042400

namespace A016224

/-- `∑[4*a(n-1)]+8*a(n-1)` -/
def P8046217664886042400.Spec : Prop :=
  ∀ n, (P8046217664886042400.a n : ℤ) = A016224 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8046217664886042400.correct : P8046217664886042400.Spec := by
  sequence_tactic Tactics.keepers_merged [A016224] [A016224.P8046217664886042400.f1, A016224.P8046217664886042400.a, A016224.P11325149692284013813.a] []

end A016224

/-! ## A016224.P7571368004750989859

`∑[(4+C(2, n+2))^n*∑[2^n]]`
-/

namespace A016224.P7571368004750989859
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (4 + Nat.choose 2 (n + 2)) ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016224.P7571368004750989859

namespace A016224

/-- `∑[(4+C(2, n+2))^n*∑[2^n]]` -/
def P7571368004750989859.Spec : Prop :=
  ∀ n, (P7571368004750989859.a n : ℤ) = A016224 n

end A016224

/-! ## A016224.P11052202940476163578

`∑[A016152(1+n)]`
-/

namespace A016224.P11052202940476163578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016152 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016224.P11052202940476163578

namespace A016224

/-- `∑[A016152(1+n)]` -/
def P11052202940476163578.Spec : Prop :=
  ∀ n, P11052202940476163578.a n = A016224 n

end A016224

/-! ## A016224.P1688510831657243284

`∑[A147538(n+1)]/2`
-/

namespace A016224.P1688510831657243284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147538 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A016224.P1688510831657243284

namespace A016224

/-- `∑[A147538(n+1)]/2` -/
def P1688510831657243284.Spec : Prop :=
  ∀ n, P1688510831657243284.a n = (A016224 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1688510831657243284.correct : P1688510831657243284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016224] [A016224.P1688510831657243284.f1, A016224.P1688510831657243284.a, A016224.P11325149692284013813.a] [A147538, A147538.P3948891018729714867.a]

end A016224

/-! ## A016224.P15531591420874838960

`(A046636(n+1)-A007583(n+1))/2`
-/

namespace A016224.P15531591420874838960
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046636 (n + 1) - A007583 (n + 1) : ℚ) / 2

end

end A016224.P15531591420874838960

namespace A016224

/-- `(A046636(n+1)-A007583(n+1))/2` -/
def P15531591420874838960.Spec : Prop :=
  ∀ n, P15531591420874838960.a n = (A016224 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15531591420874838960.correct : P15531591420874838960.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016224] [A016224.P15531591420874838960.a, A016224.P11325149692284013813.a] [A007583, A007583.P12280822276545964020.a, A046636, A046636.P15081528695269799440.a]

end A016224

/-! ## A016224.P8529477483923159348

`∑[A059409(n+1)]/4`
-/

namespace A016224.P8529477483923159348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059409 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4

end

end A016224.P8529477483923159348

namespace A016224

/-- `∑[A059409(n+1)]/4` -/
def P8529477483923159348.Spec : Prop :=
  ∀ n, P8529477483923159348.a n = (A016224 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8529477483923159348.correct : P8529477483923159348.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016224] [A016224.P8529477483923159348.f1, A016224.P8529477483923159348.a, A016224.P11325149692284013813.a] [A059409, A059409.P13303064921923202936.a]

end A016224

/-!
# A016225: Expansion of 1/((1-x)(1-4x)(1-10x)).

The programs for A016225, the canonical program `A016225.P13761311199362023966` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016225 has offset 0).

The definition of A016225 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+54x^2-40x^3))` (program `A016225.P13761311199362023966`, by `A016225.P13761311199362023966.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016225.P13761311199362023966

`ogf(1/(1-15x+54x^2-40x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016225

/-- `ogf(1/(1-15x+54x^2-40x^3))` -/
def P13761311199362023966.Spec : Prop :=
  ∀ n, P13761311199362023966.a n = A016225 n

theorem P13761311199362023966.correct : P13761311199362023966.Spec := by
  intro n
  simp only [A016225]

end A016225

/-! ## A016225.P8080949990220095618

`14*a(n-1)-40*a(n-2)+1` with `a(0)=1, a(1)=15`
-/

namespace A016225.P8080949990220095618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  14 * a (n - 1) - 40 * a (n - 2) + 1

end

end A016225.P8080949990220095618

namespace A016225

/-- `14*a(n-1)-40*a(n-2)+1` -/
def P8080949990220095618.Spec : Prop :=
  ∀ n, P8080949990220095618.a n = A016225 n

/-- Found by the tactic `generating_function`. -/
theorem P8080949990220095618.correct : P8080949990220095618.Spec := by
  sequence_tactic Tactics.generating_function [A016225] [A016225.P8080949990220095618.a, A016225.P13761311199362023966.a] [] {numerator := [1], denominator := [1, -15, 54, -40], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016225

/-! ## A016225.P12237408362482876405

`(50*10^n-24*4^n+1)/27`
-/

namespace A016225.P12237408362482876405
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((50 * 10 ^ n : ℤ) - (24 * 4 ^ n : ℤ) + 1 : ℚ) / 27

end

end A016225.P12237408362482876405

namespace A016225

/-- `(50*10^n-24*4^n+1)/27` -/
def P12237408362482876405.Spec : Prop :=
  ∀ n, P12237408362482876405.a n = (A016225 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12237408362482876405.correct : P12237408362482876405.Spec := by
  sequence_tactic Tactics.generating_function [A016225] [A016225.P12237408362482876405.a, A016225.P13761311199362023966.a] [] {numerator := [1], denominator := [1, -15, 54, -40], expansion := "canonical", features := []}

end A016225

/-! ## A016225.P9065100042652391464

`∑[4^n+10*a(n-1)]` with `a(0)=1`
-/

namespace A016225.P9065100042652391464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 ^ n + 10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016225.P9065100042652391464

namespace A016225

/-- `∑[4^n+10*a(n-1)]` -/
def P9065100042652391464.Spec : Prop :=
  ∀ n, (P9065100042652391464.a n : ℤ) = A016225 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9065100042652391464.correct : P9065100042652391464.Spec := by
  sequence_tactic Tactics.keepers_merged [A016225] [A016225.P9065100042652391464.f1, A016225.P9065100042652391464.a, A016225.P13761311199362023966.a] []

end A016225

/-! ## A016225.P18067770993333380051

`∑[A016157(n)]`
-/

namespace A016225.P18067770993333380051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016157 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016225.P18067770993333380051

namespace A016225

/-- `∑[A016157(n)]` -/
def P18067770993333380051.Spec : Prop :=
  ∀ n, P18067770993333380051.a n = A016225 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18067770993333380051.correct : P18067770993333380051.Spec := by
  sequence_tactic Tactics.common_recurrence [A016225] [A016225.P18067770993333380051.f1, A016225.P18067770993333380051.a, A016225.P13761311199362023966.a] [A016157, A016157.P11380677636563309721.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 54, -40], common := [1, -15, 54, -40], part := [1, -14, 40], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -14, 40], [1], 0, 0, []]]}

end A016225

/-! ## A016225.P851776391446550923

`∑[A000079(n)*A016127(n)]`
-/

namespace A016225.P851776391446550923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A016127 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016225.P851776391446550923

namespace A016225

/-- `∑[A000079(n)*A016127(n)]` -/
def P851776391446550923.Spec : Prop :=
  ∀ n, P851776391446550923.a n = A016225 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P851776391446550923.correct : P851776391446550923.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016225] [A016225.P851776391446550923.f1, A016225.P851776391446550923.a, A016225.P13761311199362023966.a] [A000079, A000079.P10855139691139572931.a, A016127, A016127.P11311616760606984199.a]

end A016225

/-!
# A016226: Expansion of 1/((1-x)(1-4x)(1-11x)).

The programs for A016226, the canonical program `A016226.P15509650281909040958` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016226 has offset 0).

The definition of A016226 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+59x^2-44x^3))` (program `A016226.P15509650281909040958`, by `A016226.P15509650281909040958.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016226.P15509650281909040958

`ogf(1/(1-16x+59x^2-44x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016226

/-- `ogf(1/(1-16x+59x^2-44x^3))` -/
def P15509650281909040958.Spec : Prop :=
  ∀ n, P15509650281909040958.a n = A016226 n

theorem P15509650281909040958.correct : P15509650281909040958.Spec := by
  intro n
  simp only [A016226]

end A016226

/-! ## A016226.P4533676856399477990

`15*a(n-1)-44*a(n-2)+1` with `a(0)=1, a(1)=16`
-/

namespace A016226.P4533676856399477990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n a =>
  15 * a (n - 1) - 44 * a (n - 2) + 1

end

end A016226.P4533676856399477990

namespace A016226

/-- `15*a(n-1)-44*a(n-2)+1` -/
def P4533676856399477990.Spec : Prop :=
  ∀ n, P4533676856399477990.a n = A016226 n

/-- Found by the tactic `generating_function`. -/
theorem P4533676856399477990.correct : P4533676856399477990.Spec := by
  sequence_tactic Tactics.generating_function [A016226] [A016226.P4533676856399477990.a, A016226.P15509650281909040958.a] [] {numerator := [1], denominator := [1, -16, 59, -44], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016226

/-! ## A016226.P8326679699132025929

`∑[4^n+11*a(n-1)]` with `a(0)=1`
-/

namespace A016226.P8326679699132025929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 ^ n + 11 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016226.P8326679699132025929

namespace A016226

/-- `∑[4^n+11*a(n-1)]` -/
def P8326679699132025929.Spec : Prop :=
  ∀ n, (P8326679699132025929.a n : ℤ) = A016226 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8326679699132025929.correct : P8326679699132025929.Spec := by
  sequence_tactic Tactics.keepers_merged [A016226] [A016226.P8326679699132025929.f1, A016226.P8326679699132025929.a, A016226.P15509650281909040958.a] []

end A016226

/-! ## A016226.P5547391461231433583

`∑[A016158(n)]`
-/

namespace A016226.P5547391461231433583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016158 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016226.P5547391461231433583

namespace A016226

/-- `∑[A016158(n)]` -/
def P5547391461231433583.Spec : Prop :=
  ∀ n, P5547391461231433583.a n = A016226 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5547391461231433583.correct : P5547391461231433583.Spec := by
  sequence_tactic Tactics.common_recurrence [A016226] [A016226.P5547391461231433583.f1, A016226.P5547391461231433583.a, A016226.P15509650281909040958.a] [A016158, A016158.P1170342684443735014.a] {expansion := "canonical", numerator := [1], denominator := [1, -16, 59, -44], common := [1, -16, 59, -44], part := [1, -15, 44], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -15, 44], [1], 0, 0, []]]}

end A016226

/-! ## A016226.P12892468343746135384

`∑[A139742(n+1)/7]`
-/

namespace A016226.P12892468343746135384
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139742 (n + 1) : ℚ) / 7

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016226.P12892468343746135384

namespace A016226

/-- `∑[A139742(n+1)/7]` -/
def P12892468343746135384.Spec : Prop :=
  ∀ n, P12892468343746135384.a n = (A016226 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12892468343746135384.correct : P12892468343746135384.Spec := by
  sequence_tactic Tactics.common_recurrence [A016226] [A016226.P12892468343746135384.f1, A016226.P12892468343746135384.a, A016226.P15509650281909040958.a] [A139742, A139742.P7423083674649833393.a] {expansion := "canonical", numerator := [1], denominator := [1, -16, 59, -44], common := [1, -16, 59, -44], part := [1, -15, 44], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016226

/-! ## A016226.P15053238362360728817

`∑[floor(A155632(n+1)/7)]`
-/

namespace A016226.P15053238362360728817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A155632 (n + 1) : ℚ) / 7⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016226.P15053238362360728817

namespace A016226

/-- `∑[floor(A155632(n+1)/7)]` -/
def P15053238362360728817.Spec : Prop :=
  ∀ n, P15053238362360728817.a n = A016226 n

end A016226

/-! ## A016226.P15683356290837861426

`2*A016293(n)-A021094(n)`
-/

namespace A016226.P15683356290837861426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016293 n - A021094 n

end

end A016226.P15683356290837861426

namespace A016226

/-- `2*A016293(n)-A021094(n)` -/
def P15683356290837861426.Spec : Prop :=
  ∀ n, P15683356290837861426.a n = A016226 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15683356290837861426.correct : P15683356290837861426.Spec := by
  sequence_tactic Tactics.common_recurrence [A016226] [A016226.P15683356290837861426.a, A016226.P15509650281909040958.a] [A016293, A016293.P10745021113694873338.a, A021094, A021094.P4765106529237059451.a] {expansion := "canonical", numerator := [1], denominator := [1, -16, 59, -44], common := [1, -33, 405, -2319, 6522, -8448, 3872], part := [1, -33, 405, -2319, 6522, -8448, 3872], cofactor := [1, -17, 74, -88], base := 6, partial_sum := 0, terms := [[[1], [1, -17, 74, -88], [1, -16, 59, -44], 0, 0, []], [[1], [1, -18, 91, -162, 88], [1, -15, 44], 0, 0, []]]}

end A016226

/-!
# A016227: Expansion of g.f. 1/((1-x)*(1-4*x)*(1-12*x)).

The programs for A016227, the canonical program `A016227.P677849717498520082` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016227 has offset 0).

The definition of A016227 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+64x^2-48x^3))` (program `A016227.P677849717498520082`, by `A016227.P677849717498520082.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016227.P677849717498520082

`ogf(1/(1-17x+64x^2-48x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016227

/-- `ogf(1/(1-17x+64x^2-48x^3))` -/
def P677849717498520082.Spec : Prop :=
  ∀ n, P677849717498520082.a n = A016227 n

theorem P677849717498520082.correct : P677849717498520082.Spec := by
  intro n
  simp only [A016227]

end A016227

/-! ## A016227.P16755534863761817919

`16*a(n-1)-48*a(n-2)+1` with `a(0)=1, a(1)=17`
-/

namespace A016227.P16755534863761817919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  16 * a (n - 1) - 48 * a (n - 2) + 1

end

end A016227.P16755534863761817919

namespace A016227

/-- `16*a(n-1)-48*a(n-2)+1` -/
def P16755534863761817919.Spec : Prop :=
  ∀ n, P16755534863761817919.a n = A016227 n

/-- Found by the tactic `generating_function`. -/
theorem P16755534863761817919.correct : P16755534863761817919.Spec := by
  sequence_tactic Tactics.generating_function [A016227] [A016227.P16755534863761817919.a, A016227.P677849717498520082.a] [] {numerator := [1], denominator := [1, -17, 64, -48], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016227

/-! ## A016227.P546671204771213560

`∑[4^n*∑[3^n]]`
-/

namespace A016227.P546671204771213560
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016227.P546671204771213560

namespace A016227

/-- `∑[4^n*∑[3^n]]` -/
def P546671204771213560.Spec : Prop :=
  ∀ n, (P546671204771213560.a n : ℤ) = A016227 n

/-- Found by the tactic `generating_function`. -/
theorem P546671204771213560.correct : P546671204771213560.Spec := by
  sequence_tactic Tactics.generating_function [A016227] [A016227.P546671204771213560.f2, A016227.P546671204771213560.f1, A016227.P546671204771213560.a, A016227.P677849717498520082.a] [] {numerator := [1], denominator := [1, -17, 64, -48], expansion := "canonical", features := ["sum"]}

end A016227

/-! ## A016227.P2819973981964773924

`∑[4*a(n-1)]+12*a(n-1)` with `a(0)=1`
-/

namespace A016227.P2819973981964773924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 12 * a (n - 1)

end

end A016227.P2819973981964773924

namespace A016227

/-- `∑[4*a(n-1)]+12*a(n-1)` -/
def P2819973981964773924.Spec : Prop :=
  ∀ n, (P2819973981964773924.a n : ℤ) = A016227 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2819973981964773924.correct : P2819973981964773924.Spec := by
  sequence_tactic Tactics.keepers_merged [A016227] [A016227.P2819973981964773924.f1, A016227.P2819973981964773924.a, A016227.P677849717498520082.a] []

end A016227

/-! ## A016227.P842683886205058498

`2*A016294(n)-∑[A016294(n)]`
-/

namespace A016227.P842683886205058498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016294 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016294 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016227.P842683886205058498

namespace A016227

/-- `2*A016294(n)-∑[A016294(n)]` -/
def P842683886205058498.Spec : Prop :=
  ∀ n, P842683886205058498.a n = A016227 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P842683886205058498.correct : P842683886205058498.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016227] [A016227.P842683886205058498.f1, A016227.P842683886205058498.a, A016227.P677849717498520082.a] [A016294, A016294.P9847724962132142562.a]

end A016227

/-!
# A016228: Expansion of 1/((1-x)*(1-5*x)(1-6*x)).

The programs for A016228, the canonical program `A016228.P16867048909392698774` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016228 has offset 0).

The definition of A016228 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-12x+41x^2-30x^3))` (program `A016228.P16867048909392698774`, by `A016228.P16867048909392698774.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016228.P16867048909392698774

`ogf(1/(1-12x+41x^2-30x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016228

/-- `ogf(1/(1-12x+41x^2-30x^3))` -/
def P16867048909392698774.Spec : Prop :=
  ∀ n, P16867048909392698774.a n = A016228 n

theorem P16867048909392698774.correct : P16867048909392698774.Spec := by
  intro n
  simp only [A016228]

end A016228

/-! ## A016228.P26961002418070087

`11*a(n-1)-30*a(n-2)+1` with `a(0)=1, a(1)=12`
-/

namespace A016228.P26961002418070087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  11 * a (n - 1) - 30 * a (n - 2) + 1

end

end A016228.P26961002418070087

namespace A016228

/-- `11*a(n-1)-30*a(n-2)+1` -/
def P26961002418070087.Spec : Prop :=
  ∀ n, P26961002418070087.a n = A016228 n

/-- Found by the tactic `generating_function`. -/
theorem P26961002418070087.correct : P26961002418070087.Spec := by
  sequence_tactic Tactics.generating_function [A016228] [A016228.P26961002418070087.a, A016228.P16867048909392698774.a] [] {numerator := [1], denominator := [1, -12, 41, -30], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016228

/-! ## A016228.P13873919813003728272

`1/20-25/4*5^n+36/5*6^n`
-/

namespace A016228.P13873919813003728272
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 20 - (25 : ℚ) / 4 * (5 ^ n : ℚ) + (36 : ℚ) / 5 * (6 ^ n : ℚ)

end

end A016228.P13873919813003728272

namespace A016228

/-- `1/20-25/4*5^n+36/5*6^n` -/
def P13873919813003728272.Spec : Prop :=
  ∀ n, P13873919813003728272.a n = (A016228 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13873919813003728272.correct : P13873919813003728272.Spec := by
  sequence_tactic Tactics.generating_function [A016228] [A016228.P13873919813003728272.a, A016228.P16867048909392698774.a] [] {numerator := [1], denominator := [1, -12, 41, -30], expansion := "canonical", features := []}

end A016228

/-! ## A016228.P9174263733660862386

`∑[5*a(n-1)+6^n]` with `a(0)=1`
-/

namespace A016228.P9174263733660862386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  5 * f1 (n - 1) + 6 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016228.P9174263733660862386

namespace A016228

/-- `∑[5*a(n-1)+6^n]` -/
def P9174263733660862386.Spec : Prop :=
  ∀ n, (P9174263733660862386.a n : ℤ) = A016228 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9174263733660862386.correct : P9174263733660862386.Spec := by
  sequence_tactic Tactics.keepers_merged [A016228] [A016228.P9174263733660862386.f1, A016228.P9174263733660862386.a, A016228.P16867048909392698774.a] []

end A016228

/-! ## A016228.P15669019527827299148

`∑[5*a(n-1)]+6*a(n-1)` with `a(0)=1`
-/

namespace A016228.P15669019527827299148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  5 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6 * a (n - 1)

end

end A016228.P15669019527827299148

namespace A016228

/-- `∑[5*a(n-1)]+6*a(n-1)` -/
def P15669019527827299148.Spec : Prop :=
  ∀ n, (P15669019527827299148.a n : ℤ) = A016228 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15669019527827299148.correct : P15669019527827299148.Spec := by
  sequence_tactic Tactics.keepers_merged [A016228] [A016228.P15669019527827299148.f1, A016228.P15669019527827299148.a, A016228.P16867048909392698774.a] []

end A016228

/-! ## A016228.P7471020341825536922

`∑[∑[A257286(n)]]`
-/

namespace A016228.P7471020341825536922
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257286 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016228.P7471020341825536922

namespace A016228

/-- `∑[∑[A257286(n)]]` -/
def P7471020341825536922.Spec : Prop :=
  ∀ n, P7471020341825536922.a n = A016228 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7471020341825536922.correct : P7471020341825536922.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016228] [A016228.P7471020341825536922.f2, A016228.P7471020341825536922.f1, A016228.P7471020341825536922.a, A016228.P16867048909392698774.a] [A257286, A257286.P16793242784399166819.a]

end A016228

/-! ## A016228.P4130569632926540347

`∑[A005062(n+1)]`
-/

namespace A016228.P4130569632926540347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005062 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016228.P4130569632926540347

namespace A016228

/-- `∑[A005062(n+1)]` -/
def P4130569632926540347.Spec : Prop :=
  ∀ n, P4130569632926540347.a n = A016228 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4130569632926540347.correct : P4130569632926540347.Spec := by
  sequence_tactic Tactics.common_recurrence [A016228] [A016228.P4130569632926540347.f1, A016228.P4130569632926540347.a, A016228.P16867048909392698774.a] [A005062, A005062.P7032567066321491039.a] {expansion := "canonical", numerator := [1], denominator := [1, -12, 41, -30], common := [1, -12, 41, -30], part := [1, -11, 30], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016228

/-! ## A016228.P17050801827967358797

`∑[A155639(n+1)-1]`
-/

namespace A016228.P17050801827967358797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155639 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016228.P17050801827967358797

namespace A016228

/-- `∑[A155639(n+1)-1]` -/
def P17050801827967358797.Spec : Prop :=
  ∀ n, P17050801827967358797.a n = A016228 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17050801827967358797.correct : P17050801827967358797.Spec := by
  sequence_tactic Tactics.common_recurrence [A016228] [A016228.P17050801827967358797.f1, A016228.P17050801827967358797.a, A016228.P16867048909392698774.a] [A155639, A155639.P2274321945435798070.a] {expansion := "canonical", numerator := [1], denominator := [1, -12, 41, -30], common := [1, -12, 41, -30], part := [1, -11, 30], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016228

/-!
# A016229: Inverse of 2220th cyclotomic polynomial.

The programs for A016229, there is no canonical definition to state claims against.
-/

/-! ## A016229.P11776490487101298389

`A015348(A115728(n*(n+1)%2))*A015389(n)`
-/

namespace A016229.P11776490487101298389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015348 (A115728 (n * ((n + 1) % 2))).toNat * A015389 n

end

end A016229.P11776490487101298389

/-! ## A016229.P1508420666493457406

`A015749(n)*A015760(A089851(n))`
-/

namespace A016229.P1508420666493457406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015749 n * A015760 (A089851 n).toNat

end

end A016229.P1508420666493457406

/-! ## A016229.P6453906866169181414

`A015348(A115728(n))*A015389(n)`
-/

namespace A016229.P6453906866169181414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015348 (A115728 n).toNat * A015389 n

end

end A016229.P6453906866169181414

/-! ## A016229.P13449864298733634993

`A015918(n)^A115728(n)*A015749(n)`
-/

namespace A016229.P13449864298733634993
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015918 n : ℚ) ^ (A115728 n : ℤ) * (A015749 n : ℚ)

end

end A016229.P13449864298733634993

/-! ## A016229.P11595920935278308427

`A016236(n)^A115728(n)*A015749(n)`
-/

namespace A016229.P11595920935278308427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016236 n : ℚ) ^ (A115728 n : ℤ) * (A015749 n : ℚ)

end

end A016229.P11595920935278308427

/-! ## A016229.P13536655226637328659

`A016213(2*(n+2))^A115728(n)*A015749(n)`
-/

namespace A016229.P13536655226637328659
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016213 (2 * (n + 2)) : ℚ) ^ (A115728 n : ℤ) * (A015749 n : ℚ)

end

end A016229.P13536655226637328659

/-! ## A016229.P516096137718515796

`A015329(2*n)*A015348(A322900(n))`
-/

namespace A016229.P516096137718515796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015329 (2 * n) * A015348 (A322900 n).toNat

end

end A016229.P516096137718515796

/-! ## A016229.P3935435177998902852

`A015029(n)*A015036(A220466(n+1))`
-/

namespace A016229.P3935435177998902852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015029 n * A015036 (A220466 (n + 1)).toNat

end

end A016229.P3935435177998902852

/-!
# A016230: Expansion of 1/((1-x)(1-5x)(1-7x)).

The programs for A016230, the canonical program `A016230.P10172196558896794715` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016230 has offset 0).

The definition of A016230 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-13x+47x^2-35x^3))` (program `A016230.P10172196558896794715`, by `A016230.P10172196558896794715.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016230.P10172196558896794715

`ogf(1/(1-13x+47x^2-35x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016230

/-- `ogf(1/(1-13x+47x^2-35x^3))` -/
def P10172196558896794715.Spec : Prop :=
  ∀ n, P10172196558896794715.a n = A016230 n

theorem P10172196558896794715.correct : P10172196558896794715.Spec := by
  intro n
  simp only [A016230]

end A016230

/-! ## A016230.P4129094207998893121

`12*a(n-1)-35*a(n-2)+1` with `a(0)=1, a(1)=13`
-/

namespace A016230.P4129094207998893121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13] fun n a =>
  12 * a (n - 1) - 35 * a (n - 2) + 1

end

end A016230.P4129094207998893121

namespace A016230

/-- `12*a(n-1)-35*a(n-2)+1` -/
def P4129094207998893121.Spec : Prop :=
  ∀ n, P4129094207998893121.a n = A016230 n

/-- Found by the tactic `generating_function`. -/
theorem P4129094207998893121.correct : P4129094207998893121.Spec := by
  sequence_tactic Tactics.generating_function [A016230] [A016230.P4129094207998893121.a, A016230.P10172196558896794715.a] [] {numerator := [1], denominator := [1, -13, 47, -35], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016230

/-! ## A016230.P16021793830325684492

`(2*7^(n+2)-3*5^(n+2)+1)/24`
-/

namespace A016230.P16021793830325684492
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 7 ^ (n + 2) : ℤ) - (3 * 5 ^ (n + 2) : ℤ) + 1 : ℚ) / 24

end

end A016230.P16021793830325684492

namespace A016230

/-- `(2*7^(n+2)-3*5^(n+2)+1)/24` -/
def P16021793830325684492.Spec : Prop :=
  ∀ n, P16021793830325684492.a n = (A016230 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16021793830325684492.correct : P16021793830325684492.Spec := by
  sequence_tactic Tactics.generating_function [A016230] [A016230.P16021793830325684492.a, A016230.P10172196558896794715.a] [] {numerator := [1], denominator := [1, -13, 47, -35], expansion := "canonical", features := ["zpow"]}

end A016230

/-! ## A016230.P4018227488794035331

`∑[5^n+7*a(n-1)]` with `a(0)=1`
-/

namespace A016230.P4018227488794035331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  5 ^ n + 7 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016230.P4018227488794035331

namespace A016230

/-- `∑[5^n+7*a(n-1)]` -/
def P4018227488794035331.Spec : Prop :=
  ∀ n, (P4018227488794035331.a n : ℤ) = A016230 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4018227488794035331.correct : P4018227488794035331.Spec := by
  sequence_tactic Tactics.keepers_merged [A016230] [A016230.P4018227488794035331.f1, A016230.P4018227488794035331.a, A016230.P10172196558896794715.a] []

end A016230

/-! ## A016230.P9311469913880239067

`∑[lcm(5, a(n-1))+7^n]` with `a(0)=1`
-/

namespace A016230.P9311469913880239067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.lcm 5 (f1 (n - 1)) + 7 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016230.P9311469913880239067

namespace A016230

/-- `∑[lcm(5, a(n-1))+7^n]` -/
def P9311469913880239067.Spec : Prop :=
  ∀ n, (P9311469913880239067.a n : ℤ) = A016230 n

end A016230

/-! ## A016230.P15289030834404935992

`∑[5*a(n-1)]+7*a(n-1)` with `a(0)=1`
-/

namespace A016230.P15289030834404935992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  5 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 7 * a (n - 1)

end

end A016230.P15289030834404935992

namespace A016230

/-- `∑[5*a(n-1)]+7*a(n-1)` -/
def P15289030834404935992.Spec : Prop :=
  ∀ n, (P15289030834404935992.a n : ℤ) = A016230 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15289030834404935992.correct : P15289030834404935992.Spec := by
  sequence_tactic Tactics.keepers_merged [A016230] [A016230.P15289030834404935992.f1, A016230.P15289030834404935992.a, A016230.P10172196558896794715.a] []

end A016230

/-! ## A016230.P12219631713049172354

`∑[A016161(n)]`
-/

namespace A016230.P12219631713049172354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016161 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016230.P12219631713049172354

namespace A016230

/-- `∑[A016161(n)]` -/
def P12219631713049172354.Spec : Prop :=
  ∀ n, P12219631713049172354.a n = A016230 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12219631713049172354.correct : P12219631713049172354.Spec := by
  sequence_tactic Tactics.common_recurrence [A016230] [A016230.P12219631713049172354.f1, A016230.P12219631713049172354.a, A016230.P10172196558896794715.a] [A016161, A016161.P18123315951589382043.a] {expansion := "canonical", numerator := [1], denominator := [1, -13, 47, -35], common := [1, -13, 47, -35], part := [1, -12, 35], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -12, 35], [1], 0, 0, []]]}

end A016230

/-! ## A016230.P16113992735686324690

`∑[A081200(n+1)]`
-/

namespace A016230.P16113992735686324690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081200 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016230.P16113992735686324690

namespace A016230

/-- `∑[A081200(n+1)]` -/
def P16113992735686324690.Spec : Prop :=
  ∀ n, P16113992735686324690.a n = A016230 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16113992735686324690.correct : P16113992735686324690.Spec := by
  sequence_tactic Tactics.common_recurrence [A016230] [A016230.P16113992735686324690.f1, A016230.P16113992735686324690.a, A016230.P10172196558896794715.a] [A081200, A081200.P10632035818669258062.a] {expansion := "canonical", numerator := [1], denominator := [1, -13, 47, -35], common := [1, -13, 47, -35], part := [1, -12, 35], cofactor := [1], base := 3, partial_sum := 1, terms := [[[0, 1], [1, -12, 35], [1], 1, 0, []]]}

end A016230

/-! ## A016230.P16878714253831337071

`A081033(n)+a(n-2)` with `a(0)=1, a(1)=13`
-/

namespace A016230.P16878714253831337071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13] fun n a =>
  A081033 n + a (n - 2)

end

end A016230.P16878714253831337071

namespace A016230

/-- `A081033(n)+a(n-2)` -/
def P16878714253831337071.Spec : Prop :=
  ∀ n, P16878714253831337071.a n = A016230 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16878714253831337071.correct : P16878714253831337071.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016230] [A016230.P16878714253831337071.a, A016230.P10172196558896794715.a] [A081033, A081033.P6880637387556337734.a]

end A016230

/-! ## A016230.P7211974615533527284

`A016161(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A016230.P7211974615533527284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016161 n + a (A023443 n).toNat

end

end A016230.P7211974615533527284

namespace A016230

/-- `A016161(n)+a(A023443(n))` -/
def P7211974615533527284.Spec : Prop :=
  ∀ n, P7211974615533527284.a n = A016230 n

end A016230

/-! ## A016230.P6030804949750059786

`2*A016296(n)-∑[A016296(n)]`
-/

namespace A016230.P6030804949750059786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016296 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016296 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016230.P6030804949750059786

namespace A016230

/-- `2*A016296(n)-∑[A016296(n)]` -/
def P6030804949750059786.Spec : Prop :=
  ∀ n, P6030804949750059786.a n = A016230 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6030804949750059786.correct : P6030804949750059786.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016230] [A016230.P6030804949750059786.f1, A016230.P6030804949750059786.a, A016230.P10172196558896794715.a] [A016296, A016296.P14472339762622013823.a]

end A016230

/-!
# A016231: Inverse of 2222nd cyclotomic polynomial.

The programs for A016231, there is no canonical definition to state claims against.
-/

/-! ## A016231.P9216317212176747891

`(-1)^n*A015120(n)`
-/

namespace A016231.P9216317212176747891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A015120 n

end

end A016231.P9216317212176747891

/-! ## A016231.P17771835825219321495

`A015120(n)*A033999(n)`
-/

namespace A016231.P17771835825219321495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015120 n * A033999 n

end

end A016231.P17771835825219321495

/-! ## A016231.P11906679554105767992

`A015120(n)/(A004442(n)-n)`
-/

namespace A016231.P11906679554105767992
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015120 n : ℚ) / (A004442 n - (n : ℤ) : ℚ)

end

end A016231.P11906679554105767992

/-! ## A016231.P11991225385121263659

`A015120(n)/A033999(n)^A023209(n+1)`
-/

namespace A016231.P11991225385121263659
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015120 n : ℚ) / (A033999 n : ℚ) ^ (A023209 (n + 1) : ℤ)

end

end A016231.P11991225385121263659

/-! ## A016231.P14084531628267736707

`A015120(n)/A033999(n)^A023210(n+1)`
-/

namespace A016231.P14084531628267736707
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015120 n : ℚ) / (A033999 n : ℚ) ^ (A023210 (n + 1) : ℤ)

end

end A016231.P14084531628267736707

/-! ## A016231.P17996303732715274957

`A015120(n)/A033999(n)^A230217(n+1)`
-/

namespace A016231.P17996303732715274957
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015120 n : ℚ) / (A033999 n : ℚ) ^ (A230217 (n + 1) : ℤ)

end

end A016231.P17996303732715274957

/-! ## A016231.P17794897975456596838

`(A341027(n)-1)*a(n-1)` with `a(0)=1`
-/

namespace A016231.P17794897975456596838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (A341027 (n + 220) - 1) * a (n - 1)

end

end A016231.P17794897975456596838

/-! ## A016231.P8466771158889117982

`(A217657(A051022(n))²-1)*a(n-1)` with `a(0)=1`
-/

namespace A016231.P8466771158889117982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (A217657 (A051022 n).toNat ^ 2 - 1) * a (n - 1)

end

end A016231.P8466771158889117982

/-! ## A016231.P18338982102455462519

`A015351(n)*A015366(A011858(n))`
-/

namespace A016231.P18338982102455462519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015351 n * A015366 (A011858 n).toNat

end

end A016231.P18338982102455462519

/-! ## A016231.P13317727247249502037

`A014932(floor(A043072(n+1)/3))*A033999(n)`
-/

namespace A016231.P13317727247249502037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014932 ⌊(A043072 (n + 1) : ℚ) / 3⌋.toNat * A033999 n

end

end A016231.P13317727247249502037

/-! ## A016231.P9767650145356558040

`round(A164117(3*n+2)/∑[A350861(n)])`
-/

namespace A016231.P9767650145356558040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350861 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A164117 (3 * n + 2) : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ))

end

end A016231.P9767650145356558040

/-! ## A016231.P239690889008744011

`val(A348414(2*(n+1)), A320691(n+3))-a(n-1)` with `a(0)=1`
-/

namespace A016231.P239690889008744011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.valuation (A348414 (2 * (n + 1))).toNat (A320691 (n + 3)).toNat : ℤ) - a (n - 1)

end

end A016231.P239690889008744011

/-!
# A016233: Expansion of 1/((1-x)(1-5x)(1-8x)).

The programs for A016233, the canonical program `A016233.P6788730600720823943` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016233 has offset 0).

The definition of A016233 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+53x^2-40x^3))` (program `A016233.P6788730600720823943`, by `A016233.P6788730600720823943.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016233.P6788730600720823943

`ogf(1/(1-14x+53x^2-40x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016233

/-- `ogf(1/(1-14x+53x^2-40x^3))` -/
def P6788730600720823943.Spec : Prop :=
  ∀ n, P6788730600720823943.a n = A016233 n

theorem P6788730600720823943.correct : P6788730600720823943.Spec := by
  intro n
  simp only [A016233]

end A016233

/-! ## A016233.P7115548782075114552

`13*a(n-1)-40*a(n-2)+1` with `a(0)=1, a(1)=14`
-/

namespace A016233.P7115548782075114552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14] fun n a =>
  13 * a (n - 1) - 40 * a (n - 2) + 1

end

end A016233.P7115548782075114552

namespace A016233

/-- `13*a(n-1)-40*a(n-2)+1` -/
def P7115548782075114552.Spec : Prop :=
  ∀ n, P7115548782075114552.a n = A016233 n

/-- Found by the tactic `generating_function`. -/
theorem P7115548782075114552.correct : P7115548782075114552.Spec := by
  sequence_tactic Tactics.generating_function [A016233] [A016233.P7115548782075114552.a, A016233.P6788730600720823943.a] [] {numerator := [1], denominator := [1, -14, 53, -40], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016233

/-! ## A016233.P11538841163647659092

`∑[5*a(n-1)+8^n]` with `a(0)=1`
-/

namespace A016233.P11538841163647659092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  5 * f1 (n - 1) + 8 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016233.P11538841163647659092

namespace A016233

/-- `∑[5*a(n-1)+8^n]` -/
def P11538841163647659092.Spec : Prop :=
  ∀ n, (P11538841163647659092.a n : ℤ) = A016233 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11538841163647659092.correct : P11538841163647659092.Spec := by
  sequence_tactic Tactics.keepers_merged [A016233] [A016233.P11538841163647659092.f1, A016233.P11538841163647659092.a, A016233.P6788730600720823943.a] []

end A016233

/-! ## A016233.P14495284605489023912

`∑[5*a(n-1)]+8*a(n-1)` with `a(0)=1`
-/

namespace A016233.P14495284605489023912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  5 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 8 * a (n - 1)

end

end A016233.P14495284605489023912

namespace A016233

/-- `∑[5*a(n-1)]+8*a(n-1)` -/
def P14495284605489023912.Spec : Prop :=
  ∀ n, (P14495284605489023912.a n : ℤ) = A016233 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14495284605489023912.correct : P14495284605489023912.Spec := by
  sequence_tactic Tactics.keepers_merged [A016233] [A016233.P14495284605489023912.f1, A016233.P14495284605489023912.a, A016233.P6788730600720823943.a] []

end A016233

/-! ## A016233.P2555948969001817174

`∑[A016162(n)]`
-/

namespace A016233.P2555948969001817174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016162 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016233.P2555948969001817174

namespace A016233

/-- `∑[A016162(n)]` -/
def P2555948969001817174.Spec : Prop :=
  ∀ n, P2555948969001817174.a n = A016233 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2555948969001817174.correct : P2555948969001817174.Spec := by
  sequence_tactic Tactics.common_recurrence [A016233] [A016233.P2555948969001817174.f1, A016233.P2555948969001817174.a, A016233.P6788730600720823943.a] [A016162, A016162.P16172727279321992030.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 53, -40], common := [1, -14, 53, -40], part := [1, -13, 40], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -13, 40], [1], 0, 0, []]]}

end A016233

/-! ## A016233.P11851668341469849245

`A016282(n)+∑[A016290(n)-A016282(n)]`
-/

namespace A016233.P11851668341469849245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016290 n - A016282 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016282 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016233.P11851668341469849245

namespace A016233

/-- `A016282(n)+∑[A016290(n)-A016282(n)]` -/
def P11851668341469849245.Spec : Prop :=
  ∀ n, P11851668341469849245.a n = A016233 n

end A016233

/-! ## A016233.P8959815558945133360

`A016297(n)+A016297(n)-∑[A016297(n)]`
-/

namespace A016233.P8959815558945133360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016297 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016297 n + (A016297 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016233.P8959815558945133360

namespace A016233

/-- `A016297(n)+A016297(n)-∑[A016297(n)]` -/
def P8959815558945133360.Spec : Prop :=
  ∀ n, P8959815558945133360.a n = A016233 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8959815558945133360.correct : P8959815558945133360.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016233] [A016233.P8959815558945133360.f1, A016233.P8959815558945133360.a, A016233.P6788730600720823943.a] [A016297, A016297.P4364611020213193519.a]

end A016233

/-! ## A016233.P5555822875432705738

`∑[A191468(n+1)/3]`
-/

namespace A016233.P5555822875432705738
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A191468 (n + 1) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016233.P5555822875432705738

namespace A016233

/-- `∑[A191468(n+1)/3]` -/
def P5555822875432705738.Spec : Prop :=
  ∀ n, P5555822875432705738.a n = (A016233 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5555822875432705738.correct : P5555822875432705738.Spec := by
  sequence_tactic Tactics.common_recurrence [A016233] [A016233.P5555822875432705738.f1, A016233.P5555822875432705738.a, A016233.P6788730600720823943.a] [A191468, A191468.P13632726222667536043.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 53, -40], common := [1, -14, 53, -40], part := [1, -13, 40], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016233

/-! ## A016233.P14082538729780735104

`2*A016297(n)-∑[A016297(n)]`
-/

namespace A016233.P14082538729780735104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016297 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016297 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016233.P14082538729780735104

namespace A016233

/-- `2*A016297(n)-∑[A016297(n)]` -/
def P14082538729780735104.Spec : Prop :=
  ∀ n, P14082538729780735104.a n = A016233 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14082538729780735104.correct : P14082538729780735104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016233] [A016233.P14082538729780735104.f1, A016233.P14082538729780735104.a, A016233.P6788730600720823943.a] [A016297, A016297.P4364611020213193519.a]

end A016233

/-!
# A016234: Expansion of 1/((1-x) * (1-5*x) * (1-9*x)).

The programs for A016234, the canonical program `A016234.P12440857085412846442` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016234 has offset 0).

The definition of A016234 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+59x^2-45x^3))` (program `A016234.P12440857085412846442`, by `A016234.P12440857085412846442.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016234.P12440857085412846442

`ogf(1/(1-15x+59x^2-45x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016234

/-- `ogf(1/(1-15x+59x^2-45x^3))` -/
def P12440857085412846442.Spec : Prop :=
  ∀ n, P12440857085412846442.a n = A016234 n

theorem P12440857085412846442.correct : P12440857085412846442.Spec := by
  intro n
  simp only [A016234]

end A016234

/-! ## A016234.P14031538262727373997

`14*a(n-1)-45*a(n-2)+1` with `a(0)=1, a(1)=15`
-/

namespace A016234.P14031538262727373997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  14 * a (n - 1) - 45 * a (n - 2) + 1

end

end A016234.P14031538262727373997

namespace A016234

/-- `14*a(n-1)-45*a(n-2)+1` -/
def P14031538262727373997.Spec : Prop :=
  ∀ n, P14031538262727373997.a n = A016234 n

/-- Found by the tactic `generating_function`. -/
theorem P14031538262727373997.correct : P14031538262727373997.Spec := by
  sequence_tactic Tactics.generating_function [A016234] [A016234.P14031538262727373997.a, A016234.P12440857085412846442.a] [] {numerator := [1], denominator := [1, -15, 59, -45], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016234

/-! ## A016234.P12172010284632549349

`(9^(n+2)-2*5^(n+2)+1)/32`
-/

namespace A016234.P12172010284632549349
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (n + 2) : ℤ) - (2 * 5 ^ (n + 2) : ℤ) + 1 : ℚ) / 32

end

end A016234.P12172010284632549349

namespace A016234

/-- `(9^(n+2)-2*5^(n+2)+1)/32` -/
def P12172010284632549349.Spec : Prop :=
  ∀ n, P12172010284632549349.a n = (A016234 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12172010284632549349.correct : P12172010284632549349.Spec := by
  sequence_tactic Tactics.generating_function [A016234] [A016234.P12172010284632549349.a, A016234.P12440857085412846442.a] [] {numerator := [1], denominator := [1, -15, 59, -45], expansion := "canonical", features := ["zpow"]}

end A016234

/-! ## A016234.P5850057319617485858

`∑[5^n+9*a(n-1)]` with `a(0)=1`
-/

namespace A016234.P5850057319617485858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  5 ^ n + 9 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016234.P5850057319617485858

namespace A016234

/-- `∑[5^n+9*a(n-1)]` -/
def P5850057319617485858.Spec : Prop :=
  ∀ n, (P5850057319617485858.a n : ℤ) = A016234 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5850057319617485858.correct : P5850057319617485858.Spec := by
  sequence_tactic Tactics.keepers_merged [A016234] [A016234.P5850057319617485858.f1, A016234.P5850057319617485858.a, A016234.P12440857085412846442.a] []

end A016234

/-! ## A016234.P14023660476934493781

`∑[A016163(n)]`
-/

namespace A016234.P14023660476934493781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016163 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016234.P14023660476934493781

namespace A016234

/-- `∑[A016163(n)]` -/
def P14023660476934493781.Spec : Prop :=
  ∀ n, P14023660476934493781.a n = A016234 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14023660476934493781.correct : P14023660476934493781.Spec := by
  sequence_tactic Tactics.common_recurrence [A016234] [A016234.P14023660476934493781.f1, A016234.P14023660476934493781.a, A016234.P12440857085412846442.a] [A016163, A016163.P10799309889817842014.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 59, -45], common := [1, -15, 59, -45], part := [1, -14, 45], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -14, 45], [1], 0, 0, []]]}

end A016234

/-! ## A016234.P14972487711141776532

`5*a(n-1)+A002452(n+1)` with `a(0)=1`
-/

namespace A016234.P14972487711141776532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  5 * a (n - 1) + A002452 (n + 1)

end

end A016234.P14972487711141776532

namespace A016234

/-- `5*a(n-1)+A002452(n+1)` -/
def P14972487711141776532.Spec : Prop :=
  ∀ n, P14972487711141776532.a n = A016234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14972487711141776532.correct : P14972487711141776532.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016234] [A016234.P14972487711141776532.a, A016234.P12440857085412846442.a] [A002452, A002452.P5938841596421156250.a]

end A016234

/-! ## A016234.P4127793347016699159

`∑[A211866(n+1)-A104891(n)]`
-/

namespace A016234.P4127793347016699159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211866 (n + 1) - A104891 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016234.P4127793347016699159

namespace A016234

/-- `∑[A211866(n+1)-A104891(n)]` -/
def P4127793347016699159.Spec : Prop :=
  ∀ n, P4127793347016699159.a n = A016234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4127793347016699159.correct : P4127793347016699159.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016234] [A016234.P4127793347016699159.f1, A016234.P4127793347016699159.a, A016234.P12440857085412846442.a] [A104891, A104891.P2863939410417364905.a, A211866, A211866.P6026757489020905335.a]

end A016234

/-! ## A016234.P2857767903802080884

`A016298(n)+A016298(n)-∑[A016298(n)]`
-/

namespace A016234.P2857767903802080884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016298 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016298 n + (A016298 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016234.P2857767903802080884

namespace A016234

/-- `A016298(n)+A016298(n)-∑[A016298(n)]` -/
def P2857767903802080884.Spec : Prop :=
  ∀ n, P2857767903802080884.a n = A016234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2857767903802080884.correct : P2857767903802080884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016234] [A016234.P2857767903802080884.f1, A016234.P2857767903802080884.a, A016234.P12440857085412846442.a] [A016298, A016298.P4630635340952147726.a]

end A016234

/-! ## A016234.P4762563403498145340

`∑[A191466(n+1)/4]`
-/

namespace A016234.P4762563403498145340
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A191466 (n + 1) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016234.P4762563403498145340

namespace A016234

/-- `∑[A191466(n+1)/4]` -/
def P4762563403498145340.Spec : Prop :=
  ∀ n, P4762563403498145340.a n = (A016234 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P4762563403498145340.correct : P4762563403498145340.Spec := by
  sequence_tactic Tactics.common_recurrence [A016234] [A016234.P4762563403498145340.f1, A016234.P4762563403498145340.a, A016234.P12440857085412846442.a] [A191466, A191466.P15497266519023705501.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 59, -45], common := [1, -15, 59, -45], part := [1, -14, 45], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016234

/-! ## A016234.P5257317199252433743

`2*A016298(n)-∑[A016298(n)]`
-/

namespace A016234.P5257317199252433743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016298 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016298 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016234.P5257317199252433743

namespace A016234

/-- `2*A016298(n)-∑[A016298(n)]` -/
def P5257317199252433743.Spec : Prop :=
  ∀ n, P5257317199252433743.a n = A016234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5257317199252433743.correct : P5257317199252433743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016234] [A016234.P5257317199252433743.f1, A016234.P5257317199252433743.a, A016234.P12440857085412846442.a] [A016298, A016298.P4630635340952147726.a]

end A016234

/-!
# A016235: Inverse of 2226th cyclotomic polynomial.

The programs for A016235, there is no canonical definition to state claims against.
-/

/-! ## A016235.P9564655816224234917

`A015712(A015739(n+1))*A015731(n)`
-/

namespace A016235.P9564655816224234917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015712 (A015739 (n + 1)).toNat * A015731 n

end

end A016235.P9564655816224234917

/-! ## A016235.P16887767481639994115

`A015712(A015740(n+1))*A015731(n)`
-/

namespace A016235.P16887767481639994115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015712 (A015740 (n + 1)).toNat * A015731 n

end

end A016235.P16887767481639994115

/-! ## A016235.P6479977998201433188

`A015642(A008582(n+1))*A015668(n)*A033999(n)`
-/

namespace A016235.P6479977998201433188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015642 (A008582 (n + 1)).toNat * A015668 n * A033999 n

end

end A016235.P6479977998201433188

/-! ## A016235.P3220928415616365684

`A015366(A119620(n))*A015563(n)`
-/

namespace A016235.P3220928415616365684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015366 (A119620 n).toNat * A015563 n

end

end A016235.P3220928415616365684

/-! ## A016235.P18375844897727887323

`A015726(A015737(n+1))*A015731(n)`
-/

namespace A016235.P18375844897727887323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015726 (A015737 (n + 1)).toNat * A015731 n

end

end A016235.P18375844897727887323

/-! ## A016235.P4847365231592110043

`A015563(n)*A016236(A119620(n+2))`
-/

namespace A016235.P4847365231592110043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015563 n * A016236 (A119620 (n + 2)).toNat

end

end A016235.P4847365231592110043

/-! ## A016235.P8969806679925436170

`A014996(A283657(n+1))*A015987(n)`
-/

namespace A016235.P8969806679925436170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014996 (A283657 (n + 1)).toNat * A015987 n

end

end A016235.P8969806679925436170

/-! ## A016235.P396697075558590758

`A014996(A283657(n+1))*A016015(n)`
-/

namespace A016235.P396697075558590758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014996 (A283657 (n + 1)).toNat * A016015 n

end

end A016235.P396697075558590758

/-! ## A016235.P2153178311841529566

`A014996(A283657(n+1))²*A015983(n)`
-/

namespace A016235.P2153178311841529566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014996 (A283657 (n + 1)).toNat ^ 2 * A015983 n

end

end A016235.P2153178311841529566

/-! ## A016235.P2129668156963675411

`A015526(A162499(2*(n+2)))*A015542(n)*(-1)^n`
-/

namespace A016235.P2129668156963675411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015526 (A162499 (2 * (n + 2))).toNat * A015542 n * (-1) ^ n

end

end A016235.P2129668156963675411

/-!
# A016236: Inverse of 2227th cyclotomic polynomial.

The programs for A016236, there is no canonical definition to state claims against.
-/

/-! ## A016236.P17679651195433330742

`A014958(∑[(A367226(3*n+5)+A305735(n+1))%2])`
-/

namespace A016236.P17679651195433330742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A367226 (3 * n + 5) + A305735 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014958 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016236.P17679651195433330742

/-! ## A016236.P2453458623637997580

`C(2, A308855(A397825(n+1)))`
-/

namespace A016236.P2453458623637997580
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A308855 (A397825 (n + 1)).toNat).toNat

end

end A016236.P2453458623637997580

/-! ## A016236.P6171035656903814834

`A147612(∑[A216601(1+n)]²)`
-/

namespace A016236.P6171035656903814834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216601 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147612 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2).toNat

end

end A016236.P6171035656903814834

/-! ## A016236.P1872390365969438545

`C(n, lt[A327219(A284249(n)), 1])`
-/

namespace A016236.P1872390365969438545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327219 (A284249 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A016236.P1872390365969438545

/-! ## A016236.P8053392255524131833

`A010054(∑[comp[A315709(n+3)]])`
-/

namespace A016236.P8053392255524131833
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315709 (n + 3)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016236.P8053392255524131833

/-! ## A016236.P6096769873369656210

`A181004(A260529(round(n/2)+1))`
-/

namespace A016236.P6096769873369656210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181004 (A260529 (SequenceMachineLib.roundAway ((n : ℚ) / 2) + 1).toNat).toNat

end

end A016236.P6096769873369656210

/-! ## A016236.P15649157608948371626

`ceil(A015930(n)/A144722(n+1))`
-/

namespace A016236.P15649157608948371626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A015930 n : ℚ) / (A144722 (n + 1) : ℚ)⌉

end

end A016236.P15649157608948371626

/-! ## A016236.P4127861603563385696

`A388072(∑[char[A007354(n+1)]]²!)`
-/

namespace A016236.P4127861603563385696
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007354 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388072 (Nat.factorial ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2))

end

end A016236.P4127861603563385696

/-! ## A016236.P4905627763041129453

`C(A001055(A322529(n+3)), A185227(n))`
-/

namespace A016236.P4905627763041129453
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A001055 (A322529 (n + 3)).toNat).toNat (A185227 n).toNat

end

end A016236.P4905627763041129453

/-! ## A016236.P10424668043336705574

`val(A205753(n+1), A205753(A375396(n+1)))`
-/

namespace A016236.P10424668043336705574
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A205753 (n + 1)).toNat (A205753 (A375396 (n + 1)).toNat).toNat

end

end A016236.P10424668043336705574

/-! ## A016236.P3382043455057508679

`A010054(∑[comp[A110474(n+2)]])`
-/

namespace A016236.P3382043455057508679
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110474 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016236.P3382043455057508679

/-! ## A016236.P8269986192891470364

`C(A045497(2*(n+1)), A123108(A318585(n+1)))`
-/

namespace A016236.P8269986192891470364
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A045497 (2 * (n + 1))).toNat (A123108 (A318585 (n + 1)).toNat).toNat

end

end A016236.P8269986192891470364

/-! ## A016236.P17598672561745314048

`val(A060264(2*(n+1)), A090108(A060264(2*(n+1))))`
-/

namespace A016236.P17598672561745314048
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A060264 (2 * (n + 1))).toNat (A090108 (A060264 (2 * (n + 1))).toNat).toNat

end

end A016236.P17598672561745314048

/-! ## A016236.P14377582022976818454

`and(1, ∏[A184348(n+3)])`
-/

namespace A016236.P14377582022976818454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184348 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A016236.P14377582022976818454

/-! ## A016236.P12418505841632951517

`A258021(A000110(∑[char[(n+3)²+n]]))`
-/

namespace A016236.P12418505841632951517
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 3) ^ 2 + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258021 (A000110 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A016236.P12418505841632951517

/-!
# A016237: Expansion of 1/((1-x)(1-5x)(1-10x)).

The programs for A016237, the canonical program `A016237.P9737765176583576882` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016237 has offset 0).

The definition of A016237 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+65x^2-50x^3))` (program `A016237.P9737765176583576882`, by `A016237.P9737765176583576882.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016237.P9737765176583576882

`ogf(1/(1-16x+65x^2-50x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016237

/-- `ogf(1/(1-16x+65x^2-50x^3))` -/
def P9737765176583576882.Spec : Prop :=
  ∀ n, P9737765176583576882.a n = A016237 n

theorem P9737765176583576882.correct : P9737765176583576882.Spec := by
  intro n
  simp only [A016237]

end A016237

/-! ## A016237.P13338186947111394004

`15*a(n-1)-50*a(n-2)+1` with `a(0)=1, a(1)=16`
-/

namespace A016237.P13338186947111394004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n a =>
  15 * a (n - 1) - 50 * a (n - 2) + 1

end

end A016237.P13338186947111394004

namespace A016237

/-- `15*a(n-1)-50*a(n-2)+1` -/
def P13338186947111394004.Spec : Prop :=
  ∀ n, P13338186947111394004.a n = A016237 n

/-- Found by the tactic `generating_function`. -/
theorem P13338186947111394004.correct : P13338186947111394004.Spec := by
  sequence_tactic Tactics.generating_function [A016237] [A016237.P13338186947111394004.a, A016237.P9737765176583576882.a] [] {numerator := [1], denominator := [1, -16, 65, -50], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016237

/-! ## A016237.P17230648810626265069

`(8*10^(n+1)-9*5^(n+1)+1)/36`
-/

namespace A016237.P17230648810626265069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 * 10 ^ (n + 1) : ℤ) - (9 * 5 ^ (n + 1) : ℤ) + 1 : ℚ) / 36

end

end A016237.P17230648810626265069

namespace A016237

/-- `(8*10^(n+1)-9*5^(n+1)+1)/36` -/
def P17230648810626265069.Spec : Prop :=
  ∀ n, P17230648810626265069.a n = (A016237 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17230648810626265069.correct : P17230648810626265069.Spec := by
  sequence_tactic Tactics.generating_function [A016237] [A016237.P17230648810626265069.a, A016237.P9737765176583576882.a] [] {numerator := [1], denominator := [1, -16, 65, -50], expansion := "canonical", features := ["zpow"]}

end A016237

/-! ## A016237.P1907428245443111136

`∑[10^n]+5*a(n-1)` with `a(0)=1`
-/

namespace A016237.P1907428245443111136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 5 * a (n - 1)

end

end A016237.P1907428245443111136

namespace A016237

/-- `∑[10^n]+5*a(n-1)` -/
def P1907428245443111136.Spec : Prop :=
  ∀ n, (P1907428245443111136.a n : ℤ) = A016237 n

/-- Found by the tactic `generating_function`. -/
theorem P1907428245443111136.correct : P1907428245443111136.Spec := by
  sequence_tactic Tactics.generating_function [A016237] [A016237.P1907428245443111136.f1, A016237.P1907428245443111136.a, A016237.P9737765176583576882.a] [] {numerator := [1], denominator := [1, -16, 65, -50], expansion := "canonical", seeds := 1, shifts := [1], features := ["sum"]}

end A016237

/-! ## A016237.P5759155683614630643

`∑[(5+C(2, n+2))^n*∑[2^n]]`
-/

namespace A016237.P5759155683614630643
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (5 + Nat.choose 2 (n + 2)) ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016237.P5759155683614630643

namespace A016237

/-- `∑[(5+C(2, n+2))^n*∑[2^n]]` -/
def P5759155683614630643.Spec : Prop :=
  ∀ n, (P5759155683614630643.a n : ℤ) = A016237 n

end A016237

/-! ## A016237.P684286748871015770

`∑[A016164(n)]`
-/

namespace A016237.P684286748871015770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016164 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016237.P684286748871015770

namespace A016237

/-- `∑[A016164(n)]` -/
def P684286748871015770.Spec : Prop :=
  ∀ n, P684286748871015770.a n = A016237 n

/-- Found by the tactic `common_recurrence`. -/
theorem P684286748871015770.correct : P684286748871015770.Spec := by
  sequence_tactic Tactics.common_recurrence [A016237] [A016237.P684286748871015770.f1, A016237.P684286748871015770.a, A016237.P9737765176583576882.a] [A016164, A016164.P6708028263228457112.a] {expansion := "canonical", numerator := [1], denominator := [1, -16, 65, -50], common := [1, -16, 65, -50], part := [1, -15, 50], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -15, 50], [1], 0, 0, []]]}

end A016237

/-! ## A016237.P15488455802260877939

`∑[5^n*A126646(n)]`
-/

namespace A016237.P15488455802260877939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℤ) * A126646 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016237.P15488455802260877939

namespace A016237

/-- `∑[5^n*A126646(n)]` -/
def P15488455802260877939.Spec : Prop :=
  ∀ n, P15488455802260877939.a n = A016237 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15488455802260877939.correct : P15488455802260877939.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016237] [A016237.P15488455802260877939.f1, A016237.P15488455802260877939.a, A016237.P9737765176583576882.a] [A126646, A126646.P3746310572697910447.a]

end A016237

/-! ## A016237.P15935503932647843678

`∑[∑[A000079(n)]*5^n]`
-/

namespace A016237.P15935503932647843678
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * (5 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016237.P15935503932647843678

namespace A016237

/-- `∑[∑[A000079(n)]*5^n]` -/
def P15935503932647843678.Spec : Prop :=
  ∀ n, P15935503932647843678.a n = A016237 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15935503932647843678.correct : P15935503932647843678.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016237] [A016237.P15935503932647843678.f2, A016237.P15935503932647843678.f1, A016237.P15935503932647843678.a, A016237.P9737765176583576882.a] [A000079, A000079.P10855139691139572931.a]

end A016237

/-! ## A016237.P9102062990405496107

`A002276(n+1)-∑[5^n]`
-/

namespace A016237.P9102062990405496107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002276 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A016237.P9102062990405496107

namespace A016237

/-- `A002276(n+1)-∑[5^n]` -/
def P9102062990405496107.Spec : Prop :=
  ∀ n, P9102062990405496107.a n = A016237 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9102062990405496107.correct : P9102062990405496107.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016237] [A016237.P9102062990405496107.f1, A016237.P9102062990405496107.a, A016237.P9737765176583576882.a] [A002276, A002276.P5858072646950609456.a]

end A016237

/-! ## A016237.P11116355127368041664

`2*A016299(n)-∑[A016299(n)]`
-/

namespace A016237.P11116355127368041664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016299 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016299 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016237.P11116355127368041664

namespace A016237

/-- `2*A016299(n)-∑[A016299(n)]` -/
def P11116355127368041664.Spec : Prop :=
  ∀ n, P11116355127368041664.a n = A016237 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11116355127368041664.correct : P11116355127368041664.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016237] [A016237.P11116355127368041664.f1, A016237.P11116355127368041664.a, A016237.P9737765176583576882.a] [A016299, A016299.P5753995686852618426.a]

end A016237

/-! ## A016237.P81467935997668697

`2*A002275(n+1)-A003463(n+1)`
-/

namespace A016237.P81467935997668697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002275 (n + 1) - A003463 (n + 1)

end

end A016237.P81467935997668697

namespace A016237

/-- `2*A002275(n+1)-A003463(n+1)` -/
def P81467935997668697.Spec : Prop :=
  ∀ n, P81467935997668697.a n = A016237 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P81467935997668697.correct : P81467935997668697.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016237] [A016237.P81467935997668697.a, A016237.P9737765176583576882.a] [A002275, A002275.P11331712682657475845.a, A003463, A003463.P9179413395597355560.a]

end A016237

/-!
# A016238: Expansion of 1/((1-x)*(1-5*x)*(1-11*x)).

The programs for A016238, the canonical program `A016238.P9793363074613163596` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016238 has offset 0).

The definition of A016238 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+71x^2-55x^3))` (program `A016238.P9793363074613163596`, by `A016238.P9793363074613163596.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016238.P9793363074613163596

`ogf(1/(1-17x+71x^2-55x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016238

/-- `ogf(1/(1-17x+71x^2-55x^3))` -/
def P9793363074613163596.Spec : Prop :=
  ∀ n, P9793363074613163596.a n = A016238 n

theorem P9793363074613163596.correct : P9793363074613163596.Spec := by
  intro n
  simp only [A016238]

end A016238

/-! ## A016238.P10448808943130506088

`16*a(n-1)-55*a(n-2)+1` with `a(0)=1, a(1)=17`
-/

namespace A016238.P10448808943130506088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  16 * a (n - 1) - 55 * a (n - 2) + 1

end

end A016238.P10448808943130506088

namespace A016238

/-- `16*a(n-1)-55*a(n-2)+1` -/
def P10448808943130506088.Spec : Prop :=
  ∀ n, P10448808943130506088.a n = A016238 n

/-- Found by the tactic `generating_function`. -/
theorem P10448808943130506088.correct : P10448808943130506088.Spec := by
  sequence_tactic Tactics.generating_function [A016238] [A016238.P10448808943130506088.a, A016238.P9793363074613163596.a] [] {numerator := [1], denominator := [1, -17, 71, -55], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016238

/-! ## A016238.P9169827413389700215

`(2*11^(n+2)-5^(n+3)+3)/120`
-/

namespace A016238.P9169827413389700215
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 11 ^ (n + 2) : ℤ) - (5 ^ (n + 3) : ℤ) + 3 : ℚ) / 120

end

end A016238.P9169827413389700215

namespace A016238

/-- `(2*11^(n+2)-5^(n+3)+3)/120` -/
def P9169827413389700215.Spec : Prop :=
  ∀ n, P9169827413389700215.a n = (A016238 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9169827413389700215.correct : P9169827413389700215.Spec := by
  sequence_tactic Tactics.generating_function [A016238] [A016238.P9169827413389700215.a, A016238.P9793363074613163596.a] [] {numerator := [1], denominator := [1, -17, 71, -55], expansion := "canonical", features := ["zpow"]}

end A016238

/-! ## A016238.P16034339900701953630

`∑[5^n]+11*a(n-1)` with `a(0)=1`
-/

namespace A016238.P16034339900701953630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 11 * a (n - 1)

end

end A016238.P16034339900701953630

namespace A016238

/-- `∑[5^n]+11*a(n-1)` -/
def P16034339900701953630.Spec : Prop :=
  ∀ n, (P16034339900701953630.a n : ℤ) = A016238 n

/-- Found by the tactic `generating_function`. -/
theorem P16034339900701953630.correct : P16034339900701953630.Spec := by
  sequence_tactic Tactics.generating_function [A016238] [A016238.P16034339900701953630.f1, A016238.P16034339900701953630.a, A016238.P9793363074613163596.a] [] {numerator := [1], denominator := [1, -17, 71, -55], expansion := "canonical", seeds := 1, shifts := [1], features := ["sum"]}

end A016238

/-! ## A016238.P5689461475981060458

`∑[lcm(11, a(n-1))+5^n]` with `a(0)=1`
-/

namespace A016238.P5689461475981060458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.lcm 11 (f1 (n - 1)) + 5 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016238.P5689461475981060458

namespace A016238

/-- `∑[lcm(11, a(n-1))+5^n]` -/
def P5689461475981060458.Spec : Prop :=
  ∀ n, (P5689461475981060458.a n : ℤ) = A016238 n

end A016238

/-! ## A016238.P9841168853050763349

`∑[A016165(n)]`
-/

namespace A016238.P9841168853050763349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016165 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016238.P9841168853050763349

namespace A016238

/-- `∑[A016165(n)]` -/
def P9841168853050763349.Spec : Prop :=
  ∀ n, P9841168853050763349.a n = A016238 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9841168853050763349.correct : P9841168853050763349.Spec := by
  sequence_tactic Tactics.common_recurrence [A016238] [A016238.P9841168853050763349.f1, A016238.P9841168853050763349.a, A016238.P9793363074613163596.a] [A016165, A016165.P14071967689022528692.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 71, -55], common := [1, -17, 71, -55], part := [1, -16, 55], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -16, 55], [1], 0, 0, []]]}

end A016238

/-! ## A016238.P14070680258615059013

`∑[A139743(n+1)/6]`
-/

namespace A016238.P14070680258615059013
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139743 (n + 1) : ℚ) / 6

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016238.P14070680258615059013

namespace A016238

/-- `∑[A139743(n+1)/6]` -/
def P14070680258615059013.Spec : Prop :=
  ∀ n, P14070680258615059013.a n = (A016238 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14070680258615059013.correct : P14070680258615059013.Spec := by
  sequence_tactic Tactics.common_recurrence [A016238] [A016238.P14070680258615059013.f1, A016238.P14070680258615059013.a, A016238.P9793363074613163596.a] [A139743, A139743.P1515589058763244651.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 71, -55], common := [1, -17, 71, -55], part := [1, -16, 55], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016238

/-! ## A016238.P2325376727879255341

`2*A016301(n)-∑[A016301(n)]`
-/

namespace A016238.P2325376727879255341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016301 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016301 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016238.P2325376727879255341

namespace A016238

/-- `2*A016301(n)-∑[A016301(n)]` -/
def P2325376727879255341.Spec : Prop :=
  ∀ n, P2325376727879255341.a n = A016238 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2325376727879255341.correct : P2325376727879255341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016238] [A016238.P2325376727879255341.f1, A016238.P2325376727879255341.a, A016238.P9793363074613163596.a] [A016301, A016301.P8959792118844571756.a]

end A016238

/-! ## A016238.P2787947464378286803

`2*A016265(n)-A023946(n)`
-/

namespace A016238.P2787947464378286803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016265 n - A023946 n

end

end A016238.P2787947464378286803

namespace A016238

/-- `2*A016265(n)-A023946(n)` -/
def P2787947464378286803.Spec : Prop :=
  ∀ n, P2787947464378286803.a n = A016238 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2787947464378286803.correct : P2787947464378286803.Spec := by
  sequence_tactic Tactics.common_recurrence [A016238] [A016238.P2787947464378286803.a, A016238.P9793363074613163596.a] [A016265, A016265.P11619284277882755989.a, A023946, A023946.P9683557897104923027.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 71, -55], common := [1, -39, 576, -3954, 12381, -15015, 6050], part := [1, -39, 576, -3954, 12381, -15015, 6050], cofactor := [1, -22, 131, -110], base := 6, partial_sum := 0, terms := [[[1], [1, -22, 131, -110], [1, -17, 71, -55], 0, 0, []], [[1], [1, -27, 241, -765, 550], [1, -12, 11], 0, 0, []]]}

end A016238

/-!
# A016239: Expansion of 1/((1-x)*(1-5*x)*(1-12*x)).

The programs for A016239, the canonical program `A016239.P12542780581874675155` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016239 has offset 0).

The definition of A016239 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+77x^2-60x^3))` (program `A016239.P12542780581874675155`, by `A016239.P12542780581874675155.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016239.P12542780581874675155

`ogf(1/(1-18x+77x^2-60x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016239

/-- `ogf(1/(1-18x+77x^2-60x^3))` -/
def P12542780581874675155.Spec : Prop :=
  ∀ n, P12542780581874675155.a n = A016239 n

theorem P12542780581874675155.correct : P12542780581874675155.Spec := by
  intro n
  simp only [A016239]

end A016239

/-! ## A016239.P9742753630930197134

`1+17*a(n-1)-60*a(n-2)` with `a(0)=1, a(1)=18`
-/

namespace A016239.P9742753630930197134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  1 + (17 * a (n - 1) - 60 * a (n - 2))

end

end A016239.P9742753630930197134

namespace A016239

/-- `1+17*a(n-1)-60*a(n-2)` -/
def P9742753630930197134.Spec : Prop :=
  ∀ n, P9742753630930197134.a n = A016239 n

/-- Found by the tactic `generating_function`. -/
theorem P9742753630930197134.correct : P9742753630930197134.Spec := by
  sequence_tactic Tactics.generating_function [A016239] [A016239.P9742753630930197134.a, A016239.P12542780581874675155.a] [] {numerator := [1], denominator := [1, -18, 77, -60], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016239

/-! ## A016239.P13277007988256018354

`(4*12^(n+2)-11*5^(n+2)+7)/308`
-/

namespace A016239.P13277007988256018354
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * 12 ^ (n + 2) : ℤ) - (11 * 5 ^ (n + 2) : ℤ) + 7 : ℚ) / 308

end

end A016239.P13277007988256018354

namespace A016239

/-- `(4*12^(n+2)-11*5^(n+2)+7)/308` -/
def P13277007988256018354.Spec : Prop :=
  ∀ n, P13277007988256018354.a n = (A016239 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13277007988256018354.correct : P13277007988256018354.Spec := by
  sequence_tactic Tactics.generating_function [A016239] [A016239.P13277007988256018354.a, A016239.P12542780581874675155.a] [] {numerator := [1], denominator := [1, -18, 77, -60], expansion := "canonical", features := ["zpow"]}

end A016239

/-! ## A016239.P1333558086119986402

`∑[5^n+12*a(n-1)]` with `a(0)=1`
-/

namespace A016239.P1333558086119986402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  5 ^ n + 12 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016239.P1333558086119986402

namespace A016239

/-- `∑[5^n+12*a(n-1)]` -/
def P1333558086119986402.Spec : Prop :=
  ∀ n, (P1333558086119986402.a n : ℤ) = A016239 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1333558086119986402.correct : P1333558086119986402.Spec := by
  sequence_tactic Tactics.keepers_merged [A016239] [A016239.P1333558086119986402.f1, A016239.P1333558086119986402.a, A016239.P12542780581874675155.a] []

end A016239

/-! ## A016239.P3210889984532359196

`∑[A016166(n)]`
-/

namespace A016239.P3210889984532359196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016166 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016239.P3210889984532359196

namespace A016239

/-- `∑[A016166(n)]` -/
def P3210889984532359196.Spec : Prop :=
  ∀ n, P3210889984532359196.a n = A016239 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3210889984532359196.correct : P3210889984532359196.Spec := by
  sequence_tactic Tactics.common_recurrence [A016239] [A016239.P3210889984532359196.f1, A016239.P3210889984532359196.a, A016239.P12542780581874675155.a] [A016166, A016166.P17525688324471248549.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 77, -60], common := [1, -18, 77, -60], part := [1, -17, 60], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -17, 60], [1], 0, 0, []]]}

end A016239

/-! ## A016239.P13486764864151448477

`A104891(n)+xor(1, 12*a(n-1))` with `a(0)=1`
-/

namespace A016239.P13486764864151448477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A104891 n + Int.xor 1 (12 * a (n - 1))

end

end A016239.P13486764864151448477

namespace A016239

/-- `A104891(n)+xor(1, 12*a(n-1))` -/
def P13486764864151448477.Spec : Prop :=
  ∀ n, P13486764864151448477.a n = A016239 n

end A016239

/-! ## A016239.P11449563541309339225

`A003463(n+1)+3*4*a(n-1)` with `a(0)=1`
-/

namespace A016239.P11449563541309339225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003463 (n + 1) + 3 * (4 * a (n - 1))

end

end A016239.P11449563541309339225

namespace A016239

/-- `A003463(n+1)+3*4*a(n-1)` -/
def P11449563541309339225.Spec : Prop :=
  ∀ n, P11449563541309339225.a n = A016239 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11449563541309339225.correct : P11449563541309339225.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016239] [A016239.P11449563541309339225.a, A016239.P12542780581874675155.a] [A003463, A003463.P9179413395597355560.a]

end A016239

/-! ## A016239.P10960361816308006034

`2*A016302(n)-A021164(n)`
-/

namespace A016239.P10960361816308006034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016302 n - A021164 n

end

end A016239.P10960361816308006034

namespace A016239

/-- `2*A016302(n)-A021164(n)` -/
def P10960361816308006034.Spec : Prop :=
  ∀ n, P10960361816308006034.a n = A016239 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10960361816308006034.correct : P10960361816308006034.Spec := by
  sequence_tactic Tactics.common_recurrence [A016239] [A016239.P10960361816308006034.a, A016239.P12542780581874675155.a] [A016302, A016302.P9536460820128176053.a, A021164, A021164.P11643823099446317434.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 77, -60], common := [1, -37, 513, -3335, 10538, -14880, 7200], part := [1, -37, 513, -3335, 10538, -14880, 7200], cofactor := [1, -19, 94, -120], base := 6, partial_sum := 0, terms := [[[1], [1, -19, 94, -120], [1, -18, 77, -60], 0, 0, []], [[1], [1, -20, 113, -214, 120], [1, -17, 60], 0, 0, []]]}

end A016239

/-!
# A016240: Inverse of 2231st cyclotomic polynomial.

The programs for A016240, there is no canonical definition to state claims against.
-/

/-! ## A016240.P17822001924492991537

`ceil(65/∑[145-A223625(n+1)])`
-/

namespace A016240.P17822001924492991537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  145 - A223625 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈65 / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)⌉

end

end A016240.P17822001924492991537

/-! ## A016240.P9850260705050488263

`C(4, A326682(A151800(n)))`
-/

namespace A016240.P9850260705050488263
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 4 (A326682 (A151800 n).toNat).toNat

end

end A016240.P9850260705050488263

/-! ## A016240.P18445443191853497566

`∏[A000034(A326545(n))]%2`
-/

namespace A016240.P18445443191853497566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A326545 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∏ j ∈ Finset.range (n + 1), f1 j) 2

end

end A016240.P18445443191853497566

/-! ## A016240.P3827746652008156117

`C(4, A326680(A007918(n+1)))`
-/

namespace A016240.P3827746652008156117
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 4 (A326680 (A007918 (n + 1)).toNat).toNat

end

end A016240.P3827746652008156117

/-! ## A016240.P8014301255489209360

`C(2, A062708(A026802(n+4)))`
-/

namespace A016240.P8014301255489209360
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A062708 (A026802 (n + 4)).toNat).toNat

end

end A016240.P8014301255489209360

/-! ## A016240.P17544148961852768793

`A011631(C(6, A326682(n+3)))`
-/

namespace A016240.P17544148961852768793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011631 (Nat.choose 6 (A326682 (n + 3)).toNat)

end

end A016240.P17544148961852768793

/-! ## A016240.P12758161656638178192

`A069010(C(6, A326682(n+3)))`
-/

namespace A016240.P12758161656638178192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 (Nat.choose 6 (A326682 (n + 3)).toNat)

end

end A016240.P12758161656638178192

/-! ## A016240.P2199536770286793518

`A093997(C(6, A326682(n+3)))`
-/

namespace A016240.P2199536770286793518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093997 (Nat.choose 6 (A326682 (n + 3)).toNat)

end

end A016240.P2199536770286793518

/-! ## A016240.P13671589881793614012

`C(A130403(n), ∑[A294889(n+1)])`
-/

namespace A016240.P13671589881793614012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294889 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A130403 n).toNat (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016240.P13671589881793614012

/-! ## A016240.P7214351976770833732

`C(A054977(n), ∑[A137579(n+4)])`
-/

namespace A016240.P7214351976770833732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137579 (n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A054977 n).toNat (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016240.P7214351976770833732

/-!
# A016241: Expansion of 1/((1-x)*(1-6*x)*(1-7*x)).

The programs for A016241, the canonical program `A016241.P1272829318572700877` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016241 has offset 0).

The definition of A016241 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+55x^2-42x^3))` (program `A016241.P1272829318572700877`, by `A016241.P1272829318572700877.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016241.P1272829318572700877

`ogf(1/(1-14x+55x^2-42x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016241

/-- `ogf(1/(1-14x+55x^2-42x^3))` -/
def P1272829318572700877.Spec : Prop :=
  ∀ n, P1272829318572700877.a n = A016241 n

theorem P1272829318572700877.correct : P1272829318572700877.Spec := by
  intro n
  simp only [A016241]

end A016241

/-! ## A016241.P3520479057001008297

`13*a(n-1)-42*a(n-2)+1` with `a(0)=1, a(1)=14`
-/

namespace A016241.P3520479057001008297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14] fun n a =>
  13 * a (n - 1) - 42 * a (n - 2) + 1

end

end A016241.P3520479057001008297

namespace A016241

/-- `13*a(n-1)-42*a(n-2)+1` -/
def P3520479057001008297.Spec : Prop :=
  ∀ n, P3520479057001008297.a n = A016241 n

/-- Found by the tactic `generating_function`. -/
theorem P3520479057001008297.correct : P3520479057001008297.Spec := by
  sequence_tactic Tactics.generating_function [A016241] [A016241.P3520479057001008297.a, A016241.P1272829318572700877.a] [] {numerator := [1], denominator := [1, -14, 55, -42], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016241

/-! ## A016241.P11234064273498203395

`∑[7^(n+1)-6^(1+n)]`
-/

namespace A016241.P11234064273498203395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 ^ (n + 1) : ℤ) - (6 ^ (1 + n) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016241.P11234064273498203395

namespace A016241

/-- `∑[7^(n+1)-6^(1+n)]` -/
def P11234064273498203395.Spec : Prop :=
  ∀ n, P11234064273498203395.a n = A016241 n

/-- Found by the tactic `generating_function`. -/
theorem P11234064273498203395.correct : P11234064273498203395.Spec := by
  sequence_tactic Tactics.generating_function [A016241] [A016241.P11234064273498203395.f1, A016241.P11234064273498203395.a, A016241.P1272829318572700877.a] [] {numerator := [1], denominator := [1, -14, 55, -42], expansion := "canonical", features := ["zpow", "sum"]}

end A016241

/-! ## A016241.P11738433350370112347

`∑[6*a(n-1)]+7*a(n-1)` with `a(0)=1`
-/

namespace A016241.P11738433350370112347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  6 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 7 * a (n - 1)

end

end A016241.P11738433350370112347

namespace A016241

/-- `∑[6*a(n-1)]+7*a(n-1)` -/
def P11738433350370112347.Spec : Prop :=
  ∀ n, (P11738433350370112347.a n : ℤ) = A016241 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11738433350370112347.correct : P11738433350370112347.Spec := by
  sequence_tactic Tactics.keepers_merged [A016241] [A016241.P11738433350370112347.f1, A016241.P11738433350370112347.a, A016241.P1272829318572700877.a] []

end A016241

/-! ## A016241.P12051450950824083624

`∑[A155650(n+1)]-(n+1)`
-/

namespace A016241.P12051450950824083624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155650 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)

end

end A016241.P12051450950824083624

namespace A016241

/-- `∑[A155650(n+1)]-(n+1)` -/
def P12051450950824083624.Spec : Prop :=
  ∀ n, P12051450950824083624.a n = A016241 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12051450950824083624.correct : P12051450950824083624.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016241] [A016241.P12051450950824083624.f1, A016241.P12051450950824083624.a, A016241.P1272829318572700877.a] [A155650, A155650.P2684719601656214270.a]

end A016241

/-! ## A016241.P10895043196421132320

`A016169(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A016241.P10895043196421132320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016169 (n + 1) + a (n - 1)

end

end A016241.P10895043196421132320

namespace A016241

/-- `A016169(n+1)+a(n-1)` -/
def P10895043196421132320.Spec : Prop :=
  ∀ n, P10895043196421132320.a n = A016241 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10895043196421132320.correct : P10895043196421132320.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016241] [A016241.P10895043196421132320.a, A016241.P1272829318572700877.a] [A016169, A016169.P17767092086917867481.a]

end A016241

/-! ## A016241.P18286896126187411663

`2*A016230(n)-A016228(n)`
-/

namespace A016241.P18286896126187411663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016230 n - A016228 n

end

end A016241.P18286896126187411663

namespace A016241

/-- `2*A016230(n)-A016228(n)` -/
def P18286896126187411663.Spec : Prop :=
  ∀ n, P18286896126187411663.a n = A016241 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18286896126187411663.correct : P18286896126187411663.Spec := by
  sequence_tactic Tactics.common_recurrence [A016241] [A016241.P18286896126187411663.a, A016241.P1272829318572700877.a] [A016228, A016228.P16867048909392698774.a, A016230, A016230.P10172196558896794715.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 55, -42], common := [1, -26, 264, -1306, 3179, -3372, 1260], part := [1, -26, 264, -1306, 3179, -3372, 1260], cofactor := [1, -12, 41, -30], base := 6, partial_sum := 0, terms := [[[1], [1, -12, 41, -30], [1, -14, 55, -42], 0, 0, []], [[1], [1, -13, 47, -35], [1, -13, 48, -36], 0, 0, []]]}

end A016241

/-! ## A016241.P12078738291281067544

`A104896(n+1)-A105281(n+1)`
-/

namespace A016241.P12078738291281067544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104896 (n + 1) - A105281 (n + 1)

end

end A016241.P12078738291281067544

namespace A016241

/-- `A104896(n+1)-A105281(n+1)` -/
def P12078738291281067544.Spec : Prop :=
  ∀ n, P12078738291281067544.a n = A016241 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12078738291281067544.correct : P12078738291281067544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016241] [A016241.P12078738291281067544.a, A016241.P1272829318572700877.a] [A104896, A104896.P4766500431864048289.a, A105281, A105281.P13386314977486768696.a]

end A016241

/-! ## A016241.P16109312028005031687

`A023000(n+2)-A003464(n+2)`
-/

namespace A016241.P16109312028005031687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023000 (n + 2) - A003464 (n + 2)

end

end A016241.P16109312028005031687

namespace A016241

/-- `A023000(n+2)-A003464(n+2)` -/
def P16109312028005031687.Spec : Prop :=
  ∀ n, P16109312028005031687.a n = A016241 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16109312028005031687.correct : P16109312028005031687.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016241] [A016241.P16109312028005031687.a, A016241.P1272829318572700877.a] [A003464, A003464.P5796604965084250752.a, A023000, A023000.P211291010459174643.a]

end A016241

/-! ## A016241.P1503865697723355357

`A047852(n+2)-A047851(n+2)`
-/

namespace A016241.P1503865697723355357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047852 (n + 2) - A047851 (n + 2)

end

end A016241.P1503865697723355357

namespace A016241

/-- `A047852(n+2)-A047851(n+2)` -/
def P1503865697723355357.Spec : Prop :=
  ∀ n, P1503865697723355357.a n = A016241 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1503865697723355357.correct : P1503865697723355357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016241] [A016241.P1503865697723355357.a, A016241.P1272829318572700877.a] [A047851, A047851.P1255527301914215621.a, A047852, A047852.P11940963155217222415.a]

end A016241

/-! ## A016241.P12112866965411113253

`Δ[A014830(n+1)-A014829(n+1)]`
-/

namespace A016241.P12112866965411113253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014830 (n + 1) - A014829 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016241.P12112866965411113253

namespace A016241

/-- `Δ[A014830(n+1)-A014829(n+1)]` -/
def P12112866965411113253.Spec : Prop :=
  ∀ n, P12112866965411113253.a n = A016241 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12112866965411113253.correct : P12112866965411113253.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016241] [A016241.P12112866965411113253.f1, A016241.P12112866965411113253.a, A016241.P1272829318572700877.a] [A014829, A014829.P1638713831257350806.a, A014830, A014830.P14158286752139887081.a]

end A016241

/-! ## A016241.P14422721494553346690

`A016304(n)+A016304(n)-A021174(n)`
-/

namespace A016241.P14422721494553346690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016304 n + (A016304 n - A021174 n)

end

end A016241.P14422721494553346690

namespace A016241

/-- `A016304(n)+A016304(n)-A021174(n)` -/
def P14422721494553346690.Spec : Prop :=
  ∀ n, P14422721494553346690.a n = A016241 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14422721494553346690.correct : P14422721494553346690.Spec := by
  sequence_tactic Tactics.common_recurrence [A016241] [A016241.P14422721494553346690.a, A016241.P1272829318572700877.a] [A016304, A016304.P17050932384313392448.a, A021174, A021174.P6931284834891717298.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 55, -42], common := [1, -29, 333, -1903, 5546, -7476, 3528], part := [1, -29, 333, -1903, 5546, -7476, 3528], cofactor := [1, -15, 68, -84], base := 6, partial_sum := 0, terms := [[[1], [1, -15, 68, -84], [1, -14, 55, -42], 0, 0, []], [[1], [1, -16, 83, -152, 84], [1, -13, 42], 0, 0, []]]}

end A016241

/-! ## A016241.P17824329679606154620

`2*A016304(n)-A021174(n)`
-/

namespace A016241.P17824329679606154620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016304 n - A021174 n

end

end A016241.P17824329679606154620

namespace A016241

/-- `2*A016304(n)-A021174(n)` -/
def P17824329679606154620.Spec : Prop :=
  ∀ n, P17824329679606154620.a n = A016241 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17824329679606154620.correct : P17824329679606154620.Spec := by
  sequence_tactic Tactics.common_recurrence [A016241] [A016241.P17824329679606154620.a, A016241.P1272829318572700877.a] [A016304, A016304.P17050932384313392448.a, A021174, A021174.P6931284834891717298.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 55, -42], common := [1, -29, 333, -1903, 5546, -7476, 3528], part := [1, -29, 333, -1903, 5546, -7476, 3528], cofactor := [1, -15, 68, -84], base := 6, partial_sum := 0, terms := [[[1], [1, -15, 68, -84], [1, -14, 55, -42], 0, 0, []], [[1], [1, -16, 83, -152, 84], [1, -13, 42], 0, 0, []]]}

end A016241

/-! ## A016241.P10456947067816168863

`2*A016243(n)-A016249(n)`
-/

namespace A016241.P10456947067816168863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016243 n - A016249 n

end

end A016241.P10456947067816168863

namespace A016241

/-- `2*A016243(n)-A016249(n)` -/
def P10456947067816168863.Spec : Prop :=
  ∀ n, P10456947067816168863.a n = A016241 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10456947067816168863.correct : P10456947067816168863.Spec := by
  sequence_tactic Tactics.common_recurrence [A016241] [A016241.P10456947067816168863.a, A016241.P1272829318572700877.a] [A016243, A016243.P14256844032546154914.a, A016249, A016249.P15762865341126860661.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 55, -42], common := [1, -29, 327, -1783, 4712, -5244, 2016], part := [1, -29, 327, -1783, 4712, -5244, 2016], cofactor := [1, -15, 62, -48], base := 6, partial_sum := 0, terms := [[[1], [1, -15, 62, -48], [1, -14, 55, -42], 0, 0, []], [[1], [1, -16, 71, -56], [1, -13, 48, -36], 0, 0, []]]}

end A016241

/-!
# A016242: Inverse of 2233rd cyclotomic polynomial.

The programs for A016242, there is no canonical definition to state claims against.
-/

/-! ## A016242.P16836773848000166761

`A011642(n)+Δ[A002266(A034461(n+1)!)]`
-/

namespace A016242.P16836773848000166761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (Nat.factorial (A034461 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011642 n + (f1 (n + 1) - f1 n)

end

end A016242.P16836773848000166761

/-!
# A016243: Expansion of 1/((1-x)*(1-6*x)*(1-8*x)).

The programs for A016243, the canonical program `A016243.P14256844032546154914` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016243 has offset 0).

The definition of A016243 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+62x^2-48x^3))` (program `A016243.P14256844032546154914`, by `A016243.P14256844032546154914.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016243.P14256844032546154914

`ogf(1/(1-15x+62x^2-48x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016243

/-- `ogf(1/(1-15x+62x^2-48x^3))` -/
def P14256844032546154914.Spec : Prop :=
  ∀ n, P14256844032546154914.a n = A016243 n

theorem P14256844032546154914.correct : P14256844032546154914.Spec := by
  intro n
  simp only [A016243]

end A016243

/-! ## A016243.P9666076489332176834

`14*a(n-1)-48*a(n-2)+1` with `a(0)=1, a(1)=15`
-/

namespace A016243.P9666076489332176834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  14 * a (n - 1) - 48 * a (n - 2) + 1

end

end A016243.P9666076489332176834

namespace A016243

/-- `14*a(n-1)-48*a(n-2)+1` -/
def P9666076489332176834.Spec : Prop :=
  ∀ n, P9666076489332176834.a n = A016243 n

/-- Found by the tactic `generating_function`. -/
theorem P9666076489332176834.correct : P9666076489332176834.Spec := by
  sequence_tactic Tactics.generating_function [A016243] [A016243.P9666076489332176834.a, A016243.P14256844032546154914.a] [] {numerator := [1], denominator := [1, -15, 62, -48], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016243

/-! ## A016243.P11470974940122380467

`(20*8^(n+1)-21*6^(n+1)+1)/35`
-/

namespace A016243.P11470974940122380467
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((20 * 8 ^ (n + 1) : ℤ) - (21 * 6 ^ (n + 1) : ℤ) + 1 : ℚ) / 35

end

end A016243.P11470974940122380467

namespace A016243

/-- `(20*8^(n+1)-21*6^(n+1)+1)/35` -/
def P11470974940122380467.Spec : Prop :=
  ∀ n, P11470974940122380467.a n = (A016243 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11470974940122380467.correct : P11470974940122380467.Spec := by
  sequence_tactic Tactics.generating_function [A016243] [A016243.P11470974940122380467.a, A016243.P14256844032546154914.a] [] {numerator := [1], denominator := [1, -15, 62, -48], expansion := "canonical", features := ["zpow"]}

end A016243

/-! ## A016243.P9885464009436911177

`∑[6*a(n-1)+8^n]` with `a(0)=1`
-/

namespace A016243.P9885464009436911177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  6 * f1 (n - 1) + 8 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016243.P9885464009436911177

namespace A016243

/-- `∑[6*a(n-1)+8^n]` -/
def P9885464009436911177.Spec : Prop :=
  ∀ n, (P9885464009436911177.a n : ℤ) = A016243 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9885464009436911177.correct : P9885464009436911177.Spec := by
  sequence_tactic Tactics.keepers_merged [A016243] [A016243.P9885464009436911177.f1, A016243.P9885464009436911177.a, A016243.P14256844032546154914.a] []

end A016243

/-! ## A016243.P5476023981853424654

`∑[6*a(n-1)]+8*a(n-1)` with `a(0)=1`
-/

namespace A016243.P5476023981853424654
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  6 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 8 * a (n - 1)

end

end A016243.P5476023981853424654

namespace A016243

/-- `∑[6*a(n-1)]+8*a(n-1)` -/
def P5476023981853424654.Spec : Prop :=
  ∀ n, (P5476023981853424654.a n : ℤ) = A016243 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5476023981853424654.correct : P5476023981853424654.Spec := by
  sequence_tactic Tactics.keepers_merged [A016243] [A016243.P5476023981853424654.f1, A016243.P5476023981853424654.a, A016243.P14256844032546154914.a] []

end A016243

/-! ## A016243.P10182512614881549666

`∑[A016170(n)]`
-/

namespace A016243.P10182512614881549666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016170 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016243.P10182512614881549666

namespace A016243

/-- `∑[A016170(n)]` -/
def P10182512614881549666.Spec : Prop :=
  ∀ n, P10182512614881549666.a n = A016243 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10182512614881549666.correct : P10182512614881549666.Spec := by
  sequence_tactic Tactics.common_recurrence [A016243] [A016243.P10182512614881549666.f1, A016243.P10182512614881549666.a, A016243.P14256844032546154914.a] [A016170, A016170.P11222780645990716100.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 62, -48], common := [1, -15, 62, -48], part := [1, -14, 48], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -14, 48], [1], 0, 0, []]]}

end A016243

/-! ## A016243.P1480023889341176839

`∑[A081201(n+1)]`
-/

namespace A016243.P1480023889341176839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081201 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016243.P1480023889341176839

namespace A016243

/-- `∑[A081201(n+1)]` -/
def P1480023889341176839.Spec : Prop :=
  ∀ n, P1480023889341176839.a n = A016243 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1480023889341176839.correct : P1480023889341176839.Spec := by
  sequence_tactic Tactics.common_recurrence [A016243] [A016243.P1480023889341176839.f1, A016243.P1480023889341176839.a, A016243.P14256844032546154914.a] [A081201, A081201.P12638881587723355303.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 62, -48], common := [1, -15, 62, -48], part := [1, -14, 48], cofactor := [1], base := 3, partial_sum := 1, terms := [[[0, 0], [1, -14, 48], [1], 1, 0, [2, 1, 2]]]}

end A016243

/-! ## A016243.P7844426815677837531

`A081034(n)+a(n-2)` with `a(0)=1, a(1)=15`
-/

namespace A016243.P7844426815677837531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  A081034 n + a (n - 2)

end

end A016243.P7844426815677837531

namespace A016243

/-- `A081034(n)+a(n-2)` -/
def P7844426815677837531.Spec : Prop :=
  ∀ n, P7844426815677837531.a n = A016243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7844426815677837531.correct : P7844426815677837531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016243] [A016243.P7844426815677837531.a, A016243.P14256844032546154914.a] [A081034, A081034.P1348687061005894254.a]

end A016243

/-! ## A016243.P10420893288755440658

`A358598(n+1)-A358504(n+1)`
-/

namespace A016243.P10420893288755440658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358598 (n + 1) - A358504 (n + 1)

end

end A016243.P10420893288755440658

namespace A016243

/-- `A358598(n+1)-A358504(n+1)` -/
def P10420893288755440658.Spec : Prop :=
  ∀ n, P10420893288755440658.a n = A016243 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10420893288755440658.correct : P10420893288755440658.Spec := by
  sequence_tactic Tactics.common_recurrence [A016243] [A016243.P10420893288755440658.a, A016243.P14256844032546154914.a] [A358504, A358504.P13646292911037237136.a, A358598, A358598.P12260175206078806568.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 62, -48], common := [1, -24, 217, -918, 1852, -1704, 576], part := [1, -24, 217, -918, 1852, -1704, 576], cofactor := [1, -9, 20, -12], base := 6, partial_sum := 0, terms := [[[0, 0, 0], [1, -9, 20, -12], [1, -15, 62, -48], 1, 0, [3, 1, 2, 3]], [[1, -5], [1, -11, 26, -16], [1, -13, 48, -36], 1, 0, []]]}

end A016243

/-! ## A016243.P18072942216726380303

`2*A016305(n)-∑[A016305(n)]`
-/

namespace A016243.P18072942216726380303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016305 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016305 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016243.P18072942216726380303

namespace A016243

/-- `2*A016305(n)-∑[A016305(n)]` -/
def P18072942216726380303.Spec : Prop :=
  ∀ n, P18072942216726380303.a n = A016243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18072942216726380303.correct : P18072942216726380303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016243] [A016243.P18072942216726380303.f1, A016243.P18072942216726380303.a, A016243.P14256844032546154914.a] [A016305, A016305.P3694826121651103929.a]

end A016243

/-!
# A016244: Expansion of 1/((1-x)*(1-6*x)*(1-9*x)).

The programs for A016244, the canonical program `A016244.P1915842618435308891` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016244 has offset 0).

The definition of A016244 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+69x^2-54x^3))` (program `A016244.P1915842618435308891`, by `A016244.P1915842618435308891.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016244.P1915842618435308891

`ogf(1/(1-16x+69x^2-54x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016244

/-- `ogf(1/(1-16x+69x^2-54x^3))` -/
def P1915842618435308891.Spec : Prop :=
  ∀ n, P1915842618435308891.a n = A016244 n

theorem P1915842618435308891.correct : P1915842618435308891.Spec := by
  intro n
  simp only [A016244]

end A016244

/-! ## A016244.P4363096758144622374

`15*a(n-1)-54*a(n-2)+1` with `a(0)=1, a(1)=16`
-/

namespace A016244.P4363096758144622374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n a =>
  15 * a (n - 1) - 54 * a (n - 2) + 1

end

end A016244.P4363096758144622374

namespace A016244

/-- `15*a(n-1)-54*a(n-2)+1` -/
def P4363096758144622374.Spec : Prop :=
  ∀ n, P4363096758144622374.a n = A016244 n

/-- Found by the tactic `generating_function`. -/
theorem P4363096758144622374.correct : P4363096758144622374.Spec := by
  sequence_tactic Tactics.generating_function [A016244] [A016244.P4363096758144622374.a, A016244.P1915842618435308891.a] [] {numerator := [1], denominator := [1, -16, 69, -54], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016244

/-! ## A016244.P4949982345722067295

`(1-96*6^n+135*9^n)/40`
-/

namespace A016244.P4949982345722067295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - (96 * 6 ^ n : ℤ) + (135 * 9 ^ n : ℤ) : ℚ) / 40

end

end A016244.P4949982345722067295

namespace A016244

/-- `(1-96*6^n+135*9^n)/40` -/
def P4949982345722067295.Spec : Prop :=
  ∀ n, P4949982345722067295.a n = (A016244 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4949982345722067295.correct : P4949982345722067295.Spec := by
  sequence_tactic Tactics.generating_function [A016244] [A016244.P4949982345722067295.a, A016244.P1915842618435308891.a] [] {numerator := [1], denominator := [1, -16, 69, -54], expansion := "canonical", features := []}

end A016244

/-! ## A016244.P4066843944843861295

`∑[A016172(n)]`
-/

namespace A016244.P4066843944843861295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016172 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016244.P4066843944843861295

namespace A016244

/-- `∑[A016172(n)]` -/
def P4066843944843861295.Spec : Prop :=
  ∀ n, P4066843944843861295.a n = A016244 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4066843944843861295.correct : P4066843944843861295.Spec := by
  sequence_tactic Tactics.common_recurrence [A016244] [A016244.P4066843944843861295.f1, A016244.P4066843944843861295.a, A016244.P1915842618435308891.a] [A016172, A016172.P14813332640488099588.a] {expansion := "canonical", numerator := [1], denominator := [1, -16, 69, -54], common := [1, -16, 69, -54], part := [1, -15, 54], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -15, 54], [1], 0, 0, []]]}

end A016244

/-! ## A016244.P15196200169068197220

`∑[∑[A027649(n)]*3^n]`
-/

namespace A016244.P15196200169068197220
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027649 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * (3 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016244.P15196200169068197220

namespace A016244

/-- `∑[∑[A027649(n)]*3^n]` -/
def P15196200169068197220.Spec : Prop :=
  ∀ n, P15196200169068197220.a n = A016244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15196200169068197220.correct : P15196200169068197220.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016244] [A016244.P15196200169068197220.f2, A016244.P15196200169068197220.f1, A016244.P15196200169068197220.a, A016244.P1915842618435308891.a] [A027649, A027649.P2434933350896167885.a]

end A016244

/-! ## A016244.P10056173431672794063

`∑[3^n*A001047(n+1)]`
-/

namespace A016244.P10056173431672794063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A001047 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016244.P10056173431672794063

namespace A016244

/-- `∑[3^n*A001047(n+1)]` -/
def P10056173431672794063.Spec : Prop :=
  ∀ n, P10056173431672794063.a n = A016244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10056173431672794063.correct : P10056173431672794063.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016244] [A016244.P10056173431672794063.f1, A016244.P10056173431672794063.a, A016244.P1915842618435308891.a] [A001047, A001047.P13659031121335709313.a]

end A016244

/-! ## A016244.P6908841448170367909

`∑[A001019(n)]+6*a(n-1)` with `a(0)=1`
-/

namespace A016244.P6908841448170367909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001019 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6 * a (n - 1)

end

end A016244.P6908841448170367909

namespace A016244

/-- `∑[A001019(n)]+6*a(n-1)` -/
def P6908841448170367909.Spec : Prop :=
  ∀ n, P6908841448170367909.a n = A016244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6908841448170367909.correct : P6908841448170367909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016244] [A016244.P6908841448170367909.f1, A016244.P6908841448170367909.a, A016244.P1915842618435308891.a] [A001019, A001019.P4632907595368420400.a]

end A016244

/-! ## A016244.P14954472558012523781

`A016306(n)+A016306(n)-∑[A016306(n)]`
-/

namespace A016244.P14954472558012523781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016306 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016306 n + (A016306 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016244.P14954472558012523781

namespace A016244

/-- `A016306(n)+A016306(n)-∑[A016306(n)]` -/
def P14954472558012523781.Spec : Prop :=
  ∀ n, P14954472558012523781.a n = A016244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14954472558012523781.correct : P14954472558012523781.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016244] [A016244.P14954472558012523781.f1, A016244.P14954472558012523781.a, A016244.P1915842618435308891.a] [A016306, A016306.P14595320327137861710.a]

end A016244

/-! ## A016244.P17879090704206967573

`2*A016306(n)-∑[A016306(n)]`
-/

namespace A016244.P17879090704206967573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016306 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016306 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016244.P17879090704206967573

namespace A016244

/-- `2*A016306(n)-∑[A016306(n)]` -/
def P17879090704206967573.Spec : Prop :=
  ∀ n, P17879090704206967573.a n = A016244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17879090704206967573.correct : P17879090704206967573.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016244] [A016244.P17879090704206967573.f1, A016244.P17879090704206967573.a, A016244.P1915842618435308891.a] [A016306, A016306.P14595320327137861710.a]

end A016244

/-!
# A016245: Inverse of 2236th cyclotomic polynomial.

The programs for A016245, there is no canonical definition to state claims against.
-/

/-! ## A016245.P16607847703901037951

`A015918(A336420(1+n-a(n-1)))*A015933(n)` with `a(0)=1`
-/

namespace A016245.P16607847703901037951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A015918 (A336420 (1 + ((n : ℤ) - a (n - 1))).toNat).toNat * A015933 n

end

end A016245.P16607847703901037951

/-! ## A016245.P2964587505495120177

`A015918(A336420(1+n))*A015933(n)`
-/

namespace A016245.P2964587505495120177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015918 (A336420 (1 + n)).toNat * A015933 n

end

end A016245.P2964587505495120177

/-!
# A016246: Expansion of 1/((1-x)(1-6x)(1-10x)).

The programs for A016246, the canonical program `A016246.P4974874172932313506` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016246 has offset 0).

The definition of A016246 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+76x^2-60x^3))` (program `A016246.P4974874172932313506`, by `A016246.P4974874172932313506.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016246.P4974874172932313506

`ogf(1/(1-17x+76x^2-60x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016246

/-- `ogf(1/(1-17x+76x^2-60x^3))` -/
def P4974874172932313506.Spec : Prop :=
  ∀ n, P4974874172932313506.a n = A016246 n

theorem P4974874172932313506.correct : P4974874172932313506.Spec := by
  intro n
  simp only [A016246]

end A016246

/-! ## A016246.P17229271922072497228

`16*a(n-1)-60*a(n-2)+1` with `a(0)=1, a(1)=17`
-/

namespace A016246.P17229271922072497228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  16 * a (n - 1) - 60 * a (n - 2) + 1

end

end A016246.P17229271922072497228

namespace A016246

/-- `16*a(n-1)-60*a(n-2)+1` -/
def P17229271922072497228.Spec : Prop :=
  ∀ n, P17229271922072497228.a n = A016246 n

/-- Found by the tactic `generating_function`. -/
theorem P17229271922072497228.correct : P17229271922072497228.Spec := by
  sequence_tactic Tactics.generating_function [A016246] [A016246.P17229271922072497228.a, A016246.P4974874172932313506.a] [] {numerator := [1], denominator := [1, -17, 76, -60], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016246

/-! ## A016246.P1059502192845663304

`(5*10^(n+2)-9*6^(n+2)+4)/180`
-/

namespace A016246.P1059502192845663304
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 10 ^ (n + 2) : ℤ) - (9 * 6 ^ (n + 2) : ℤ) + 4 : ℚ) / 180

end

end A016246.P1059502192845663304

namespace A016246

/-- `(5*10^(n+2)-9*6^(n+2)+4)/180` -/
def P1059502192845663304.Spec : Prop :=
  ∀ n, P1059502192845663304.a n = (A016246 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1059502192845663304.correct : P1059502192845663304.Spec := by
  sequence_tactic Tactics.generating_function [A016246] [A016246.P1059502192845663304.a, A016246.P4974874172932313506.a] [] {numerator := [1], denominator := [1, -17, 76, -60], expansion := "canonical", features := ["zpow"]}

end A016246

/-! ## A016246.P18435448553482989961

`∑[6^n+10*a(n-1)]` with `a(0)=1`
-/

namespace A016246.P18435448553482989961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  6 ^ n + 10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016246.P18435448553482989961

namespace A016246

/-- `∑[6^n+10*a(n-1)]` -/
def P18435448553482989961.Spec : Prop :=
  ∀ n, (P18435448553482989961.a n : ℤ) = A016246 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18435448553482989961.correct : P18435448553482989961.Spec := by
  sequence_tactic Tactics.keepers_merged [A016246] [A016246.P18435448553482989961.f1, A016246.P18435448553482989961.a, A016246.P4974874172932313506.a] []

end A016246

/-! ## A016246.P13827953019466026282

`∑[A016173(n)]`
-/

namespace A016246.P13827953019466026282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016173 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016246.P13827953019466026282

namespace A016246

/-- `∑[A016173(n)]` -/
def P13827953019466026282.Spec : Prop :=
  ∀ n, P13827953019466026282.a n = A016246 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13827953019466026282.correct : P13827953019466026282.Spec := by
  sequence_tactic Tactics.common_recurrence [A016246] [A016246.P13827953019466026282.f1, A016246.P13827953019466026282.a, A016246.P4974874172932313506.a] [A016173, A016173.P1244955734400659625.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 76, -60], common := [1, -17, 76, -60], part := [1, -16, 60], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -16, 60], [1], 0, 0, []]]}

end A016246

/-! ## A016246.P5209282387877516682

`A000042(n+1)+6*a(n-1)` with `a(0)=1`
-/

namespace A016246.P5209282387877516682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000042 (n + 1) + 6 * a (n - 1)

end

end A016246.P5209282387877516682

namespace A016246

/-- `A000042(n+1)+6*a(n-1)` -/
def P5209282387877516682.Spec : Prop :=
  ∀ n, P5209282387877516682.a n = A016246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5209282387877516682.correct : P5209282387877516682.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016246] [A016246.P5209282387877516682.a, A016246.P4974874172932313506.a] [A000042, A000042.P15089885815703470759.a]

end A016246

/-! ## A016246.P7063324248622797795

`A002275(n+1)+6*a(n-1)` with `a(0)=1`
-/

namespace A016246.P7063324248622797795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002275 (n + 1) + 6 * a (n - 1)

end

end A016246.P7063324248622797795

namespace A016246

/-- `A002275(n+1)+6*a(n-1)` -/
def P7063324248622797795.Spec : Prop :=
  ∀ n, P7063324248622797795.a n = A016246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7063324248622797795.correct : P7063324248622797795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016246] [A016246.P7063324248622797795.a, A016246.P4974874172932313506.a] [A002275, A002275.P11331712682657475845.a]

end A016246

/-! ## A016246.P1377694455356574411

`A003464(n+1)+10*a(n-1)` with `a(0)=1`
-/

namespace A016246.P1377694455356574411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003464 (n + 1) + 10 * a (n - 1)

end

end A016246.P1377694455356574411

namespace A016246

/-- `A003464(n+1)+10*a(n-1)` -/
def P1377694455356574411.Spec : Prop :=
  ∀ n, P1377694455356574411.a n = A016246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1377694455356574411.correct : P1377694455356574411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016246] [A016246.P1377694455356574411.a, A016246.P4974874172932313506.a] [A003464, A003464.P5796604965084250752.a]

end A016246

/-! ## A016246.P10976999370054224794

`∑[A000079(n)*A005059(n+1)]`
-/

namespace A016246.P10976999370054224794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A005059 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016246.P10976999370054224794

namespace A016246

/-- `∑[A000079(n)*A005059(n+1)]` -/
def P10976999370054224794.Spec : Prop :=
  ∀ n, P10976999370054224794.a n = A016246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10976999370054224794.correct : P10976999370054224794.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016246] [A016246.P10976999370054224794.f1, A016246.P10976999370054224794.a, A016246.P4974874172932313506.a] [A000079, A000079.P10855139691139572931.a, A005059, A005059.P6285211703840618083.a]

end A016246

/-! ## A016246.P17001297130930230557

`2*A016307(n)-∑[A016307(n)]`
-/

namespace A016246.P17001297130930230557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016307 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016307 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016246.P17001297130930230557

namespace A016246

/-- `2*A016307(n)-∑[A016307(n)]` -/
def P17001297130930230557.Spec : Prop :=
  ∀ n, P17001297130930230557.a n = A016246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17001297130930230557.correct : P17001297130930230557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016246] [A016246.P17001297130930230557.f1, A016246.P17001297130930230557.a, A016246.P4974874172932313506.a] [A016307, A016307.P596109282486972894.a]

end A016246

/-! ## A016246.P17491584493588667326

`∑[A005059(n+1)*A011782(n+1)]`
-/

namespace A016246.P17491584493588667326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005059 (n + 1) * A011782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016246.P17491584493588667326

namespace A016246

/-- `∑[A005059(n+1)*A011782(n+1)]` -/
def P17491584493588667326.Spec : Prop :=
  ∀ n, P17491584493588667326.a n = A016246 n

end A016246

/-!
# A016247: Expansion of 1/((1-x) * (1-6*x) * (1-11*x)).

The programs for A016247, the canonical program `A016247.P14504920159297350853` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016247 has offset 0).

The definition of A016247 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+83x^2-66x^3))` (program `A016247.P14504920159297350853`, by `A016247.P14504920159297350853.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016247.P14504920159297350853

`ogf(1/(1-18x+83x^2-66x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016247

/-- `ogf(1/(1-18x+83x^2-66x^3))` -/
def P14504920159297350853.Spec : Prop :=
  ∀ n, P14504920159297350853.a n = A016247 n

theorem P14504920159297350853.correct : P14504920159297350853.Spec := by
  intro n
  simp only [A016247]

end A016247

/-! ## A016247.P10910879909538172826

`17*a(n-1)-66*a(n-2)+1` with `a(0)=1, a(1)=18`
-/

namespace A016247.P10910879909538172826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  17 * a (n - 1) - 66 * a (n - 2) + 1

end

end A016247.P10910879909538172826

namespace A016247

/-- `17*a(n-1)-66*a(n-2)+1` -/
def P10910879909538172826.Spec : Prop :=
  ∀ n, P10910879909538172826.a n = A016247 n

/-- Found by the tactic `generating_function`. -/
theorem P10910879909538172826.correct : P10910879909538172826.Spec := by
  sequence_tactic Tactics.generating_function [A016247] [A016247.P10910879909538172826.a, A016247.P14504920159297350853.a] [] {numerator := [1], denominator := [1, -18, 83, -66], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016247

/-! ## A016247.P8964364868464623345

`(11^(n+2)-2*6^(n+2)+1)/50`
-/

namespace A016247.P8964364868464623345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 2) : ℤ) - (2 * 6 ^ (n + 2) : ℤ) + 1 : ℚ) / 50

end

end A016247.P8964364868464623345

namespace A016247

/-- `(11^(n+2)-2*6^(n+2)+1)/50` -/
def P8964364868464623345.Spec : Prop :=
  ∀ n, P8964364868464623345.a n = (A016247 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8964364868464623345.correct : P8964364868464623345.Spec := by
  sequence_tactic Tactics.generating_function [A016247] [A016247.P8964364868464623345.a, A016247.P14504920159297350853.a] [] {numerator := [1], denominator := [1, -18, 83, -66], expansion := "canonical", features := ["zpow"]}

end A016247

/-! ## A016247.P8155579792724601901

`∑[6^n+11*a(n-1)]` with `a(0)=1`
-/

namespace A016247.P8155579792724601901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  6 ^ n + 11 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016247.P8155579792724601901

namespace A016247

/-- `∑[6^n+11*a(n-1)]` -/
def P8155579792724601901.Spec : Prop :=
  ∀ n, (P8155579792724601901.a n : ℤ) = A016247 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8155579792724601901.correct : P8155579792724601901.Spec := by
  sequence_tactic Tactics.keepers_merged [A016247] [A016247.P8155579792724601901.f1, A016247.P8155579792724601901.a, A016247.P14504920159297350853.a] []

end A016247

/-! ## A016247.P4129285807347715254

`a(n-1)+(11^(n+1)-6^(n+1))/5` with `a(0)=1`
-/

namespace A016247.P4129285807347715254
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ((11 ^ (n + 1) : ℤ) - (6 ^ (n + 1) : ℤ) : ℚ) / 5

end

end A016247.P4129285807347715254

namespace A016247

/-- `a(n-1)+(11^(n+1)-6^(n+1))/5` -/
def P4129285807347715254.Spec : Prop :=
  ∀ n, P4129285807347715254.a n = (A016247 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4129285807347715254.correct : P4129285807347715254.Spec := by
  sequence_tactic Tactics.generating_function [A016247] [A016247.P4129285807347715254.a, A016247.P14504920159297350853.a] [] {numerator := [1], denominator := [1, -18, 83, -66], expansion := "canonical", seeds := 1, shifts := [1], features := ["zpow"]}

end A016247

/-! ## A016247.P15165904092836888824

`∑[A016174(n)]`
-/

namespace A016247.P15165904092836888824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016174 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016247.P15165904092836888824

namespace A016247

/-- `∑[A016174(n)]` -/
def P15165904092836888824.Spec : Prop :=
  ∀ n, P15165904092836888824.a n = A016247 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15165904092836888824.correct : P15165904092836888824.Spec := by
  sequence_tactic Tactics.common_recurrence [A016247] [A016247.P15165904092836888824.f1, A016247.P15165904092836888824.a, A016247.P14504920159297350853.a] [A016174, A016174.P8551957192791878564.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 83, -66], common := [1, -18, 83, -66], part := [1, -17, 66], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -17, 66], [1], 0, 0, []]]}

end A016247

/-! ## A016247.P13829099101147133950

`2*A016308(n)-A021204(n)`
-/

namespace A016247.P13829099101147133950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016308 n - A021204 n

end

end A016247.P13829099101147133950

namespace A016247

/-- `2*A016308(n)-A021204(n)` -/
def P13829099101147133950.Spec : Prop :=
  ∀ n, P13829099101147133950.a n = A016247 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13829099101147133950.correct : P13829099101147133950.Spec := by
  sequence_tactic Tactics.common_recurrence [A016247] [A016247.P13829099101147133950.a, A016247.P14504920159297350853.a] [A016308, A016308.P3432297855425964955.a, A021204, A021204.P9941965411782220331.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 83, -66], common := [1, -37, 525, -3575, 11930, -17556, 8712], part := [1, -37, 525, -3575, 11930, -17556, 8712], cofactor := [1, -19, 100, -132], base := 6, partial_sum := 0, terms := [[[1], [1, -19, 100, -132], [1, -18, 83, -66], 0, 0, []], [[1], [1, -20, 119, -232, 132], [1, -17, 66], 0, 0, []]]}

end A016247

/-! ## A016247.P13484551014261753347

`Δ[a(n-1)+∑[A155654(n)-1]/5]` with `a(0)=1`
-/

namespace A016247.P13484551014261753347
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155654 n - 1

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016247.P13484551014261753347

namespace A016247

/-- `Δ[a(n-1)+∑[A155654(n)-1]/5]` -/
def P13484551014261753347.Spec : Prop :=
  ∀ n, P13484551014261753347.a n = (A016247 n : ℚ)

end A016247

/-! ## A016247.P11851475561039462468

`A166973(∑[n+2]+4)`
-/

namespace A016247.P11851475561039462468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166973 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A016247.P11851475561039462468

namespace A016247

/-- `A166973(∑[n+2]+4)` -/
def P11851475561039462468.Spec : Prop :=
  ∀ n, P11851475561039462468.a n = A016247 n

end A016247

/-!
# A016248: Expansion of 1/((1-x)(1-6x)(1-12x)).

The programs for A016248, the canonical program `A016248.P4987251925647051632` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016248 has offset 0).

The definition of A016248 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+90x^2-72x^3))` (program `A016248.P4987251925647051632`, by `A016248.P4987251925647051632.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016248.P4987251925647051632

`ogf(1/(1-19x+90x^2-72x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016248

/-- `ogf(1/(1-19x+90x^2-72x^3))` -/
def P4987251925647051632.Spec : Prop :=
  ∀ n, P4987251925647051632.a n = A016248 n

theorem P4987251925647051632.correct : P4987251925647051632.Spec := by
  intro n
  simp only [A016248]

end A016248

/-! ## A016248.P8149568517718324575

`18*a(n-1)-72*a(n-2)+1` with `a(0)=1, a(1)=19`
-/

namespace A016248.P8149568517718324575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  18 * a (n - 1) - 72 * a (n - 2) + 1

end

end A016248.P8149568517718324575

namespace A016248

/-- `18*a(n-1)-72*a(n-2)+1` -/
def P8149568517718324575.Spec : Prop :=
  ∀ n, P8149568517718324575.a n = A016248 n

/-- Found by the tactic `generating_function`. -/
theorem P8149568517718324575.correct : P8149568517718324575.Spec := by
  sequence_tactic Tactics.generating_function [A016248] [A016248.P8149568517718324575.a, A016248.P4987251925647051632.a] [] {numerator := [1], denominator := [1, -19, 90, -72], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016248

/-! ## A016248.P8424555054529984671

`(5*12^(n+2)-11*6^(n+2)+6)/330`
-/

namespace A016248.P8424555054529984671
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 12 ^ (n + 2) : ℤ) - (11 * 6 ^ (n + 2) : ℤ) + 6 : ℚ) / 330

end

end A016248.P8424555054529984671

namespace A016248

/-- `(5*12^(n+2)-11*6^(n+2)+6)/330` -/
def P8424555054529984671.Spec : Prop :=
  ∀ n, P8424555054529984671.a n = (A016248 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8424555054529984671.correct : P8424555054529984671.Spec := by
  sequence_tactic Tactics.generating_function [A016248] [A016248.P8424555054529984671.a, A016248.P4987251925647051632.a] [] {numerator := [1], denominator := [1, -19, 90, -72], expansion := "canonical", features := ["zpow"]}

end A016248

/-! ## A016248.P993887849670571135

`∑[12*a(n-1)+6^n]` with `a(0)=1`
-/

namespace A016248.P993887849670571135
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  12 * f1 (n - 1) + 6 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016248.P993887849670571135

namespace A016248

/-- `∑[12*a(n-1)+6^n]` -/
def P993887849670571135.Spec : Prop :=
  ∀ n, (P993887849670571135.a n : ℤ) = A016248 n

/-- Found by the tactic `keepers_merged`. -/
theorem P993887849670571135.correct : P993887849670571135.Spec := by
  sequence_tactic Tactics.keepers_merged [A016248] [A016248.P993887849670571135.f1, A016248.P993887849670571135.a, A016248.P4987251925647051632.a] []

end A016248

/-! ## A016248.P8434733823221617478

`∑[A016175(n)]`
-/

namespace A016248.P8434733823221617478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016175 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016248.P8434733823221617478

namespace A016248

/-- `∑[A016175(n)]` -/
def P8434733823221617478.Spec : Prop :=
  ∀ n, P8434733823221617478.a n = A016248 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8434733823221617478.correct : P8434733823221617478.Spec := by
  sequence_tactic Tactics.common_recurrence [A016248] [A016248.P8434733823221617478.f1, A016248.P8434733823221617478.a, A016248.P4987251925647051632.a] [A016175, A016175.P6061377898141435613.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 90, -72], common := [1, -19, 90, -72], part := [1, -18, 72], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -18, 72], [1], 0, 0, []]]}

end A016248

/-! ## A016248.P15006796443489155139

`∑[A016137(n)*2^n]`
-/

namespace A016248.P15006796443489155139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016137 n * (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016248.P15006796443489155139

namespace A016248

/-- `∑[A016137(n)*2^n]` -/
def P15006796443489155139.Spec : Prop :=
  ∀ n, P15006796443489155139.a n = A016248 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15006796443489155139.correct : P15006796443489155139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016248] [A016248.P15006796443489155139.f1, A016248.P15006796443489155139.a, A016248.P4987251925647051632.a] [A016137, A016137.P7110789781281524155.a]

end A016248

/-! ## A016248.P4655101401880668799

`∑[3^n*A171476(n)]`
-/

namespace A016248.P4655101401880668799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A171476 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016248.P4655101401880668799

namespace A016248

/-- `∑[3^n*A171476(n)]` -/
def P4655101401880668799.Spec : Prop :=
  ∀ n, P4655101401880668799.a n = A016248 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4655101401880668799.correct : P4655101401880668799.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016248] [A016248.P4655101401880668799.f1, A016248.P4655101401880668799.a, A016248.P4987251925647051632.a] [A171476, A171476.P12288369302507439789.a]

end A016248

/-! ## A016248.P16639856443036562680

`∑[6^n*∑[A000079(n)]]`
-/

namespace A016248.P16639856443036562680
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016248.P16639856443036562680

namespace A016248

/-- `∑[6^n*∑[A000079(n)]]` -/
def P16639856443036562680.Spec : Prop :=
  ∀ n, P16639856443036562680.a n = A016248 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16639856443036562680.correct : P16639856443036562680.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016248] [A016248.P16639856443036562680.f2, A016248.P16639856443036562680.f1, A016248.P16639856443036562680.a, A016248.P4987251925647051632.a] [A000079, A000079.P10855139691139572931.a]

end A016248

/-! ## A016248.P2714904421035255291

`∑[A000079(n)*A016137(n)]`
-/

namespace A016248.P2714904421035255291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A016137 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016248.P2714904421035255291

namespace A016248

/-- `∑[A000079(n)*A016137(n)]` -/
def P2714904421035255291.Spec : Prop :=
  ∀ n, P2714904421035255291.a n = A016248 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2714904421035255291.correct : P2714904421035255291.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016248] [A016248.P2714904421035255291.f1, A016248.P2714904421035255291.a, A016248.P4987251925647051632.a] [A000079, A000079.P10855139691139572931.a, A016137, A016137.P7110789781281524155.a]

end A016248

/-! ## A016248.P8872690123793362867

`2*A016309(n)-∑[A016309(n)]`
-/

namespace A016248.P8872690123793362867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016309 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016309 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016248.P8872690123793362867

namespace A016248

/-- `2*A016309(n)-∑[A016309(n)]` -/
def P8872690123793362867.Spec : Prop :=
  ∀ n, P8872690123793362867.a n = A016248 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8872690123793362867.correct : P8872690123793362867.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016248] [A016248.P8872690123793362867.f1, A016248.P8872690123793362867.a, A016248.P4987251925647051632.a] [A016309, A016309.P2741069688019761080.a]

end A016248

/-!
# A016249: Expansion of 1/((1-x)*(1-7*x)*(1-8*x)).

The programs for A016249, the canonical program `A016249.P15762865341126860661` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016249 has offset 0).

The definition of A016249 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+71x^2-56x^3))` (program `A016249.P15762865341126860661`, by `A016249.P15762865341126860661.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016249.P15762865341126860661

`ogf(1/(1-16x+71x^2-56x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016249

/-- `ogf(1/(1-16x+71x^2-56x^3))` -/
def P15762865341126860661.Spec : Prop :=
  ∀ n, P15762865341126860661.a n = A016249 n

theorem P15762865341126860661.correct : P15762865341126860661.Spec := by
  intro n
  simp only [A016249]

end A016249

/-! ## A016249.P11964231714687387570

`15*a(n-1)-56*a(n-2)+1` with `a(0)=1, a(1)=16`
-/

namespace A016249.P11964231714687387570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n a =>
  15 * a (n - 1) - 56 * a (n - 2) + 1

end

end A016249.P11964231714687387570

namespace A016249

/-- `15*a(n-1)-56*a(n-2)+1` -/
def P11964231714687387570.Spec : Prop :=
  ∀ n, P11964231714687387570.a n = A016249 n

/-- Found by the tactic `generating_function`. -/
theorem P11964231714687387570.correct : P11964231714687387570.Spec := by
  sequence_tactic Tactics.generating_function [A016249] [A016249.P11964231714687387570.a, A016249.P15762865341126860661.a] [] {numerator := [1], denominator := [1, -16, 71, -56], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016249

/-! ## A016249.P6147100889754798732

`∑[8^(n+1)-7^(n+1)]`
-/

namespace A016249.P6147100889754798732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 ^ (n + 1) : ℤ) - (7 ^ (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016249.P6147100889754798732

namespace A016249

/-- `∑[8^(n+1)-7^(n+1)]` -/
def P6147100889754798732.Spec : Prop :=
  ∀ n, P6147100889754798732.a n = A016249 n

/-- Found by the tactic `generating_function`. -/
theorem P6147100889754798732.correct : P6147100889754798732.Spec := by
  sequence_tactic Tactics.generating_function [A016249] [A016249.P6147100889754798732.f1, A016249.P6147100889754798732.a, A016249.P15762865341126860661.a] [] {numerator := [1], denominator := [1, -16, 71, -56], expansion := "canonical", features := ["zpow", "sum"]}

end A016249

/-! ## A016249.P14205668176818394574

`∑[7*a(n-1)]+8*a(n-1)` with `a(0)=1`
-/

namespace A016249.P14205668176818394574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  7 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 8 * a (n - 1)

end

end A016249.P14205668176818394574

namespace A016249

/-- `∑[7*a(n-1)]+8*a(n-1)` -/
def P14205668176818394574.Spec : Prop :=
  ∀ n, (P14205668176818394574.a n : ℤ) = A016249 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14205668176818394574.correct : P14205668176818394574.Spec := by
  sequence_tactic Tactics.keepers_merged [A016249] [A016249.P14205668176818394574.f1, A016249.P14205668176818394574.a, A016249.P15762865341126860661.a] []

end A016249

/-! ## A016249.P6102998898255806970

`∑[A155659(n+1)]-(n+1)`
-/

namespace A016249.P6102998898255806970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155659 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)

end

end A016249.P6102998898255806970

namespace A016249

/-- `∑[A155659(n+1)]-(n+1)` -/
def P6102998898255806970.Spec : Prop :=
  ∀ n, P6102998898255806970.a n = A016249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6102998898255806970.correct : P6102998898255806970.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016249] [A016249.P6102998898255806970.f1, A016249.P6102998898255806970.a, A016249.P15762865341126860661.a] [A155659, A155659.P13069452461184344197.a]

end A016249

/-! ## A016249.P6613570831136612977

`A016177(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A016249.P6613570831136612977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016177 (n + 1) + a (n - 1)

end

end A016249.P6613570831136612977

namespace A016249

/-- `A016177(n+1)+a(n-1)` -/
def P6613570831136612977.Spec : Prop :=
  ∀ n, P6613570831136612977.a n = A016249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6613570831136612977.correct : P6613570831136612977.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016249] [A016249.P6613570831136612977.a, A016249.P15762865341126860661.a] [A016177, A016177.P16704984265590064916.a]

end A016249

/-! ## A016249.P1395878081566291095

`A052379(n)-A104896(n+1)`
-/

namespace A016249.P1395878081566291095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052379 n - A104896 (n + 1)

end

end A016249.P1395878081566291095

namespace A016249

/-- `A052379(n)-A104896(n+1)` -/
def P1395878081566291095.Spec : Prop :=
  ∀ n, P1395878081566291095.a n = A016249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1395878081566291095.correct : P1395878081566291095.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016249] [A016249.P1395878081566291095.a, A016249.P15762865341126860661.a] [A052379, A052379.P13698883869032761703.a, A104896, A104896.P4766500431864048289.a]

end A016249

/-! ## A016249.P9673205607575975271

`2*A016243(n)-A016241(n)`
-/

namespace A016249.P9673205607575975271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016243 n - A016241 n

end

end A016249.P9673205607575975271

namespace A016249

/-- `2*A016243(n)-A016241(n)` -/
def P9673205607575975271.Spec : Prop :=
  ∀ n, P9673205607575975271.a n = A016249 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9673205607575975271.correct : P9673205607575975271.Spec := by
  sequence_tactic Tactics.common_recurrence [A016249] [A016249.P9673205607575975271.a, A016249.P15762865341126860661.a] [A016241, A016241.P1272829318572700877.a, A016243, A016243.P14256844032546154914.a] {expansion := "canonical", numerator := [1], denominator := [1, -16, 71, -56], common := [1, -30, 350, -1972, 5361, -6062, 2352], part := [1, -30, 350, -1972, 5361, -6062, 2352], cofactor := [1, -14, 55, -42], base := 6, partial_sum := 0, terms := [[[1], [1, -14, 55, -42], [1, -16, 71, -56], 0, 0, []], [[1], [1, -15, 62, -48], [1, -15, 63, -49], 0, 0, []]]}

end A016249

/-! ## A016249.P6997828142274519479

`A016177(n+1)+∑[A016177(n)]`
-/

namespace A016249.P6997828142274519479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016177 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016177 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016249.P6997828142274519479

namespace A016249

/-- `A016177(n+1)+∑[A016177(n)]` -/
def P6997828142274519479.Spec : Prop :=
  ∀ n, P6997828142274519479.a n = A016249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6997828142274519479.correct : P6997828142274519479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016249] [A016249.P6997828142274519479.f1, A016249.P6997828142274519479.a, A016249.P15762865341126860661.a] [A016177, A016177.P16704984265590064916.a]

end A016249

/-! ## A016249.P5181805616927868256

`2*A016311(n)-∑[A016311(n)]`
-/

namespace A016249.P5181805616927868256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016311 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016311 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016249.P5181805616927868256

namespace A016249

/-- `2*A016311(n)-∑[A016311(n)]` -/
def P5181805616927868256.Spec : Prop :=
  ∀ n, P5181805616927868256.a n = A016249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5181805616927868256.correct : P5181805616927868256.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016249] [A016249.P5181805616927868256.f1, A016249.P5181805616927868256.a, A016249.P15762865341126860661.a] [A016311, A016311.P7022180125595213816.a]

end A016249

/-! ## A016249.P2995585914184408447

`A023001(n+2)-A023000(n+2)`
-/

namespace A016249.P2995585914184408447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023001 (n + 2) - A023000 (n + 2)

end

end A016249.P2995585914184408447

namespace A016249

/-- `A023001(n+2)-A023000(n+2)` -/
def P2995585914184408447.Spec : Prop :=
  ∀ n, P2995585914184408447.a n = A016249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2995585914184408447.correct : P2995585914184408447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016249] [A016249.P2995585914184408447.a, A016249.P15762865341126860661.a] [A023000, A023000.P211291010459174643.a, A023001, A023001.P9482498461707251472.a]

end A016249

/-! ## A016249.P2031298799893282558

`A047853(n+2)-A047852(n+2)`
-/

namespace A016249.P2031298799893282558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047853 (n + 2) - A047852 (n + 2)

end

end A016249.P2031298799893282558

namespace A016249

/-- `A047853(n+2)-A047852(n+2)` -/
def P2031298799893282558.Spec : Prop :=
  ∀ n, P2031298799893282558.a n = A016249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2031298799893282558.correct : P2031298799893282558.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016249] [A016249.P2031298799893282558.a, A016249.P15762865341126860661.a] [A047852, A047852.P11940963155217222415.a, A047853, A047853.P5919088276323591993.a]

end A016249

/-! ## A016249.P4101126807796542723

`Δ[A014831(n+1)-A014830(n+1)]`
-/

namespace A016249.P4101126807796542723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014831 (n + 1) - A014830 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016249.P4101126807796542723

namespace A016249

/-- `Δ[A014831(n+1)-A014830(n+1)]` -/
def P4101126807796542723.Spec : Prop :=
  ∀ n, P4101126807796542723.a n = A016249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4101126807796542723.correct : P4101126807796542723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016249] [A016249.P4101126807796542723.f1, A016249.P4101126807796542723.a, A016249.P15762865341126860661.a] [A014830, A014830.P14158286752139887081.a, A014831, A014831.P15083714595225687828.a]

end A016249

/-! ## A016249.P2055285994572182599

`2*A016250(n)-A016256(n)`
-/

namespace A016249.P2055285994572182599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016250 n - A016256 n

end

end A016249.P2055285994572182599

namespace A016249

/-- `2*A016250(n)-A016256(n)` -/
def P2055285994572182599.Spec : Prop :=
  ∀ n, P2055285994572182599.a n = A016249 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2055285994572182599.correct : P2055285994572182599.Spec := by
  sequence_tactic Tactics.common_recurrence [A016249] [A016249.P2055285994572182599.a, A016249.P15762865341126860661.a] [A016250, A016250.P9572321877339215834.a, A016256, A016256.P2089718486846924794.a] {expansion := "canonical", numerator := [1], denominator := [1, -16, 71, -56], common := [1, -33, 422, -2590, 7569, -8897, 3528], part := [1, -33, 422, -2590, 7569, -8897, 3528], cofactor := [1, -17, 79, -63], base := 6, partial_sum := 0, terms := [[[1], [1, -17, 79, -63], [1, -16, 71, -56], 0, 0, []], [[1], [1, -18, 89, -72], [1, -15, 63, -49], 0, 0, []]]}

end A016249

/-!
# A016250: Expansion of 1/((1-x)(1-7x)(1-9x)).

The programs for A016250, the canonical program `A016250.P9572321877339215834` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016250 has offset 0).

The definition of A016250 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+79x^2-63x^3))` (program `A016250.P9572321877339215834`, by `A016250.P9572321877339215834.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016250.P9572321877339215834

`ogf(1/(1-17x+79x^2-63x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016250

/-- `ogf(1/(1-17x+79x^2-63x^3))` -/
def P9572321877339215834.Spec : Prop :=
  ∀ n, P9572321877339215834.a n = A016250 n

theorem P9572321877339215834.correct : P9572321877339215834.Spec := by
  intro n
  simp only [A016250]

end A016250

/-! ## A016250.P13169107479836662060

`16*a(n-1)-63*a(n-2)+1` with `a(0)=1, a(1)=17`
-/

namespace A016250.P13169107479836662060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  16 * a (n - 1) - 63 * a (n - 2) + 1

end

end A016250.P13169107479836662060

namespace A016250

/-- `16*a(n-1)-63*a(n-2)+1` -/
def P13169107479836662060.Spec : Prop :=
  ∀ n, P13169107479836662060.a n = A016250 n

/-- Found by the tactic `generating_function`. -/
theorem P13169107479836662060.correct : P13169107479836662060.Spec := by
  sequence_tactic Tactics.generating_function [A016250] [A016250.P13169107479836662060.a, A016250.P9572321877339215834.a] [] {numerator := [1], denominator := [1, -17, 79, -63], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016250

/-! ## A016250.P156114276973043036

`(3*9^(n+2)-4*7^(n+2)+1)/48`
-/

namespace A016250.P156114276973043036
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 9 ^ (n + 2) : ℤ) - (4 * 7 ^ (n + 2) : ℤ) + 1 : ℚ) / 48

end

end A016250.P156114276973043036

namespace A016250

/-- `(3*9^(n+2)-4*7^(n+2)+1)/48` -/
def P156114276973043036.Spec : Prop :=
  ∀ n, P156114276973043036.a n = (A016250 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P156114276973043036.correct : P156114276973043036.Spec := by
  sequence_tactic Tactics.generating_function [A016250] [A016250.P156114276973043036.a, A016250.P9572321877339215834.a] [] {numerator := [1], denominator := [1, -17, 79, -63], expansion := "canonical", features := ["zpow"]}

end A016250

/-! ## A016250.P10073521089770191225

`∑[7^n+9*a(n-1)]` with `a(0)=1`
-/

namespace A016250.P10073521089770191225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  7 ^ n + 9 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016250.P10073521089770191225

namespace A016250

/-- `∑[7^n+9*a(n-1)]` -/
def P10073521089770191225.Spec : Prop :=
  ∀ n, (P10073521089770191225.a n : ℤ) = A016250 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10073521089770191225.correct : P10073521089770191225.Spec := by
  sequence_tactic Tactics.keepers_merged [A016250] [A016250.P10073521089770191225.f1, A016250.P10073521089770191225.a, A016250.P9572321877339215834.a] []

end A016250

/-! ## A016250.P16874349566577652986

`∑[lcm(7, a(n-1))+9^n]` with `a(0)=1`
-/

namespace A016250.P16874349566577652986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.lcm 7 (f1 (n - 1)) + 9 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016250.P16874349566577652986

namespace A016250

/-- `∑[lcm(7, a(n-1))+9^n]` -/
def P16874349566577652986.Spec : Prop :=
  ∀ n, (P16874349566577652986.a n : ℤ) = A016250 n

end A016250

/-! ## A016250.P12573953339379652817

`∑[A016178(n)]`
-/

namespace A016250.P12573953339379652817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016178 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016250.P12573953339379652817

namespace A016250

/-- `∑[A016178(n)]` -/
def P12573953339379652817.Spec : Prop :=
  ∀ n, P12573953339379652817.a n = A016250 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12573953339379652817.correct : P12573953339379652817.Spec := by
  sequence_tactic Tactics.common_recurrence [A016250] [A016250.P12573953339379652817.f1, A016250.P12573953339379652817.a, A016250.P9572321877339215834.a] [A016178, A016178.P15154493142334479972.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 79, -63], common := [1, -17, 79, -63], part := [1, -16, 63], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -16, 63], [1], 0, 0, []]]}

end A016250

/-! ## A016250.P5959295769077387166

`∑[A081202(n+1)]`
-/

namespace A016250.P5959295769077387166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081202 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016250.P5959295769077387166

namespace A016250

/-- `∑[A081202(n+1)]` -/
def P5959295769077387166.Spec : Prop :=
  ∀ n, P5959295769077387166.a n = A016250 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5959295769077387166.correct : P5959295769077387166.Spec := by
  sequence_tactic Tactics.common_recurrence [A016250] [A016250.P5959295769077387166.f1, A016250.P5959295769077387166.a, A016250.P9572321877339215834.a] [A081202, A081202.P8128029862768796515.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 79, -63], common := [1, -17, 79, -63], part := [1, -16, 63], cofactor := [1], base := 3, partial_sum := 1, terms := [[[0, 1], [1, -16, 63], [1], 1, 0, []]]}

end A016250

/-! ## A016250.P8382663239956832097

`∑[record[A081202(abs(1-n))]]`
-/

namespace A016250.P8382663239956832097
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081202 |1 - (n : ℤ)|.toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016250.P8382663239956832097

namespace A016250

/-- `∑[record[A081202(abs(1-n))]]` -/
def P8382663239956832097.Spec : Prop :=
  ∀ n, P8382663239956832097.a n = A016250 n

end A016250

/-! ## A016250.P681718429690105218

`A081035(n)+a(n-2)` with `a(0)=1, a(1)=17`
-/

namespace A016250.P681718429690105218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  A081035 n + a (n - 2)

end

end A016250.P681718429690105218

namespace A016250

/-- `A081035(n)+a(n-2)` -/
def P681718429690105218.Spec : Prop :=
  ∀ n, P681718429690105218.a n = A016250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P681718429690105218.correct : P681718429690105218.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016250] [A016250.P681718429690105218.a, A016250.P9572321877339215834.a] [A081035, A081035.P10676189065735272062.a]

end A016250

/-! ## A016250.P2600976611335383961

`∑[A001019(n)]+7*a(n-1)` with `a(0)=1`
-/

namespace A016250.P2600976611335383961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001019 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 7 * a (n - 1)

end

end A016250.P2600976611335383961

namespace A016250

/-- `∑[A001019(n)]+7*a(n-1)` -/
def P2600976611335383961.Spec : Prop :=
  ∀ n, P2600976611335383961.a n = A016250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2600976611335383961.correct : P2600976611335383961.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016250] [A016250.P2600976611335383961.f1, A016250.P2600976611335383961.a, A016250.P9572321877339215834.a] [A001019, A001019.P4632907595368420400.a]

end A016250

/-! ## A016250.P15245609654376595127

`A016178(A028310(n))+a(n-1)` with `a(0)=1`
-/

namespace A016250.P15245609654376595127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016178 (A028310 n).toNat + a (n - 1)

end

end A016250.P15245609654376595127

namespace A016250

/-- `A016178(A028310(n))+a(n-1)` -/
def P15245609654376595127.Spec : Prop :=
  ∀ n, P15245609654376595127.a n = A016250 n

end A016250

/-! ## A016250.P5587226905663579400

`∑[A191467(n+1)/2]`
-/

namespace A016250.P5587226905663579400
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A191467 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016250.P5587226905663579400

namespace A016250

/-- `∑[A191467(n+1)/2]` -/
def P5587226905663579400.Spec : Prop :=
  ∀ n, P5587226905663579400.a n = (A016250 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5587226905663579400.correct : P5587226905663579400.Spec := by
  sequence_tactic Tactics.common_recurrence [A016250] [A016250.P5587226905663579400.f1, A016250.P5587226905663579400.a, A016250.P9572321877339215834.a] [A191467, A191467.P7470050277093612819.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 79, -63], common := [1, -17, 79, -63], part := [1, -16, 63], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016250

/-! ## A016250.P10034676882587621009

`2*A016312(n)-∑[A016312(n)]`
-/

namespace A016250.P10034676882587621009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016312 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016312 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016250.P10034676882587621009

namespace A016250

/-- `2*A016312(n)-∑[A016312(n)]` -/
def P10034676882587621009.Spec : Prop :=
  ∀ n, P10034676882587621009.a n = A016250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10034676882587621009.correct : P10034676882587621009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016250] [A016250.P10034676882587621009.f1, A016250.P10034676882587621009.a, A016250.P9572321877339215834.a] [A016312, A016312.P11406788407636616888.a]

end A016250

/-!
# A016251: Inverse of 2242nd cyclotomic polynomial.

The programs for A016251, there is no canonical definition to state claims against.
-/

/-! ## A016251.P8440608365524451121

`A015130(n)*A033999(n)`
-/

namespace A016251.P8440608365524451121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015130 n * A033999 n

end

end A016251.P8440608365524451121

/-! ## A016251.P1437727805504282565

`A056594(2*n+1-A015130(n))`
-/

namespace A016251.P1437727805504282565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 ((2 * n + 1 : ℤ) - A015130 n).toNat

end

end A016251.P1437727805504282565

/-! ## A016251.P6201863842494119585

`A016327(comp[A097190(3*n+2)])`
-/

namespace A016251.P6201863842494119585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097190 (3 * n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016327 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A016251.P6201863842494119585

/-! ## A016251.P8209169809469835047

`char[A335478(A000897(n)+1)]-a(n-1)` with `a(0)=1`
-/

namespace A016251.P8209169809469835047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335478 (A000897 n + 1).toNat

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - a (n - 1)

end

end A016251.P8209169809469835047

/-!
# A016252: Expansion of 1/((1-x)*(1-7x)*(1-10x)).

The programs for A016252, the canonical program `A016252.P12329399153663432711` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016252 has offset 0).

The definition of A016252 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+87x^2-70x^3))` (program `A016252.P12329399153663432711`, by `A016252.P12329399153663432711.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016252.P12329399153663432711

`ogf(1/(1-18x+87x^2-70x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016252

/-- `ogf(1/(1-18x+87x^2-70x^3))` -/
def P12329399153663432711.Spec : Prop :=
  ∀ n, P12329399153663432711.a n = A016252 n

theorem P12329399153663432711.correct : P12329399153663432711.Spec := by
  intro n
  simp only [A016252]

end A016252

/-! ## A016252.P3681295138745290475

`17*a(n-1)-70*a(n-2)+1` with `a(0)=1, a(1)=18`
-/

namespace A016252.P3681295138745290475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  17 * a (n - 1) - 70 * a (n - 2) + 1

end

end A016252.P3681295138745290475

namespace A016252

/-- `17*a(n-1)-70*a(n-2)+1` -/
def P3681295138745290475.Spec : Prop :=
  ∀ n, P3681295138745290475.a n = A016252 n

/-- Found by the tactic `generating_function`. -/
theorem P3681295138745290475.correct : P3681295138745290475.Spec := by
  sequence_tactic Tactics.generating_function [A016252] [A016252.P3681295138745290475.a, A016252.P12329399153663432711.a] [] {numerator := [1], denominator := [1, -18, 87, -70], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016252

/-! ## A016252.P1305870642651833026

`(2*10^(n+2)-3*7^(n+2)+1)/54`
-/

namespace A016252.P1305870642651833026
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 10 ^ (n + 2) : ℤ) - (3 * 7 ^ (n + 2) : ℤ) + 1 : ℚ) / 54

end

end A016252.P1305870642651833026

namespace A016252

/-- `(2*10^(n+2)-3*7^(n+2)+1)/54` -/
def P1305870642651833026.Spec : Prop :=
  ∀ n, P1305870642651833026.a n = (A016252 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1305870642651833026.correct : P1305870642651833026.Spec := by
  sequence_tactic Tactics.generating_function [A016252] [A016252.P1305870642651833026.a, A016252.P12329399153663432711.a] [] {numerator := [1], denominator := [1, -18, 87, -70], expansion := "canonical", features := ["zpow"]}

end A016252

/-! ## A016252.P1770489060568624907

`∑[7^n+10*a(n-1)]` with `a(0)=1`
-/

namespace A016252.P1770489060568624907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  7 ^ n + 10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016252.P1770489060568624907

namespace A016252

/-- `∑[7^n+10*a(n-1)]` -/
def P1770489060568624907.Spec : Prop :=
  ∀ n, (P1770489060568624907.a n : ℤ) = A016252 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1770489060568624907.correct : P1770489060568624907.Spec := by
  sequence_tactic Tactics.keepers_merged [A016252] [A016252.P1770489060568624907.f1, A016252.P1770489060568624907.a, A016252.P12329399153663432711.a] []

end A016252

/-! ## A016252.P13980662297878538310

`∑[lcm(10, a(n-1))+7^n]` with `a(0)=1`
-/

namespace A016252.P13980662297878538310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.lcm 10 (f1 (n - 1)) + 7 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016252.P13980662297878538310

namespace A016252

/-- `∑[lcm(10, a(n-1))+7^n]` -/
def P13980662297878538310.Spec : Prop :=
  ∀ n, (P13980662297878538310.a n : ℤ) = A016252 n

end A016252

/-! ## A016252.P5254621723897808965

`∑[A016181(n)]`
-/

namespace A016252.P5254621723897808965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016181 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016252.P5254621723897808965

namespace A016252

/-- `∑[A016181(n)]` -/
def P5254621723897808965.Spec : Prop :=
  ∀ n, P5254621723897808965.a n = A016252 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5254621723897808965.correct : P5254621723897808965.Spec := by
  sequence_tactic Tactics.common_recurrence [A016252] [A016252.P5254621723897808965.f1, A016252.P5254621723897808965.a, A016252.P12329399153663432711.a] [A016181, A016181.P17332339650957561193.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 87, -70], common := [1, -18, 87, -70], part := [1, -17, 70], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -17, 70], [1], 0, 0, []]]}

end A016252

/-! ## A016252.P5565228578340489831

`∑[A000420(n)]+10*a(n-1)` with `a(0)=1`
-/

namespace A016252.P5565228578340489831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 10 * a (n - 1)

end

end A016252.P5565228578340489831

namespace A016252

/-- `∑[A000420(n)]+10*a(n-1)` -/
def P5565228578340489831.Spec : Prop :=
  ∀ n, P5565228578340489831.a n = A016252 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5565228578340489831.correct : P5565228578340489831.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016252] [A016252.P5565228578340489831.f1, A016252.P5565228578340489831.a, A016252.P12329399153663432711.a] [A000420, A000420.P3695589171832359676.a]

end A016252

/-! ## A016252.P7593870309139018961

`A002275(n+1)+7*a(n-1)` with `a(0)=1`
-/

namespace A016252.P7593870309139018961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002275 (n + 1) + 7 * a (n - 1)

end

end A016252.P7593870309139018961

namespace A016252

/-- `A002275(n+1)+7*a(n-1)` -/
def P7593870309139018961.Spec : Prop :=
  ∀ n, P7593870309139018961.a n = A016252 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7593870309139018961.correct : P7593870309139018961.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016252] [A016252.P7593870309139018961.a, A016252.P12329399153663432711.a] [A002275, A002275.P11331712682657475845.a]

end A016252

/-! ## A016252.P18149314613651825570

`2*A016313(n)-∑[A016313(n)]`
-/

namespace A016252.P18149314613651825570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016313 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016313 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016252.P18149314613651825570

namespace A016252

/-- `2*A016313(n)-∑[A016313(n)]` -/
def P18149314613651825570.Spec : Prop :=
  ∀ n, P18149314613651825570.a n = A016252 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18149314613651825570.correct : P18149314613651825570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016252] [A016252.P18149314613651825570.f1, A016252.P18149314613651825570.a, A016252.P12329399153663432711.a] [A016313, A016313.P8200083047995504706.a]

end A016252

/-!
# A016253: Inverse of 2244th cyclotomic polynomial.

The programs for A016253, there is no canonical definition to state claims against.
-/

/-! ## A016253.P11520548197201454953

`A015131(gcd(2*n, A001281(n)))`
-/

namespace A016253.P11520548197201454953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015131 (Int.gcd (2 * n : ℤ) (A001281 n))

end

end A016253.P11520548197201454953

/-! ## A016253.P254994072279066725

`A016340(A256577(n))`
-/

namespace A016253.P254994072279066725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016340 (A256577 n).toNat

end

end A016253.P254994072279066725

/-!
# A016254: Expansion of 1/((1-x)(1-7x)(1-11x)).

The programs for A016254, the canonical program `A016254.P17398425856311350245` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016254 has offset 0).

The definition of A016254 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+95x^2-77x^3))` (program `A016254.P17398425856311350245`, by `A016254.P17398425856311350245.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016254.P17398425856311350245

`ogf(1/(1-19x+95x^2-77x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016254

/-- `ogf(1/(1-19x+95x^2-77x^3))` -/
def P17398425856311350245.Spec : Prop :=
  ∀ n, P17398425856311350245.a n = A016254 n

theorem P17398425856311350245.correct : P17398425856311350245.Spec := by
  intro n
  simp only [A016254]

end A016254

/-! ## A016254.P12174284519355303678

`18*a(n-1)-77*a(n-2)+1` with `a(0)=1, a(1)=19`
-/

namespace A016254.P12174284519355303678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  18 * a (n - 1) - 77 * a (n - 2) + 1

end

end A016254.P12174284519355303678

namespace A016254

/-- `18*a(n-1)-77*a(n-2)+1` -/
def P12174284519355303678.Spec : Prop :=
  ∀ n, P12174284519355303678.a n = A016254 n

/-- Found by the tactic `generating_function`. -/
theorem P12174284519355303678.correct : P12174284519355303678.Spec := by
  sequence_tactic Tactics.generating_function [A016254] [A016254.P12174284519355303678.a, A016254.P17398425856311350245.a] [] {numerator := [1], denominator := [1, -19, 95, -77], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016254

/-! ## A016254.P5491425110570002067

`(3*11^(n+2)-5*7^(n+2)+2)/120`
-/

namespace A016254.P5491425110570002067
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 11 ^ (n + 2) : ℤ) - (5 * 7 ^ (n + 2) : ℤ) + 2 : ℚ) / 120

end

end A016254.P5491425110570002067

namespace A016254

/-- `(3*11^(n+2)-5*7^(n+2)+2)/120` -/
def P5491425110570002067.Spec : Prop :=
  ∀ n, P5491425110570002067.a n = (A016254 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5491425110570002067.correct : P5491425110570002067.Spec := by
  sequence_tactic Tactics.generating_function [A016254] [A016254.P5491425110570002067.a, A016254.P17398425856311350245.a] [] {numerator := [1], denominator := [1, -19, 95, -77], expansion := "canonical", features := ["zpow"]}

end A016254

/-! ## A016254.P12964137439437427911

`∑[A016183(n)]`
-/

namespace A016254.P12964137439437427911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016183 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016254.P12964137439437427911

namespace A016254

/-- `∑[A016183(n)]` -/
def P12964137439437427911.Spec : Prop :=
  ∀ n, P12964137439437427911.a n = A016254 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12964137439437427911.correct : P12964137439437427911.Spec := by
  sequence_tactic Tactics.common_recurrence [A016254] [A016254.P12964137439437427911.f1, A016254.P12964137439437427911.a, A016254.P17398425856311350245.a] [A016183, A016183.P622619719106556234.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 95, -77], common := [1, -19, 95, -77], part := [1, -18, 77], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -18, 77], [1], 0, 0, []]]}

end A016254

/-! ## A016254.P10289869323096272417

`∑[A139745(n+1)/4]`
-/

namespace A016254.P10289869323096272417
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139745 (n + 1) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016254.P10289869323096272417

namespace A016254

/-- `∑[A139745(n+1)/4]` -/
def P10289869323096272417.Spec : Prop :=
  ∀ n, P10289869323096272417.a n = (A016254 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10289869323096272417.correct : P10289869323096272417.Spec := by
  sequence_tactic Tactics.common_recurrence [A016254] [A016254.P10289869323096272417.f1, A016254.P10289869323096272417.a, A016254.P17398425856311350245.a] [A139745, A139745.P13506789657880504980.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 95, -77], common := [1, -19, 95, -77], part := [1, -18, 77], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016254

/-! ## A016254.P1766846497753625968

`11*a(n-1)+A104896(n)+1` with `a(0)=1`
-/

namespace A016254.P1766846497753625968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  11 * a (n - 1) + (A104896 n + 1)

end

end A016254.P1766846497753625968

namespace A016254

/-- `11*a(n-1)+A104896(n)+1` -/
def P1766846497753625968.Spec : Prop :=
  ∀ n, P1766846497753625968.a n = A016254 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1766846497753625968.correct : P1766846497753625968.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016254] [A016254.P1766846497753625968.a, A016254.P17398425856311350245.a] [A104896, A104896.P4766500431864048289.a]

end A016254

/-! ## A016254.P16693538496204003909

`2*A016216(n)-A016212(n)`
-/

namespace A016254.P16693538496204003909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016216 n - A016212 n

end

end A016254.P16693538496204003909

namespace A016254

/-- `2*A016216(n)-A016212(n)` -/
def P16693538496204003909.Spec : Prop :=
  ∀ n, P16693538496204003909.a n = A016254 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16693538496204003909.correct : P16693538496204003909.Spec := by
  sequence_tactic Tactics.common_recurrence [A016254] [A016254.P16693538496204003909.a, A016254.P17398425856311350245.a] [A016212, A016212.P2905293140480455599.a, A016216, A016216.P16162817680465499595.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 95, -77], common := [1, -30, 335, -1732, 4191, -4382, 1617], part := [1, -30, 335, -1732, 4191, -4382, 1617], cofactor := [1, -11, 31, -21], base := 6, partial_sum := 0, terms := [[[1], [1, -11, 31, -21], [1, -19, 95, -77], 0, 0, []], [[1], [1, -15, 47, -33], [1, -15, 63, -49], 0, 0, []]]}

end A016254

/-! ## A016254.P8105269527973769337

`2*A016314(n)-∑[A016314(n)]`
-/

namespace A016254.P8105269527973769337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016314 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016314 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016254.P8105269527973769337

namespace A016254

/-- `2*A016314(n)-∑[A016314(n)]` -/
def P8105269527973769337.Spec : Prop :=
  ∀ n, P8105269527973769337.a n = A016254 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8105269527973769337.correct : P8105269527973769337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016254] [A016254.P8105269527973769337.f1, A016254.P8105269527973769337.a, A016254.P17398425856311350245.a] [A016314, A016314.P17577069745223508229.a]

end A016254

/-!
# A016255: Expansion of 1/((1-x)(1-7x)(1-12x)).

The programs for A016255, the canonical program `A016255.P12891042787300831421` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016255 has offset 0).

The definition of A016255 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+103x^2-84x^3))` (program `A016255.P12891042787300831421`, by `A016255.P12891042787300831421.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016255.P12891042787300831421

`ogf(1/(1-20x+103x^2-84x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016255

/-- `ogf(1/(1-20x+103x^2-84x^3))` -/
def P12891042787300831421.Spec : Prop :=
  ∀ n, P12891042787300831421.a n = A016255 n

theorem P12891042787300831421.correct : P12891042787300831421.Spec := by
  intro n
  simp only [A016255]

end A016255

/-! ## A016255.P301517136862989583

`19*a(n-1)-84*a(n-2)+1` with `a(0)=1, a(1)=20`
-/

namespace A016255.P301517136862989583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  19 * a (n - 1) - 84 * a (n - 2) + 1

end

end A016255.P301517136862989583

namespace A016255

/-- `19*a(n-1)-84*a(n-2)+1` -/
def P301517136862989583.Spec : Prop :=
  ∀ n, P301517136862989583.a n = A016255 n

/-- Found by the tactic `generating_function`. -/
theorem P301517136862989583.correct : P301517136862989583.Spec := by
  sequence_tactic Tactics.generating_function [A016255] [A016255.P301517136862989583.a, A016255.P12891042787300831421.a] [] {numerator := [1], denominator := [1, -20, 103, -84], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016255

/-! ## A016255.P10158410290501918233

`(6*12^(n+2)-11*7^(n+2)+5)/330`
-/

namespace A016255.P10158410290501918233
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 * 12 ^ (n + 2) : ℤ) - (11 * 7 ^ (n + 2) : ℤ) + 5 : ℚ) / 330

end

end A016255.P10158410290501918233

namespace A016255

/-- `(6*12^(n+2)-11*7^(n+2)+5)/330` -/
def P10158410290501918233.Spec : Prop :=
  ∀ n, P10158410290501918233.a n = (A016255 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10158410290501918233.correct : P10158410290501918233.Spec := by
  sequence_tactic Tactics.generating_function [A016255] [A016255.P10158410290501918233.a, A016255.P12891042787300831421.a] [] {numerator := [1], denominator := [1, -20, 103, -84], expansion := "canonical", features := ["zpow"]}

end A016255

/-! ## A016255.P4380143481632432239

`∑[7^n+12*a(n-1)]` with `a(0)=1`
-/

namespace A016255.P4380143481632432239
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  7 ^ n + 12 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016255.P4380143481632432239

namespace A016255

/-- `∑[7^n+12*a(n-1)]` -/
def P4380143481632432239.Spec : Prop :=
  ∀ n, (P4380143481632432239.a n : ℤ) = A016255 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4380143481632432239.correct : P4380143481632432239.Spec := by
  sequence_tactic Tactics.keepers_merged [A016255] [A016255.P4380143481632432239.f1, A016255.P4380143481632432239.a, A016255.P12891042787300831421.a] []

end A016255

/-! ## A016255.P13446865516854967270

`∑[A016184(n)]`
-/

namespace A016255.P13446865516854967270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016184 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016255.P13446865516854967270

namespace A016255

/-- `∑[A016184(n)]` -/
def P13446865516854967270.Spec : Prop :=
  ∀ n, P13446865516854967270.a n = A016255 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13446865516854967270.correct : P13446865516854967270.Spec := by
  sequence_tactic Tactics.common_recurrence [A016255] [A016255.P13446865516854967270.f1, A016255.P13446865516854967270.a, A016255.P12891042787300831421.a] [A016184, A016184.P7537934679533340713.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 103, -84], common := [1, -20, 103, -84], part := [1, -19, 84], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -19, 84], [1], 0, 0, []]]}

end A016255

/-! ## A016255.P97316704970171487

`2*A016207(n)-A016201(n)`
-/

namespace A016255.P97316704970171487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016207 n - A016201 n

end

end A016255.P97316704970171487

namespace A016255

/-- `2*A016207(n)-A016201(n)` -/
def P97316704970171487.Spec : Prop :=
  ∀ n, P97316704970171487.a n = A016255 n

/-- Found by the tactic `common_recurrence`. -/
theorem P97316704970171487.correct : P97316704970171487.Spec := by
  sequence_tactic Tactics.common_recurrence [A016255] [A016255.P97316704970171487.a, A016255.P12891042787300831421.a] [A016201, A016201.P10001800118573744383.a, A016207, A016207.P7933709714898111587.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 103, -84], common := [1, -30, 326, -1588, 3489, -3374, 1176], part := [1, -30, 326, -1588, 3489, -3374, 1176], cofactor := [1, -10, 23, -14], base := 6, partial_sum := 0, terms := [[[1], [1, -10, 23, -14], [1, -20, 103, -84], 0, 0, []], [[1], [1, -15, 38, -24], [1, -15, 63, -49], 0, 0, []]]}

end A016255

/-! ## A016255.P2918963402204434592

`a(n-1)+or(A016184(n), A257680(n))` with `a(0)=1`
-/

namespace A016255.P2918963402204434592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.lor (A016184 n) (A257680 n)

end

end A016255.P2918963402204434592

namespace A016255

/-- `a(n-1)+or(A016184(n), A257680(n))` -/
def P2918963402204434592.Spec : Prop :=
  ∀ n, P2918963402204434592.a n = A016255 n

end A016255

/-! ## A016255.P17577021278529237164

`A016200(n)+A021214(n)-A016201(n)`
-/

namespace A016255.P17577021278529237164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016200 n + (A021214 n - A016201 n)

end

end A016255.P17577021278529237164

namespace A016255

/-- `A016200(n)+A021214(n)-A016201(n)` -/
def P17577021278529237164.Spec : Prop :=
  ∀ n, P17577021278529237164.a n = A016255 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17577021278529237164.correct : P17577021278529237164.Spec := by
  sequence_tactic Tactics.common_recurrence [A016255] [A016255.P17577021278529237164.a, A016255.P12891042787300831421.a] [A016200, A016200.P6171531235258922616.a, A016201, A016201.P10001800118573744383.a, A021214, A021214.P6466897203467107416.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 103, -84], common := [1, -29, 303, -1423, 3056, -2916, 1008], part := [1, -29, 303, -1423, 3056, -2916, 1008], cofactor := [1, -9, 20, -12], base := 6, partial_sum := 0, terms := [[[1], [1, -9, 20, -12], [1, -20, 103, -84], 0, 0, []], [[1], [1, -10, 23, -14], [1, -19, 90, -72], 0, 0, []], [[1], [1, -21, 128, -252, 144], [1, -8, 7], 0, 0, []]]}

end A016255

/-! ## A016255.P6751668569339786212

`A016304(n)+A021214(n)-A021174(n)`
-/

namespace A016255.P6751668569339786212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016304 n + (A021214 n - A021174 n)

end

end A016255.P6751668569339786212

namespace A016255

/-- `A016304(n)+A021214(n)-A021174(n)` -/
def P6751668569339786212.Spec : Prop :=
  ∀ n, P6751668569339786212.a n = A016255 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6751668569339786212.correct : P6751668569339786212.Spec := by
  sequence_tactic Tactics.common_recurrence [A016255] [A016255.P6751668569339786212.a, A016255.P12891042787300831421.a] [A016304, A016304.P17050932384313392448.a, A021174, A021174.P6931284834891717298.a, A021214, A021214.P6466897203467107416.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 103, -84], common := [1, -35, 471, -3073, 9944, -14364, 7056], part := [1, -35, 471, -3073, 9944, -14364, 7056], cofactor := [1, -15, 68, -84], base := 6, partial_sum := 0, terms := [[[1], [1, -15, 68, -84], [1, -20, 103, -84], 0, 0, []], [[1], [1, -16, 83, -152, 84], [1, -19, 84], 0, 0, []], [[1], [1, -21, 128, -252, 144], [1, -14, 49], 0, 0, []]]}

end A016255

/-! ## A016255.P782266249613931264

`A016315(n)+A016315(n)-∑[A016315(n)]`
-/

namespace A016255.P782266249613931264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016315 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016315 n + (A016315 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016255.P782266249613931264

namespace A016255

/-- `A016315(n)+A016315(n)-∑[A016315(n)]` -/
def P782266249613931264.Spec : Prop :=
  ∀ n, P782266249613931264.a n = A016255 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P782266249613931264.correct : P782266249613931264.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016255] [A016255.P782266249613931264.f1, A016255.P782266249613931264.a, A016255.P12891042787300831421.a] [A016315, A016315.P5175093448313470322.a]

end A016255

/-!
# A016256: Expansion of 1/((1-x)*(1-8*x)*(1-9*x)).

The programs for A016256, the canonical program `A016256.P2089718486846924794` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016256 has offset 0).

The definition of A016256 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+89x^2-72x^3))` (program `A016256.P2089718486846924794`, by `A016256.P2089718486846924794.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016256.P2089718486846924794

`ogf(1/(1-18x+89x^2-72x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016256

/-- `ogf(1/(1-18x+89x^2-72x^3))` -/
def P2089718486846924794.Spec : Prop :=
  ∀ n, P2089718486846924794.a n = A016256 n

theorem P2089718486846924794.correct : P2089718486846924794.Spec := by
  intro n
  simp only [A016256]

end A016256

/-! ## A016256.P15956888653129714303

`17*a(n-1)-72*a(n-2)+1` with `a(0)=1, a(1)=18`
-/

namespace A016256.P15956888653129714303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  17 * a (n - 1) - 72 * a (n - 2) + 1

end

end A016256.P15956888653129714303

namespace A016256

/-- `17*a(n-1)-72*a(n-2)+1` -/
def P15956888653129714303.Spec : Prop :=
  ∀ n, P15956888653129714303.a n = A016256 n

/-- Found by the tactic `generating_function`. -/
theorem P15956888653129714303.correct : P15956888653129714303.Spec := by
  sequence_tactic Tactics.generating_function [A016256] [A016256.P15956888653129714303.a, A016256.P2089718486846924794.a] [] {numerator := [1], denominator := [1, -18, 89, -72], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016256

/-! ## A016256.P3651277402214607325

`9^(n+2)/8-8^(n+2)/7+1/56`
-/

namespace A016256.P3651277402214607325
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 ^ (n + 2) : ℚ) / 8 - (8 ^ (n + 2) : ℚ) / 7 + (1 : ℚ) / 56

end

end A016256.P3651277402214607325

namespace A016256

/-- `9^(n+2)/8-8^(n+2)/7+1/56` -/
def P3651277402214607325.Spec : Prop :=
  ∀ n, P3651277402214607325.a n = (A016256 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3651277402214607325.correct : P3651277402214607325.Spec := by
  sequence_tactic Tactics.generating_function [A016256] [A016256.P3651277402214607325.a, A016256.P2089718486846924794.a] [] {numerator := [1], denominator := [1, -18, 89, -72], expansion := "canonical", features := []}

end A016256

/-! ## A016256.P15508767637752977924

`∑[8^n+9*a(n-1)]` with `a(0)=1`
-/

namespace A016256.P15508767637752977924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  8 ^ n + 9 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016256.P15508767637752977924

namespace A016256

/-- `∑[8^n+9*a(n-1)]` -/
def P15508767637752977924.Spec : Prop :=
  ∀ n, (P15508767637752977924.a n : ℤ) = A016256 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15508767637752977924.correct : P15508767637752977924.Spec := by
  sequence_tactic Tactics.keepers_merged [A016256] [A016256.P15508767637752977924.f1, A016256.P15508767637752977924.a, A016256.P2089718486846924794.a] []

end A016256

/-! ## A016256.P10300978949100510265

`∑[∑[A257289(n)]]`
-/

namespace A016256.P10300978949100510265
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257289 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016256.P10300978949100510265

namespace A016256

/-- `∑[∑[A257289(n)]]` -/
def P10300978949100510265.Spec : Prop :=
  ∀ n, P10300978949100510265.a n = A016256 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10300978949100510265.correct : P10300978949100510265.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016256] [A016256.P10300978949100510265.f2, A016256.P10300978949100510265.f1, A016256.P10300978949100510265.a, A016256.P2089718486846924794.a] [A257289, A257289.P2212882097148905810.a]

end A016256

/-! ## A016256.P9630020065977190202

`∑[A016185(1+n)]`
-/

namespace A016256.P9630020065977190202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016185 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016256.P9630020065977190202

namespace A016256

/-- `∑[A016185(1+n)]` -/
def P9630020065977190202.Spec : Prop :=
  ∀ n, P9630020065977190202.a n = A016256 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9630020065977190202.correct : P9630020065977190202.Spec := by
  sequence_tactic Tactics.window7_closers_references [A016256] [A016256.P9630020065977190202.f1, A016256.P9630020065977190202.a, A016256.P2089718486846924794.a] [A016185, A016185.P15454333231645791196.a]

end A016256

/-! ## A016256.P10511905555160398858

`(A020343(n)+A016233(n))/2`
-/

namespace A016256.P10511905555160398858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020343 n + A016233 n : ℚ) / 2

end

end A016256.P10511905555160398858

namespace A016256

/-- `(A020343(n)+A016233(n))/2` -/
def P10511905555160398858.Spec : Prop :=
  ∀ n, P10511905555160398858.a n = (A016256 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10511905555160398858.correct : P10511905555160398858.Spec := by
  sequence_tactic Tactics.common_recurrence [A016256] [A016256.P10511905555160398858.a, A016256.P2089718486846924794.a] [A016233, A016233.P6788730600720823943.a, A020343, A020343.P3468612448788039694.a] {expansion := "canonical", numerator := [1], denominator := [1, -18, 89, -72], common := [1, -32, 394, -2312, 6445, -7376, 2880], part := [1, -32, 394, -2312, 6445, -7376, 2880], cofactor := [1, -14, 53, -40], base := 6, partial_sum := 0, terms := [[[1], [1, -14, 53, -40], [1, -18, 89, -72], 0, 0, []], [[1], [1, -22, 157, -360], [1, -10, 17, -8], 0, 0, []]]}

end A016256

/-! ## A016256.P13547235638988753717

`Δ[A014832(n+1)-A014831(n+1)]`
-/

namespace A016256.P13547235638988753717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014832 (n + 1) - A014831 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016256.P13547235638988753717

namespace A016256

/-- `Δ[A014832(n+1)-A014831(n+1)]` -/
def P13547235638988753717.Spec : Prop :=
  ∀ n, P13547235638988753717.a n = A016256 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13547235638988753717.correct : P13547235638988753717.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016256] [A016256.P13547235638988753717.f1, A016256.P13547235638988753717.a, A016256.P2089718486846924794.a] [A014831, A014831.P15083714595225687828.a, A014832, A014832.P16119270779884186029.a]

end A016256

/-!
# A016257: Expansion of 1/((1-x)(1-8x)(1-10x)).

The programs for A016257, the canonical program `A016257.P13827617299319028666` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016257 has offset 0).

The definition of A016257 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+98x^2-80x^3))` (program `A016257.P13827617299319028666`, by `A016257.P13827617299319028666.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016257.P13827617299319028666

`ogf(1/(1-19x+98x^2-80x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016257

/-- `ogf(1/(1-19x+98x^2-80x^3))` -/
def P13827617299319028666.Spec : Prop :=
  ∀ n, P13827617299319028666.a n = A016257 n

theorem P13827617299319028666.correct : P13827617299319028666.Spec := by
  intro n
  simp only [A016257]

end A016257

/-! ## A016257.P16866822528635276068

`18*a(n-1)-80*a(n-2)+1` with `a(0)=1, a(1)=19`
-/

namespace A016257.P16866822528635276068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  18 * a (n - 1) - 80 * a (n - 2) + 1

end

end A016257.P16866822528635276068

namespace A016257

/-- `18*a(n-1)-80*a(n-2)+1` -/
def P16866822528635276068.Spec : Prop :=
  ∀ n, P16866822528635276068.a n = A016257 n

/-- Found by the tactic `generating_function`. -/
theorem P16866822528635276068.correct : P16866822528635276068.Spec := by
  sequence_tactic Tactics.generating_function [A016257] [A016257.P16866822528635276068.a, A016257.P13827617299319028666.a] [] {numerator := [1], denominator := [1, -19, 98, -80], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016257

/-! ## A016257.P2158668034714282082

`1/63*(7*2^(n+1)*5^(n+2)-9*2^(3*n+5)+1)`
-/

namespace A016257.P2158668034714282082
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 63 * ((7 * 2 ^ (n + 1) * 5 ^ (n + 2) : ℤ) - (9 * 2 ^ (3 * n + 5) : ℤ) + 1 : ℚ)

end

end A016257.P2158668034714282082

namespace A016257

/-- `1/63*(7*2^(n+1)*5^(n+2)-9*2^(3*n+5)+1)` -/
def P2158668034714282082.Spec : Prop :=
  ∀ n, P2158668034714282082.a n = (A016257 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2158668034714282082.correct : P2158668034714282082.Spec := by
  sequence_tactic Tactics.generating_function [A016257] [A016257.P2158668034714282082.a, A016257.P13827617299319028666.a] [] {numerator := [1], denominator := [1, -19, 98, -80], expansion := "canonical", features := ["zpow"]}

end A016257

/-! ## A016257.P5733452824635012202

`∑[8*a(n-1)+10^n]` with `a(0)=1`
-/

namespace A016257.P5733452824635012202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  8 * f1 (n - 1) + 10 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016257.P5733452824635012202

namespace A016257

/-- `∑[8*a(n-1)+10^n]` -/
def P5733452824635012202.Spec : Prop :=
  ∀ n, (P5733452824635012202.a n : ℤ) = A016257 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5733452824635012202.correct : P5733452824635012202.Spec := by
  sequence_tactic Tactics.keepers_merged [A016257] [A016257.P5733452824635012202.f1, A016257.P5733452824635012202.a, A016257.P13827617299319028666.a] []

end A016257

/-! ## A016257.P7543487692519390415

`∑[10*a(n-1)]+8*a(n-1)` with `a(0)=1`
-/

namespace A016257.P7543487692519390415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 8 * a (n - 1)

end

end A016257.P7543487692519390415

namespace A016257

/-- `∑[10*a(n-1)]+8*a(n-1)` -/
def P7543487692519390415.Spec : Prop :=
  ∀ n, (P7543487692519390415.a n : ℤ) = A016257 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7543487692519390415.correct : P7543487692519390415.Spec := by
  sequence_tactic Tactics.keepers_merged [A016257] [A016257.P7543487692519390415.f1, A016257.P7543487692519390415.a, A016257.P13827617299319028666.a] []

end A016257

/-! ## A016257.P2173076757958750895

`∑[A016186(n)]`
-/

namespace A016257.P2173076757958750895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016186 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016257.P2173076757958750895

namespace A016257

/-- `∑[A016186(n)]` -/
def P2173076757958750895.Spec : Prop :=
  ∀ n, P2173076757958750895.a n = A016257 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2173076757958750895.correct : P2173076757958750895.Spec := by
  sequence_tactic Tactics.common_recurrence [A016257] [A016257.P2173076757958750895.f1, A016257.P2173076757958750895.a, A016257.P13827617299319028666.a] [A016186, A016186.P10502437946572276164.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 98, -80], common := [1, -19, 98, -80], part := [1, -18, 80], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -18, 80], [1], 0, 0, []]]}

end A016257

/-! ## A016257.P5216694235170915209

`∑[A081203(n+1)]`
-/

namespace A016257.P5216694235170915209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016257.P5216694235170915209

namespace A016257

/-- `∑[A081203(n+1)]` -/
def P5216694235170915209.Spec : Prop :=
  ∀ n, P5216694235170915209.a n = A016257 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5216694235170915209.correct : P5216694235170915209.Spec := by
  sequence_tactic Tactics.common_recurrence [A016257] [A016257.P5216694235170915209.f1, A016257.P5216694235170915209.a, A016257.P13827617299319028666.a] [A081203, A081203.P10701753157426835903.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 98, -80], common := [1, -19, 98, -80], part := [1, -18, 80], cofactor := [1], base := 3, partial_sum := 1, terms := [[[0, 0], [1, -18, 80], [1], 1, 0, [2, 1, 2]]]}

end A016257

/-! ## A016257.P13454952146631271805

`A081036(n)+a(n-2)` with `a(0)=1, a(1)=19`
-/

namespace A016257.P13454952146631271805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  A081036 n + a (n - 2)

end

end A016257.P13454952146631271805

namespace A016257

/-- `A081036(n)+a(n-2)` -/
def P13454952146631271805.Spec : Prop :=
  ∀ n, P13454952146631271805.a n = A016257 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13454952146631271805.correct : P13454952146631271805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016257] [A016257.P13454952146631271805.a, A016257.P13827617299319028666.a] [A081036, A081036.P14216232908949122736.a]

end A016257

/-! ## A016257.P8545906451424241523

`-∑[-((A155667(n+1)-1)/2)]`
-/

namespace A016257.P8545906451424241523
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((A155667 (n + 1) - 1 : ℚ) / 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016257.P8545906451424241523

namespace A016257

/-- `-∑[-((A155667(n+1)-1)/2)]` -/
def P8545906451424241523.Spec : Prop :=
  ∀ n, P8545906451424241523.a n = (A016257 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8545906451424241523.correct : P8545906451424241523.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016257] [A016257.P8545906451424241523.f1, A016257.P8545906451424241523.a, A016257.P13827617299319028666.a] [A155667, A155667.P8296447494173329003.a]

end A016257

/-! ## A016257.P10922592331816143548

`A000042(n+1)+8*a(n-1)` with `a(0)=1`
-/

namespace A016257.P10922592331816143548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000042 (n + 1) + 8 * a (n - 1)

end

end A016257.P10922592331816143548

namespace A016257

/-- `A000042(n+1)+8*a(n-1)` -/
def P10922592331816143548.Spec : Prop :=
  ∀ n, P10922592331816143548.a n = A016257 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10922592331816143548.correct : P10922592331816143548.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016257] [A016257.P10922592331816143548.a, A016257.P13827617299319028666.a] [A000042, A000042.P15089885815703470759.a]

end A016257

/-! ## A016257.P13075163077190540943

`A002275(n+1)+8*a(n-1)` with `a(0)=1`
-/

namespace A016257.P13075163077190540943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002275 (n + 1) + 8 * a (n - 1)

end

end A016257.P13075163077190540943

namespace A016257

/-- `A002275(n+1)+8*a(n-1)` -/
def P13075163077190540943.Spec : Prop :=
  ∀ n, P13075163077190540943.a n = A016257 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13075163077190540943.correct : P13075163077190540943.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016257] [A016257.P13075163077190540943.a, A016257.P13827617299319028666.a] [A002275, A002275.P11331712682657475845.a]

end A016257

/-! ## A016257.P5438971756704414026

`∑[A000079(3*n)]+10*a(n-1)` with `a(0)=1`
-/

namespace A016257.P5438971756704414026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 10 * a (n - 1)

end

end A016257.P5438971756704414026

namespace A016257

/-- `∑[A000079(3*n)]+10*a(n-1)` -/
def P5438971756704414026.Spec : Prop :=
  ∀ n, P5438971756704414026.a n = A016257 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5438971756704414026.correct : P5438971756704414026.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016257] [A016257.P5438971756704414026.f1, A016257.P5438971756704414026.a, A016257.P13827617299319028666.a] [A000079, A000079.P10855139691139572931.a]

end A016257

/-! ## A016257.P10212826654890776264

`A358599(n+1)-A358598(n+1)`
-/

namespace A016257.P10212826654890776264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358599 (n + 1) - A358598 (n + 1)

end

end A016257.P10212826654890776264

namespace A016257

/-- `A358599(n+1)-A358598(n+1)` -/
def P10212826654890776264.Spec : Prop :=
  ∀ n, P10212826654890776264.a n = A016257 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10212826654890776264.correct : P10212826654890776264.Spec := by
  sequence_tactic Tactics.common_recurrence [A016257] [A016257.P10212826654890776264.a, A016257.P13827617299319028666.a] [A358598, A358598.P12260175206078806568.a, A358599, A358599.P12441695265762368246.a] {expansion := "canonical", numerator := [1], denominator := [1, -19, 98, -80], common := [1, -30, 333, -1668, 3732, -3648, 1280], part := [1, -30, 333, -1668, 3732, -3648, 1280], cofactor := [1, -11, 26, -16], base := 6, partial_sum := 0, terms := [[[1, -5], [1, -11, 26, -16], [1, -19, 98, -80], 1, 0, []], [[0, 0, 0], [1, -13, 32, -20], [1, -17, 80, -64], 1, 0, [3, 1, 2, 3]]]}

end A016257

/-! ## A016257.P8682141601326038869

`∑[A248343(n)/2]+(A155667(n+1)-1)/2`
-/

namespace A016257.P8682141601326038869
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248343 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (A155667 (n + 1) - 1 : ℚ) / 2

end

end A016257.P8682141601326038869

namespace A016257

/-- `∑[A248343(n)/2]+(A155667(n+1)-1)/2` -/
def P8682141601326038869.Spec : Prop :=
  ∀ n, P8682141601326038869.a n = (A016257 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8682141601326038869.correct : P8682141601326038869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016257] [A016257.P8682141601326038869.f1, A016257.P8682141601326038869.a, A016257.P13827617299319028666.a] [A155667, A155667.P8296447494173329003.a, A248343, A248343.P14688977293311773913.a]

end A016257

/-!
# A016258: Inverse of 2249th cyclotomic polynomial.

The programs for A016258, the canonical program `A016258.P11854740299282781437` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016258 has offset 0).

The definition of A016258 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A016258.P16526346565201036736

`C(3, A240864(n))%2`
-/

namespace A016258.P16526346565201036736
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 3 (A240864 n).toNat % 2

end

end A016258.P16526346565201036736

namespace A016258

/-- `C(3, A240864(n))%2` -/
def P16526346565201036736.Spec : Prop :=
  ∀ n, (P16526346565201036736.a n : ℤ) = A016258 n

end A016258

/-! ## A016258.P11854740299282781437

`floor(6/(31-A326588(n)))+1`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A016258

/-- `floor(6/(31-A326588(n)))+1` -/
def P11854740299282781437.Spec : Prop :=
  ∀ n, P11854740299282781437.a n = A016258 n

theorem P11854740299282781437.correct : P11854740299282781437.Spec := by
  intro n
  simp only [A016258]

end A016258

/-! ## A016258.P9309962459383607948

`A074206(C(3, A240864(n)))`
-/

namespace A016258.P9309962459383607948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 (Nat.choose 3 (A240864 n).toNat)

end

end A016258.P9309962459383607948

namespace A016258

/-- `A074206(C(3, A240864(n)))` -/
def P9309962459383607948.Spec : Prop :=
  ∀ n, P9309962459383607948.a n = A016258 n

end A016258

/-! ## A016258.P4055525208041964540

`A092695(C(3, A240864(n)))`
-/

namespace A016258.P4055525208041964540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092695 (Nat.choose 3 (A240864 n).toNat)

end

end A016258.P4055525208041964540

namespace A016258

/-- `A092695(C(3, A240864(n)))` -/
def P4055525208041964540.Spec : Prop :=
  ∀ n, P4055525208041964540.a n = A016258 n

end A016258

/-! ## A016258.P13328465584774866289

`A097865(C(3, A240864(n)))`
-/

namespace A016258.P13328465584774866289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097865 (Nat.choose 3 (A240864 n).toNat)

end

end A016258.P13328465584774866289

namespace A016258

/-- `A097865(C(3, A240864(n)))` -/
def P13328465584774866289.Spec : Prop :=
  ∀ n, P13328465584774866289.a n = A016258 n

end A016258

/-! ## A016258.P542246144581252424

`A123640(C(3, A240864(n)))`
-/

namespace A016258.P542246144581252424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123640 (Nat.choose 3 (A240864 n).toNat)

end

end A016258.P542246144581252424

namespace A016258

/-- `A123640(C(3, A240864(n)))` -/
def P542246144581252424.Spec : Prop :=
  ∀ n, P542246144581252424.a n = A016258 n

end A016258

/-! ## A016258.P12220211637387513700

`A153112(C(3, A240864(n)))`
-/

namespace A016258.P12220211637387513700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153112 (Nat.choose 3 (A240864 n).toNat)

end

end A016258.P12220211637387513700

namespace A016258

/-- `A153112(C(3, A240864(n)))` -/
def P12220211637387513700.Spec : Prop :=
  ∀ n, P12220211637387513700.a n = A016258 n

end A016258

/-! ## A016258.P6302675324155703946

`A165574(C(3, A240864(n)))`
-/

namespace A016258.P6302675324155703946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165574 (Nat.choose 3 (A240864 n).toNat)

end

end A016258.P6302675324155703946

namespace A016258

/-- `A165574(C(3, A240864(n)))` -/
def P6302675324155703946.Spec : Prop :=
  ∀ n, P6302675324155703946.a n = A016258 n

end A016258

/-! ## A016258.P7792823823138389334

`A225054(C(3, A240864(n)))`
-/

namespace A016258.P7792823823138389334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225054 (Nat.choose 3 (A240864 n).toNat)

end

end A016258.P7792823823138389334

namespace A016258

/-- `A225054(C(3, A240864(n)))` -/
def P7792823823138389334.Spec : Prop :=
  ∀ n, P7792823823138389334.a n = A016258 n

end A016258

/-! ## A016258.P5920035960893473887

`A316107(C(3, A240864(n)))`
-/

namespace A016258.P5920035960893473887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316107 (Nat.choose 3 (A240864 n).toNat)

end

end A016258.P5920035960893473887

namespace A016258

/-- `A316107(C(3, A240864(n)))` -/
def P5920035960893473887.Spec : Prop :=
  ∀ n, P5920035960893473887.a n = A016258 n

end A016258

/-! ## A016258.P7945028142570734432

`A000007(11*A161319(n+1))`
-/

namespace A016258.P7945028142570734432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (11 * A161319 (n + 1)).toNat

end

end A016258.P7945028142570734432

namespace A016258

/-- `A000007(11*A161319(n+1))` -/
def P7945028142570734432.Spec : Prop :=
  ∀ n, P7945028142570734432.a n = A016258 n

end A016258

/-! ## A016258.P15324058915835484955

`C(A296150(A358468(n+5)), A308991(n))`
-/

namespace A016258.P15324058915835484955
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A296150 (A358468 (n + 5)).toNat).toNat (A308991 n).toNat

end

end A016258.P15324058915835484955

namespace A016258

/-- `C(A296150(A358468(n+5)), A308991(n))` -/
def P15324058915835484955.Spec : Prop :=
  ∀ n, (P15324058915835484955.a n : ℤ) = A016258 n

end A016258

/-! ## A016258.P15582965622827614700

`C(A057063(n+1), A057063(A043318(n+1)))`
-/

namespace A016258.P15582965622827614700
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A057063 (n + 1)).toNat (A057063 (A043318 (n + 1)).toNat).toNat

end

end A016258.P15582965622827614700

namespace A016258

/-- `C(A057063(n+1), A057063(A043318(n+1)))` -/
def P15582965622827614700.Spec : Prop :=
  ∀ n, (P15582965622827614700.a n : ℤ) = A016258 n

end A016258

/-! ## A016258.P9597607330391219095

`floor(A068499(n+1)/A020697(n+1))`
-/

namespace A016258.P9597607330391219095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A068499 (n + 1) : ℚ) / (A020697 (n + 1) : ℚ)⌋

end

end A016258.P9597607330391219095

namespace A016258

/-- `floor(A068499(n+1)/A020697(n+1))` -/
def P9597607330391219095.Spec : Prop :=
  ∀ n, P9597607330391219095.a n = A016258 n

end A016258

/-! ## A016258.P6909330745401889585

`A000120(C(2, A326524(n)))`
-/

namespace A016258.P6909330745401889585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Nat.choose 2 (A326524 n).toNat)

end

end A016258.P6909330745401889585

namespace A016258

/-- `A000120(C(2, A326524(n)))` -/
def P6909330745401889585.Spec : Prop :=
  ∀ n, P6909330745401889585.a n = A016258 n

end A016258

/-! ## A016258.P18044547989057792871

`A030101(C(2, A326524(n)))`
-/

namespace A016258.P18044547989057792871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (Nat.choose 2 (A326524 n).toNat)

end

end A016258.P18044547989057792871

namespace A016258

/-- `A030101(C(2, A326524(n)))` -/
def P18044547989057792871.Spec : Prop :=
  ∀ n, P18044547989057792871.a n = A016258 n

end A016258

/-! ## A016258.P10532648285425753804

`A225054(C(2, A326527(n)))`
-/

namespace A016258.P10532648285425753804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225054 (Nat.choose 2 (A326527 n).toNat)

end

end A016258.P10532648285425753804

namespace A016258

/-- `A225054(C(2, A326527(n)))` -/
def P10532648285425753804.Spec : Prop :=
  ∀ n, P10532648285425753804.a n = A016258 n

end A016258

/-! ## A016258.P6358342993485587334

`A038444(A214081(2*(n+1)))%2`
-/

namespace A016258.P6358342993485587334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038444 (A214081 (2 * (n + 1))).toNat) 2

end

end A016258.P6358342993485587334

namespace A016258

/-- `A038444(A214081(2*(n+1)))%2` -/
def P6358342993485587334.Spec : Prop :=
  ∀ n, P6358342993485587334.a n = A016258 n

end A016258

/-!
# A016259: Expansion of 1/((1-x)(1-8x)(1-11x)).

The programs for A016259, the canonical program `A016259.P4145220330907529218` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016259 has offset 0).

The definition of A016259 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+107x^2-88x^3))` (program `A016259.P4145220330907529218`, by `A016259.P4145220330907529218.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016259.P4145220330907529218

`ogf(1/(1-20x+107x^2-88x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016259

/-- `ogf(1/(1-20x+107x^2-88x^3))` -/
def P4145220330907529218.Spec : Prop :=
  ∀ n, P4145220330907529218.a n = A016259 n

theorem P4145220330907529218.correct : P4145220330907529218.Spec := by
  intro n
  simp only [A016259]

end A016259

/-! ## A016259.P8056299051130114829

`19*a(n-1)-88*a(n-2)+1` with `a(0)=1, a(1)=20`
-/

namespace A016259.P8056299051130114829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  19 * a (n - 1) - 88 * a (n - 2) + 1

end

end A016259.P8056299051130114829

namespace A016259

/-- `19*a(n-1)-88*a(n-2)+1` -/
def P8056299051130114829.Spec : Prop :=
  ∀ n, P8056299051130114829.a n = A016259 n

/-- Found by the tactic `generating_function`. -/
theorem P8056299051130114829.correct : P8056299051130114829.Spec := by
  sequence_tactic Tactics.generating_function [A016259] [A016259.P8056299051130114829.a, A016259.P4145220330907529218.a] [] {numerator := [1], denominator := [1, -20, 107, -88], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016259

/-! ## A016259.P2904564136669317938

`(7*11^(n+2)-10*8^(n+2)+3)/210`
-/

namespace A016259.P2904564136669317938
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 * 11 ^ (n + 2) : ℤ) - (10 * 8 ^ (n + 2) : ℤ) + 3 : ℚ) / 210

end

end A016259.P2904564136669317938

namespace A016259

/-- `(7*11^(n+2)-10*8^(n+2)+3)/210` -/
def P2904564136669317938.Spec : Prop :=
  ∀ n, P2904564136669317938.a n = (A016259 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2904564136669317938.correct : P2904564136669317938.Spec := by
  sequence_tactic Tactics.generating_function [A016259] [A016259.P2904564136669317938.a, A016259.P4145220330907529218.a] [] {numerator := [1], denominator := [1, -20, 107, -88], expansion := "canonical", features := ["zpow"]}

end A016259

/-! ## A016259.P14544013370214182173

`∑[8^n+11*a(n-1)]` with `a(0)=1`
-/

namespace A016259.P14544013370214182173
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  8 ^ n + 11 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016259.P14544013370214182173

namespace A016259

/-- `∑[8^n+11*a(n-1)]` -/
def P14544013370214182173.Spec : Prop :=
  ∀ n, (P14544013370214182173.a n : ℤ) = A016259 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14544013370214182173.correct : P14544013370214182173.Spec := by
  sequence_tactic Tactics.keepers_merged [A016259] [A016259.P14544013370214182173.f1, A016259.P14544013370214182173.a, A016259.P4145220330907529218.a] []

end A016259

/-! ## A016259.P6810751863903360342

`∑[lcm(8, a(n-1))+11^n]` with `a(0)=1`
-/

namespace A016259.P6810751863903360342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.lcm 8 (f1 (n - 1)) + 11 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016259.P6810751863903360342

namespace A016259

/-- `∑[lcm(8, a(n-1))+11^n]` -/
def P6810751863903360342.Spec : Prop :=
  ∀ n, (P6810751863903360342.a n : ℤ) = A016259 n

end A016259

/-! ## A016259.P9356614404846263024

`∑[A016187(n)]`
-/

namespace A016259.P9356614404846263024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016187 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016259.P9356614404846263024

namespace A016259

/-- `∑[A016187(n)]` -/
def P9356614404846263024.Spec : Prop :=
  ∀ n, P9356614404846263024.a n = A016259 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9356614404846263024.correct : P9356614404846263024.Spec := by
  sequence_tactic Tactics.common_recurrence [A016259] [A016259.P9356614404846263024.f1, A016259.P9356614404846263024.a, A016259.P4145220330907529218.a] [A016187, A016187.P14001934905028497990.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 107, -88], common := [1, -20, 107, -88], part := [1, -19, 88], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -19, 88], [1], 0, 0, []]]}

end A016259

/-! ## A016259.P8485863017198019143

`∑[A139746(n+1)/3]`
-/

namespace A016259.P8485863017198019143
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139746 (n + 1) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016259.P8485863017198019143

namespace A016259

/-- `∑[A139746(n+1)/3]` -/
def P8485863017198019143.Spec : Prop :=
  ∀ n, P8485863017198019143.a n = (A016259 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P8485863017198019143.correct : P8485863017198019143.Spec := by
  sequence_tactic Tactics.common_recurrence [A016259] [A016259.P8485863017198019143.f1, A016259.P8485863017198019143.a, A016259.P4145220330907529218.a] [A139746, A139746.P13811330842243583538.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 107, -88], common := [1, -20, 107, -88], part := [1, -19, 88], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016259

/-! ## A016259.P3692732725520920040

`2*A016238(n)-A016233(n)`
-/

namespace A016259.P3692732725520920040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016238 n - A016233 n

end

end A016259.P3692732725520920040

namespace A016259

/-- `2*A016238(n)-A016233(n)` -/
def P3692732725520920040.Spec : Prop :=
  ∀ n, P3692732725520920040.a n = A016259 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3692732725520920040.correct : P3692732725520920040.Spec := by
  sequence_tactic Tactics.common_recurrence [A016259] [A016259.P3692732725520920040.a, A016259.P4145220330907529218.a] [A016233, A016233.P6788730600720823943.a, A016238, A016238.P9793363074613163596.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 107, -88], common := [1, -34, 440, -2686, 7703, -8944, 3520], part := [1, -34, 440, -2686, 7703, -8944, 3520], cofactor := [1, -14, 53, -40], base := 6, partial_sum := 0, terms := [[[1], [1, -14, 53, -40], [1, -20, 107, -88], 0, 0, []], [[1], [1, -17, 71, -55], [1, -17, 80, -64], 0, 0, []]]}

end A016259

/-! ## A016259.P7957537272523836474

`2*A016318(n)-∑[A016318(n)]`
-/

namespace A016259.P7957537272523836474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016318 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016259.P7957537272523836474

namespace A016259

/-- `2*A016318(n)-∑[A016318(n)]` -/
def P7957537272523836474.Spec : Prop :=
  ∀ n, P7957537272523836474.a n = A016259 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7957537272523836474.correct : P7957537272523836474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016259] [A016259.P7957537272523836474.f1, A016259.P7957537272523836474.a, A016259.P4145220330907529218.a] [A016318, A016318.P5603485510193658821.a]

end A016259

/-! ## A016259.P12988600152830091277

`A020977(n)+∑[A016190(n)-A020977(n)]`
-/

namespace A016259.P12988600152830091277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016190 n - A020977 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020977 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016259.P12988600152830091277

namespace A016259

/-- `A020977(n)+∑[A016190(n)-A020977(n)]` -/
def P12988600152830091277.Spec : Prop :=
  ∀ n, P12988600152830091277.a n = A016259 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12988600152830091277.correct : P12988600152830091277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016259] [A016259.P12988600152830091277.f1, A016259.P12988600152830091277.a, A016259.P4145220330907529218.a] [A016190, A016190.P9198965646890380271.a, A020977, A020977.P8877902374104096923.a]

end A016259

/-!
# A016260: Expansion of 1/((1-x)(1-8x)(1-12x)).

The programs for A016260, the canonical program `A016260.P5805040481887721675` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016260 has offset 0).

The definition of A016260 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+116x^2-96x^3))` (program `A016260.P5805040481887721675`, by `A016260.P5805040481887721675.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016260.P5805040481887721675

`ogf(1/(1-21x+116x^2-96x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016260

/-- `ogf(1/(1-21x+116x^2-96x^3))` -/
def P5805040481887721675.Spec : Prop :=
  ∀ n, P5805040481887721675.a n = A016260 n

theorem P5805040481887721675.correct : P5805040481887721675.Spec := by
  intro n
  simp only [A016260]

end A016260

/-! ## A016260.P10945636193695080735

`20*a(n-1)-96*a(n-2)+1` with `a(0)=1, a(1)=21`
-/

namespace A016260.P10945636193695080735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21] fun n a =>
  20 * a (n - 1) - 96 * a (n - 2) + 1

end

end A016260.P10945636193695080735

namespace A016260

/-- `20*a(n-1)-96*a(n-2)+1` -/
def P10945636193695080735.Spec : Prop :=
  ∀ n, P10945636193695080735.a n = A016260 n

/-- Found by the tactic `generating_function`. -/
theorem P10945636193695080735.correct : P10945636193695080735.Spec := by
  sequence_tactic Tactics.generating_function [A016260] [A016260.P10945636193695080735.a, A016260.P5805040481887721675.a] [] {numerator := [1], denominator := [1, -21, 116, -96], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016260

/-! ## A016260.P13702735930402614231

`(21*12^(n+1)-22*8^(n+1)+1)/77`
-/

namespace A016260.P13702735930402614231
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((21 * 12 ^ (n + 1) : ℤ) - (22 * 8 ^ (n + 1) : ℤ) + 1 : ℚ) / 77

end

end A016260.P13702735930402614231

namespace A016260

/-- `(21*12^(n+1)-22*8^(n+1)+1)/77` -/
def P13702735930402614231.Spec : Prop :=
  ∀ n, P13702735930402614231.a n = (A016260 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13702735930402614231.correct : P13702735930402614231.Spec := by
  sequence_tactic Tactics.generating_function [A016260] [A016260.P13702735930402614231.a, A016260.P5805040481887721675.a] [] {numerator := [1], denominator := [1, -21, 116, -96], expansion := "canonical", features := ["zpow"]}

end A016260

/-! ## A016260.P4969057919602129143

`∑[A016188(n)]`
-/

namespace A016260.P4969057919602129143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016188 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016260.P4969057919602129143

namespace A016260

/-- `∑[A016188(n)]` -/
def P4969057919602129143.Spec : Prop :=
  ∀ n, P4969057919602129143.a n = A016260 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4969057919602129143.correct : P4969057919602129143.Spec := by
  sequence_tactic Tactics.common_recurrence [A016260] [A016260.P4969057919602129143.f1, A016260.P4969057919602129143.a, A016260.P5805040481887721675.a] [A016188, A016188.P7165968794941986801.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 116, -96], common := [1, -21, 116, -96], part := [1, -20, 96], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -20, 96], [1], 0, 0, []]]}

end A016260

/-! ## A016260.P276166732105861530

`A016125(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A016260.P276166732105861530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016125 n + 8 * a (n - 1)

end

end A016260.P276166732105861530

namespace A016260

/-- `A016125(n)+8*a(n-1)` -/
def P276166732105861530.Spec : Prop :=
  ∀ n, P276166732105861530.a n = A016260 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P276166732105861530.correct : P276166732105861530.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016260] [A016260.P276166732105861530.a, A016260.P5805040481887721675.a] [A016125, A016125.P3021173108386415644.a]

end A016260

/-! ## A016260.P18029643035772435912

`∑[A001018(n)]+12*a(n-1)` with `a(0)=1`
-/

namespace A016260.P18029643035772435912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001018 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 12 * a (n - 1)

end

end A016260.P18029643035772435912

namespace A016260

/-- `∑[A001018(n)]+12*a(n-1)` -/
def P18029643035772435912.Spec : Prop :=
  ∀ n, P18029643035772435912.a n = A016260 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18029643035772435912.correct : P18029643035772435912.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016260] [A016260.P18029643035772435912.f1, A016260.P18029643035772435912.a, A016260.P5805040481887721675.a] [A001018, A001018.P5588564631493008987.a]

end A016260

/-! ## A016260.P11299431430964136765

`a(n-1)+lcm(4^n, A001047(n+1))` with `a(0)=1`
-/

namespace A016260.P11299431430964136765
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.lcm (4 ^ n : ℤ) (A001047 (n + 1))

end

end A016260.P11299431430964136765

namespace A016260

/-- `a(n-1)+lcm(4^n, A001047(n+1))` -/
def P11299431430964136765.Spec : Prop :=
  ∀ n, (P11299431430964136765.a n : ℤ) = A016260 n

end A016260

/-! ## A016260.P13810645543619758652

`A016188(A028310(n))+a(n-1)` with `a(0)=1`
-/

namespace A016260.P13810645543619758652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016188 (A028310 n).toNat + a (n - 1)

end

end A016260.P13810645543619758652

namespace A016260

/-- `A016188(A028310(n))+a(n-1)` -/
def P13810645543619758652.Spec : Prop :=
  ∀ n, P13810645543619758652.a n = A016260 n

end A016260

/-! ## A016260.P6153852915324428856

`A000038(n)+A016188(n)+a(n-1)` with `a(0)=1`
-/

namespace A016260.P6153852915324428856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000038 n + (A016188 n + a (n - 1))

end

end A016260.P6153852915324428856

namespace A016260

/-- `A000038(n)+A016188(n)+a(n-1)` -/
def P6153852915324428856.Spec : Prop :=
  ∀ n, P6153852915324428856.a n = A016260 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6153852915324428856.correct : P6153852915324428856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016260] [A016260.P6153852915324428856.a, A016260.P5805040481887721675.a] [A000038, A000038.P13734959004655594922.a, A016188, A016188.P7165968794941986801.a, A000007, A000007.P6599383543502402472.a]

end A016260

/-! ## A016260.P4712630924345654558

`a(n-1)+∑[A027649(n)]*A000302(n)` with `a(0)=1`
-/

namespace A016260.P4712630924345654558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027649 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j) * A000302 n

end

end A016260.P4712630924345654558

namespace A016260

/-- `a(n-1)+∑[A027649(n)]*A000302(n)` -/
def P4712630924345654558.Spec : Prop :=
  ∀ n, P4712630924345654558.a n = A016260 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4712630924345654558.correct : P4712630924345654558.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016260] [A016260.P4712630924345654558.f1, A016260.P4712630924345654558.a, A016260.P5805040481887721675.a] [A000302, A000302.P5166485833484575275.a, A027649, A027649.P2434933350896167885.a]

end A016260

/-!
# A016261: Expansion of 1/((1-x)*(1-9*x)*(1-10*x)).

The programs for A016261, the canonical program `A016261.P10488301871074350976` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016261 has offset 0).

The definition of A016261 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+109x^2-90x^3))` (program `A016261.P10488301871074350976`, by `A016261.P10488301871074350976.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016261.P10488301871074350976

`ogf(1/(1-20x+109x^2-90x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016261

/-- `ogf(1/(1-20x+109x^2-90x^3))` -/
def P10488301871074350976.Spec : Prop :=
  ∀ n, P10488301871074350976.a n = A016261 n

theorem P10488301871074350976.correct : P10488301871074350976.Spec := by
  intro n
  simp only [A016261]

end A016261

/-! ## A016261.P13358395661504958530

`19*a(n-1)-90*a(n-2)+1` with `a(0)=1, a(1)=20`
-/

namespace A016261.P13358395661504958530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  19 * a (n - 1) - 90 * a (n - 2) + 1

end

end A016261.P13358395661504958530

namespace A016261

/-- `19*a(n-1)-90*a(n-2)+1` -/
def P13358395661504958530.Spec : Prop :=
  ∀ n, P13358395661504958530.a n = A016261 n

/-- Found by the tactic `generating_function`. -/
theorem P13358395661504958530.correct : P13358395661504958530.Spec := by
  sequence_tactic Tactics.generating_function [A016261] [A016261.P13358395661504958530.a, A016261.P10488301871074350976.a] [] {numerator := [1], denominator := [1, -20, 109, -90], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016261

/-! ## A016261.P7072819633380635146

`(800*10^n-9^(n+3)+1)/72`
-/

namespace A016261.P7072819633380635146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((800 * 10 ^ n : ℤ) - (9 ^ (n + 3) : ℤ) + 1 : ℚ) / 72

end

end A016261.P7072819633380635146

namespace A016261

/-- `(800*10^n-9^(n+3)+1)/72` -/
def P7072819633380635146.Spec : Prop :=
  ∀ n, P7072819633380635146.a n = (A016261 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7072819633380635146.correct : P7072819633380635146.Spec := by
  sequence_tactic Tactics.generating_function [A016261] [A016261.P7072819633380635146.a, A016261.P10488301871074350976.a] [] {numerator := [1], denominator := [1, -20, 109, -90], expansion := "canonical", features := ["zpow"]}

end A016261

/-! ## A016261.P6486528214233665096

`∑[10*a(n-1)+9^n]` with `a(0)=1`
-/

namespace A016261.P6486528214233665096
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  10 * f1 (n - 1) + 9 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016261.P6486528214233665096

namespace A016261

/-- `∑[10*a(n-1)+9^n]` -/
def P6486528214233665096.Spec : Prop :=
  ∀ n, (P6486528214233665096.a n : ℤ) = A016261 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6486528214233665096.correct : P6486528214233665096.Spec := by
  sequence_tactic Tactics.keepers_merged [A016261] [A016261.P6486528214233665096.f1, A016261.P6486528214233665096.a, A016261.P10488301871074350976.a] []

end A016261

/-! ## A016261.P8859103234359237769

`∑[A016189(1+n)]`
-/

namespace A016261.P8859103234359237769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016189 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016261.P8859103234359237769

namespace A016261

/-- `∑[A016189(1+n)]` -/
def P8859103234359237769.Spec : Prop :=
  ∀ n, P8859103234359237769.a n = A016261 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8859103234359237769.correct : P8859103234359237769.Spec := by
  sequence_tactic Tactics.window7_closers_references [A016261] [A016261.P8859103234359237769.f1, A016261.P8859103234359237769.a, A016261.P10488301871074350976.a] [A016189, A016189.P6022811113108631722.a]

end A016261

/-! ## A016261.P90264879021687879

`∑[∑[A088924(n+1)]]`
-/

namespace A016261.P90264879021687879
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088924 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016261.P90264879021687879

namespace A016261

/-- `∑[∑[A088924(n+1)]]` -/
def P90264879021687879.Spec : Prop :=
  ∀ n, P90264879021687879.a n = A016261 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P90264879021687879.correct : P90264879021687879.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016261] [A016261.P90264879021687879.f2, A016261.P90264879021687879.f1, A016261.P90264879021687879.a, A016261.P10488301871074350976.a] [A088924, A088924.P12255029344912140237.a]

end A016261

/-! ## A016261.P8908080032609887526

`∑[∑[A050686(2*n+1)]]`
-/

namespace A016261.P8908080032609887526
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050686 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016261.P8908080032609887526

namespace A016261

/-- `∑[∑[A050686(2*n+1)]]` -/
def P8908080032609887526.Spec : Prop :=
  ∀ n, P8908080032609887526.a n = A016261 n

end A016261

/-! ## A016261.P13548566548138740583

`A000042(n+1)+9*a(n-1)` with `a(0)=1`
-/

namespace A016261.P13548566548138740583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000042 (n + 1) + 9 * a (n - 1)

end

end A016261.P13548566548138740583

namespace A016261

/-- `A000042(n+1)+9*a(n-1)` -/
def P13548566548138740583.Spec : Prop :=
  ∀ n, P13548566548138740583.a n = A016261 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13548566548138740583.correct : P13548566548138740583.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016261] [A016261.P13548566548138740583.a, A016261.P10488301871074350976.a] [A000042, A000042.P15089885815703470759.a]

end A016261

/-! ## A016261.P5466105430673393424

`2*A016257(n)-A016256(n)`
-/

namespace A016261.P5466105430673393424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016257 n - A016256 n

end

end A016261.P5466105430673393424

namespace A016261

/-- `2*A016257(n)-A016256(n)` -/
def P5466105430673393424.Spec : Prop :=
  ∀ n, P5466105430673393424.a n = A016261 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5466105430673393424.correct : P5466105430673393424.Spec := by
  sequence_tactic Tactics.common_recurrence [A016261] [A016261.P5466105430673393424.a, A016261.P10488301871074350976.a] [A016256, A016256.P2089718486846924794.a, A016257, A016257.P13827617299319028666.a] {expansion := "canonical", numerator := [1], denominator := [1, -20, 109, -90], common := [1, -38, 558, -3904, 12761, -15858, 6480], part := [1, -38, 558, -3904, 12761, -15858, 6480], cofactor := [1, -18, 89, -72], base := 6, partial_sum := 0, terms := [[[1], [1, -18, 89, -72], [1, -20, 109, -90], 0, 0, []], [[1], [1, -19, 98, -80], [1, -19, 99, -81], 0, 0, []]]}

end A016261

/-! ## A016261.P13381309338275447375

`∑[2*A016186(n)]-A016256(n)`
-/

namespace A016261.P13381309338275447375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016186 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A016256 n

end

end A016261.P13381309338275447375

namespace A016261

/-- `∑[2*A016186(n)]-A016256(n)` -/
def P13381309338275447375.Spec : Prop :=
  ∀ n, P13381309338275447375.a n = A016261 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13381309338275447375.correct : P13381309338275447375.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016261] [A016261.P13381309338275447375.f1, A016261.P13381309338275447375.a, A016261.P10488301871074350976.a] [A016186, A016186.P10502437946572276164.a, A016256, A016256.P2089718486846924794.a]

end A016261

/-!
# A016262: Expansion of 1/((1-x)(1-9x)(1-11x)).

The programs for A016262, the canonical program `A016262.P3737077292175158069` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016262 has offset 0).

The definition of A016262 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+119x^2-99x^3))` (program `A016262.P3737077292175158069`, by `A016262.P3737077292175158069.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016262.P3737077292175158069

`ogf(1/(1-21x+119x^2-99x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016262

/-- `ogf(1/(1-21x+119x^2-99x^3))` -/
def P3737077292175158069.Spec : Prop :=
  ∀ n, P3737077292175158069.a n = A016262 n

theorem P3737077292175158069.correct : P3737077292175158069.Spec := by
  intro n
  simp only [A016262]

end A016262

/-! ## A016262.P7393329135915573633

`20*a(n-1)-99*a(n-2)+1` with `a(0)=1, a(1)=21`
-/

namespace A016262.P7393329135915573633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21] fun n a =>
  20 * a (n - 1) - 99 * a (n - 2) + 1

end

end A016262.P7393329135915573633

namespace A016262

/-- `20*a(n-1)-99*a(n-2)+1` -/
def P7393329135915573633.Spec : Prop :=
  ∀ n, P7393329135915573633.a n = A016262 n

/-- Found by the tactic `generating_function`. -/
theorem P7393329135915573633.correct : P7393329135915573633.Spec := by
  sequence_tactic Tactics.generating_function [A016262] [A016262.P7393329135915573633.a, A016262.P3737077292175158069.a] [] {numerator := [1], denominator := [1, -21, 119, -99], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016262

/-! ## A016262.P14508604052535744667

`(4*11^(n+2)-5*9^(n+2)+1)/80`
-/

namespace A016262.P14508604052535744667
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * 11 ^ (n + 2) : ℤ) - (5 * 9 ^ (n + 2) : ℤ) + 1 : ℚ) / 80

end

end A016262.P14508604052535744667

namespace A016262

/-- `(4*11^(n+2)-5*9^(n+2)+1)/80` -/
def P14508604052535744667.Spec : Prop :=
  ∀ n, P14508604052535744667.a n = (A016262 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14508604052535744667.correct : P14508604052535744667.Spec := by
  sequence_tactic Tactics.generating_function [A016262] [A016262.P14508604052535744667.a, A016262.P3737077292175158069.a] [] {numerator := [1], denominator := [1, -21, 119, -99], expansion := "canonical", features := ["zpow"]}

end A016262

/-! ## A016262.P3168848709337114588

`∑[9^n+11*a(n-1)]` with `a(0)=1`
-/

namespace A016262.P3168848709337114588
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  9 ^ n + 11 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016262.P3168848709337114588

namespace A016262

/-- `∑[9^n+11*a(n-1)]` -/
def P3168848709337114588.Spec : Prop :=
  ∀ n, (P3168848709337114588.a n : ℤ) = A016262 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3168848709337114588.correct : P3168848709337114588.Spec := by
  sequence_tactic Tactics.keepers_merged [A016262] [A016262.P3168848709337114588.f1, A016262.P3168848709337114588.a, A016262.P3737077292175158069.a] []

end A016262

/-! ## A016262.P2783866034260008545

`∑[A016190(n)]`
-/

namespace A016262.P2783866034260008545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016190 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016262.P2783866034260008545

namespace A016262

/-- `∑[A016190(n)]` -/
def P2783866034260008545.Spec : Prop :=
  ∀ n, P2783866034260008545.a n = A016262 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2783866034260008545.correct : P2783866034260008545.Spec := by
  sequence_tactic Tactics.common_recurrence [A016262] [A016262.P2783866034260008545.f1, A016262.P2783866034260008545.a, A016262.P3737077292175158069.a] [A016190, A016190.P9198965646890380271.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 119, -99], common := [1, -21, 119, -99], part := [1, -20, 99], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -20, 99], [1], 0, 0, []]]}

end A016262

/-! ## A016262.P17445895413366920402

`∑[A139747(n+1)/2]`
-/

namespace A016262.P17445895413366920402
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139747 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016262.P17445895413366920402

namespace A016262

/-- `∑[A139747(n+1)/2]` -/
def P17445895413366920402.Spec : Prop :=
  ∀ n, P17445895413366920402.a n = (A016262 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17445895413366920402.correct : P17445895413366920402.Spec := by
  sequence_tactic Tactics.common_recurrence [A016262] [A016262.P17445895413366920402.f1, A016262.P17445895413366920402.a, A016262.P3737077292175158069.a] [A139747, A139747.P15390142659135836495.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 119, -99], common := [1, -21, 119, -99], part := [1, -20, 99], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016262

/-! ## A016262.P13721164401606717125

`∑[A161999(2*n+3)]`
-/

namespace A016262.P13721164401606717125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161999 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016262.P13721164401606717125

namespace A016262

/-- `∑[A161999(2*n+3)]` -/
def P13721164401606717125.Spec : Prop :=
  ∀ n, P13721164401606717125.a n = A016262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13721164401606717125.correct : P13721164401606717125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016262] [A016262.P13721164401606717125.f1, A016262.P13721164401606717125.a, A016262.P3737077292175158069.a] [A161999, A161999.P832693226404572067.a]

end A016262

/-! ## A016262.P7381752198460572010

`∑[(A155672(n+1)-1)/2]`
-/

namespace A016262.P7381752198460572010
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155672 (n + 1) - 1 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016262.P7381752198460572010

namespace A016262

/-- `∑[(A155672(n+1)-1)/2]` -/
def P7381752198460572010.Spec : Prop :=
  ∀ n, P7381752198460572010.a n = (A016262 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P7381752198460572010.correct : P7381752198460572010.Spec := by
  sequence_tactic Tactics.common_recurrence [A016262] [A016262.P7381752198460572010.f1, A016262.P7381752198460572010.a, A016262.P3737077292175158069.a] [A155672, A155672.P17174002658401239307.a] {expansion := "canonical", numerator := [1], denominator := [1, -21, 119, -99], common := [1, -21, 119, -99], part := [1, -20, 99], cofactor := [1], base := 3, partial_sum := 1, terms := []}

end A016262

/-! ## A016262.P12696889428978327865

`A016190(A233583(n+1))+a(n-1)` with `a(0)=1, a(1)=21`
-/

namespace A016262.P12696889428978327865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21] fun n a =>
  A016190 (A233583 (n + 1)).toNat + a (n - 1)

end

end A016262.P12696889428978327865

namespace A016262

/-- `A016190(A233583(n+1))+a(n-1)` -/
def P12696889428978327865.Spec : Prop :=
  ∀ n, P12696889428978327865.a n = A016262 n

end A016262

/-!
# A016263: Expansion of 1/((1-x)(1-9x)(1-12x)).

The programs for A016263, the canonical program `A016263.P7684716094559499683` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016263 has offset 0).

The definition of A016263 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+129x^2-108x^3))` (program `A016263.P7684716094559499683`, by `A016263.P7684716094559499683.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016263.P7684716094559499683

`ogf(1/(1-22x+129x^2-108x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016263

/-- `ogf(1/(1-22x+129x^2-108x^3))` -/
def P7684716094559499683.Spec : Prop :=
  ∀ n, P7684716094559499683.a n = A016263 n

theorem P7684716094559499683.correct : P7684716094559499683.Spec := by
  intro n
  simp only [A016263]

end A016263

/-! ## A016263.P12826335253602741861

`21*a(n-1)-108*a(n-2)+1` with `a(0)=1, a(1)=22`
-/

namespace A016263.P12826335253602741861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 22] fun n a =>
  21 * a (n - 1) - 108 * a (n - 2) + 1

end

end A016263.P12826335253602741861

namespace A016263

/-- `21*a(n-1)-108*a(n-2)+1` -/
def P12826335253602741861.Spec : Prop :=
  ∀ n, P12826335253602741861.a n = A016263 n

/-- Found by the tactic `generating_function`. -/
theorem P12826335253602741861.correct : P12826335253602741861.Spec := by
  sequence_tactic Tactics.generating_function [A016263] [A016263.P12826335253602741861.a, A016263.P7684716094559499683.a] [] {numerator := [1], denominator := [1, -22, 129, -108], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016263

/-! ## A016263.P1670009063166420276

`(32*12^(n+1)-33*9^(n+1)+1)/88`
-/

namespace A016263.P1670009063166420276
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((32 * 12 ^ (n + 1) : ℤ) - (33 * 9 ^ (n + 1) : ℤ) + 1 : ℚ) / 88

end

end A016263.P1670009063166420276

namespace A016263

/-- `(32*12^(n+1)-33*9^(n+1)+1)/88` -/
def P1670009063166420276.Spec : Prop :=
  ∀ n, P1670009063166420276.a n = (A016263 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1670009063166420276.correct : P1670009063166420276.Spec := by
  sequence_tactic Tactics.generating_function [A016263] [A016263.P1670009063166420276.a, A016263.P7684716094559499683.a] [] {numerator := [1], denominator := [1, -22, 129, -108], expansion := "canonical", features := ["zpow"]}

end A016263

/-! ## A016263.P10720322807613772983

`∑[9^n+12*a(n-1)]` with `a(0)=1`
-/

namespace A016263.P10720322807613772983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  9 ^ n + 12 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016263.P10720322807613772983

namespace A016263

/-- `∑[9^n+12*a(n-1)]` -/
def P10720322807613772983.Spec : Prop :=
  ∀ n, (P10720322807613772983.a n : ℤ) = A016263 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10720322807613772983.correct : P10720322807613772983.Spec := by
  sequence_tactic Tactics.keepers_merged [A016263] [A016263.P10720322807613772983.f1, A016263.P10720322807613772983.a, A016263.P7684716094559499683.a] []

end A016263

/-! ## A016263.P9592620575579313257

`∑[A016191(n)]`
-/

namespace A016263.P9592620575579313257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016191 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016263.P9592620575579313257

namespace A016263

/-- `∑[A016191(n)]` -/
def P9592620575579313257.Spec : Prop :=
  ∀ n, P9592620575579313257.a n = A016263 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9592620575579313257.correct : P9592620575579313257.Spec := by
  sequence_tactic Tactics.common_recurrence [A016263] [A016263.P9592620575579313257.f1, A016263.P9592620575579313257.a, A016263.P7684716094559499683.a] [A016191, A016191.P257375239609437461.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 129, -108], common := [1, -22, 129, -108], part := [1, -21, 108], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -21, 108], [1], 0, 0, []]]}

end A016263

/-! ## A016263.P7741049240875963014

`∑[3^n*A005061(n+1)]`
-/

namespace A016263.P7741049240875963014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A005061 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016263.P7741049240875963014

namespace A016263

/-- `∑[3^n*A005061(n+1)]` -/
def P7741049240875963014.Spec : Prop :=
  ∀ n, P7741049240875963014.a n = A016263 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7741049240875963014.correct : P7741049240875963014.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016263] [A016263.P7741049240875963014.f1, A016263.P7741049240875963014.a, A016263.P7684716094559499683.a] [A005061, A005061.P16496871994776631977.a]

end A016263

/-! ## A016263.P13807732788729626345

`∑[∑[A255463(n)]*A000244(n)]`
-/

namespace A016263.P13807732788729626345
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255463 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A000244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016263.P13807732788729626345

namespace A016263

/-- `∑[∑[A255463(n)]*A000244(n)]` -/
def P13807732788729626345.Spec : Prop :=
  ∀ n, P13807732788729626345.a n = A016263 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13807732788729626345.correct : P13807732788729626345.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016263] [A016263.P13807732788729626345.f2, A016263.P13807732788729626345.f1, A016263.P13807732788729626345.a, A016263.P7684716094559499683.a] [A000244, A000244.P17162167222172810417.a, A255463, A255463.P6563478060669698748.a]

end A016263

/-! ## A016263.P8930011071844563207

`∑[lcm(A000244(n), A005061(n+1))]`
-/

namespace A016263.P8930011071844563207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000244 n) (A005061 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016263.P8930011071844563207

namespace A016263

/-- `∑[lcm(A000244(n), A005061(n+1))]` -/
def P8930011071844563207.Spec : Prop :=
  ∀ n, (P8930011071844563207.a n : ℤ) = A016263 n

end A016263

/-! ## A016263.P9310590372094650415

`∑[A005061(n+1)*A166552(2*n+1)]`
-/

namespace A016263.P9310590372094650415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005061 (n + 1) * A166552 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016263.P9310590372094650415

namespace A016263

/-- `∑[A005061(n+1)*A166552(2*n+1)]` -/
def P9310590372094650415.Spec : Prop :=
  ∀ n, P9310590372094650415.a n = A016263 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9310590372094650415.correct : P9310590372094650415.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016263] [A016263.P9310590372094650415.f1, A016263.P9310590372094650415.a, A016263.P7684716094559499683.a] [A005061, A005061.P16496871994776631977.a, A166552, A166552.P11253070480868410150.a]

end A016263

/-! ## A016263.P6736417563609800356

`a(n-1)+A005061(n+1)*A017914(2*n)` with `a(0)=1`
-/

namespace A016263.P6736417563609800356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A005061 (n + 1) * A017914 (2 * n)

end

end A016263.P6736417563609800356

namespace A016263

/-- `a(n-1)+A005061(n+1)*A017914(2*n)` -/
def P6736417563609800356.Spec : Prop :=
  ∀ n, P6736417563609800356.a n = A016263 n

end A016263

/-!
# A016264: Inverse of 2255th cyclotomic polynomial.

The programs for A016264, there is no canonical definition to state claims against.
-/

/-! ## A016264.P15104877089228221665

`(-1)^n*A011651(n)`
-/

namespace A016264.P15104877089228221665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A011651 n

end

end A016264.P15104877089228221665

/-! ## A016264.P6261003183557292478

`A011651(n)*A033999(n)`
-/

namespace A016264.P6261003183557292478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011651 n * A033999 n

end

end A016264.P6261003183557292478

/-! ## A016264.P14940469984090276731

`A011651(n)/A033999(n+4)`
-/

namespace A016264.P14940469984090276731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011651 n : ℚ) / (A033999 (n + 4) : ℚ)

end

end A016264.P14940469984090276731

/-! ## A016264.P9433439976048648676

`A011651(n)*A054354(A054353(n+1))`
-/

namespace A016264.P9433439976048648676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011651 n * A054354 (A054353 (n + 1)).toNat

end

end A016264.P9433439976048648676

/-! ## A016264.P77121183455698576

`A011651(n)*A106400(A121539(n+1))`
-/

namespace A016264.P77121183455698576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011651 n * A106400 (A121539 (n + 1)).toNat

end

end A016264.P77121183455698576

/-!
# A016265: Expansion of 1/((1-x)*(1-10x)*(1-11x)).

The programs for A016265, the canonical program `A016265.P11619284277882755989` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016265 has offset 0).

The definition of A016265 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+131x^2-110x^3))` (program `A016265.P11619284277882755989`, by `A016265.P11619284277882755989.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016265.P11619284277882755989

`ogf(1/(1-22x+131x^2-110x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016265

/-- `ogf(1/(1-22x+131x^2-110x^3))` -/
def P11619284277882755989.Spec : Prop :=
  ∀ n, P11619284277882755989.a n = A016265 n

theorem P11619284277882755989.correct : P11619284277882755989.Spec := by
  intro n
  simp only [A016265]

end A016265

/-! ## A016265.P15089657997556602105

`21*a(n-1)-110*a(n-2)+1` with `a(0)=1, a(1)=22`
-/

namespace A016265.P15089657997556602105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 22] fun n a =>
  21 * a (n - 1) - 110 * a (n - 2) + 1

end

end A016265.P15089657997556602105

namespace A016265

/-- `21*a(n-1)-110*a(n-2)+1` -/
def P15089657997556602105.Spec : Prop :=
  ∀ n, P15089657997556602105.a n = A016265 n

/-- Found by the tactic `generating_function`. -/
theorem P15089657997556602105.correct : P15089657997556602105.Spec := by
  sequence_tactic Tactics.generating_function [A016265] [A016265.P15089657997556602105.a, A016265.P11619284277882755989.a] [] {numerator := [1], denominator := [1, -22, 131, -110], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016265

/-! ## A016265.P7336727884976433819

`(9*11^(n+2)-10^(n+3)+1)/90`
-/

namespace A016265.P7336727884976433819
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 * 11 ^ (n + 2) : ℤ) - (10 ^ (n + 3) : ℤ) + 1 : ℚ) / 90

end

end A016265.P7336727884976433819

namespace A016265

/-- `(9*11^(n+2)-10^(n+3)+1)/90` -/
def P7336727884976433819.Spec : Prop :=
  ∀ n, P7336727884976433819.a n = (A016265 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7336727884976433819.correct : P7336727884976433819.Spec := by
  sequence_tactic Tactics.generating_function [A016265] [A016265.P7336727884976433819.a, A016265.P11619284277882755989.a] [] {numerator := [1], denominator := [1, -22, 131, -110], expansion := "canonical", features := ["zpow"]}

end A016265

/-! ## A016265.P4596708706313280389

`∑[10*a(n-1)+11^n]` with `a(0)=1`
-/

namespace A016265.P4596708706313280389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  10 * f1 (n - 1) + 11 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016265.P4596708706313280389

namespace A016265

/-- `∑[10*a(n-1)+11^n]` -/
def P4596708706313280389.Spec : Prop :=
  ∀ n, (P4596708706313280389.a n : ℤ) = A016265 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4596708706313280389.correct : P4596708706313280389.Spec := by
  sequence_tactic Tactics.keepers_merged [A016265] [A016265.P4596708706313280389.f1, A016265.P4596708706313280389.a, A016265.P11619284277882755989.a] []

end A016265

/-! ## A016265.P17737317332504021444

`∑[A016195(1+n)]`
-/

namespace A016265.P17737317332504021444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016195 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016265.P17737317332504021444

namespace A016265

/-- `∑[A016195(1+n)]` -/
def P17737317332504021444.Spec : Prop :=
  ∀ n, P17737317332504021444.a n = A016265 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17737317332504021444.correct : P17737317332504021444.Spec := by
  sequence_tactic Tactics.window7_closers_references [A016265] [A016265.P17737317332504021444.f1, A016265.P17737317332504021444.a, A016265.P11619284277882755989.a] [A016195, A016195.P8271494490478180578.a]

end A016265

/-! ## A016265.P11811833123219413102

`∑[abs(1-A155674(1+n))]`
-/

namespace A016265.P11811833123219413102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A155674 (1 + n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016265.P11811833123219413102

namespace A016265

/-- `∑[abs(1-A155674(1+n))]` -/
def P11811833123219413102.Spec : Prop :=
  ∀ n, P11811833123219413102.a n = A016265 n

end A016265

/-! ## A016265.P1220304626034115488

`∑[A155674(n+1)]-(n+1)`
-/

namespace A016265.P1220304626034115488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155674 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)

end

end A016265.P1220304626034115488

namespace A016265

/-- `∑[A155674(n+1)]-(n+1)` -/
def P1220304626034115488.Spec : Prop :=
  ∀ n, P1220304626034115488.a n = A016265 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1220304626034115488.correct : P1220304626034115488.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016265] [A016265.P1220304626034115488.f1, A016265.P1220304626034115488.a, A016265.P11619284277882755989.a] [A155674, A155674.P9763672190016206894.a]

end A016265

/-! ## A016265.P11808808579414540455

`A105280(n)+1+a(n-1)*10` with `a(0)=1`
-/

namespace A016265.P11808808579414540455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A105280 n + (1 + a (n - 1) * 10)

end

end A016265.P11808808579414540455

namespace A016265

/-- `A105280(n)+1+a(n-1)*10` -/
def P11808808579414540455.Spec : Prop :=
  ∀ n, P11808808579414540455.a n = A016265 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11808808579414540455.correct : P11808808579414540455.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016265] [A016265.P11808808579414540455.a, A016265.P11619284277882755989.a] [A105280, A105280.P14674989223284388444.a]

end A016265

/-! ## A016265.P9625085228658095140

`∑[record[A016195(A286617(n))]]`
-/

namespace A016265.P9625085228658095140
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016195 (A286617 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016265.P9625085228658095140

namespace A016265

/-- `∑[record[A016195(A286617(n))]]` -/
def P9625085228658095140.Spec : Prop :=
  ∀ n, P9625085228658095140.a n = A016265 n

end A016265

/-! ## A016265.P6038910392615213816

`2*A016262(n)-A016261(n)`
-/

namespace A016265.P6038910392615213816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016262 n - A016261 n

end

end A016265.P6038910392615213816

namespace A016265

/-- `2*A016262(n)-A016261(n)` -/
def P6038910392615213816.Spec : Prop :=
  ∀ n, P6038910392615213816.a n = A016265 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6038910392615213816.correct : P6038910392615213816.Spec := by
  sequence_tactic Tactics.common_recurrence [A016265] [A016265.P6038910392615213816.a, A016265.P11619284277882755989.a] [A016261, A016261.P10488301871074350976.a, A016262, A016262.P3737077292175158069.a] {expansion := "canonical", numerator := [1], denominator := [1, -22, 131, -110], common := [1, -42, 680, -5218, 18459, -23780, 9900], part := [1, -42, 680, -5218, 18459, -23780, 9900], cofactor := [1, -20, 109, -90], base := 6, partial_sum := 0, terms := [[[1], [1, -20, 109, -90], [1, -22, 131, -110], 0, 0, []], [[1], [1, -21, 119, -99], [1, -21, 120, -100], 0, 0, []]]}

end A016265

/-!
# A016266: Inverse of 2257th cyclotomic polynomial.

The programs for A016266, there is no canonical definition to state claims against.
-/

/-! ## A016266.P8474033388982584936

`A014256(A113730(n+1)-A135661(n+1))`
-/

namespace A016266.P8474033388982584936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014256 (A113730 (n + 1) - A135661 (n + 1)).toNat

end

end A016266.P8474033388982584936

/-! ## A016266.P4301714774238124734

`A015970(A140200(3+n)+4)`
-/

namespace A016266.P4301714774238124734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015970 (A140200 (3 + n) + 4).toNat

end

end A016266.P4301714774238124734

/-! ## A016266.P14305325365717885185

`A016192(∑[A306453(n)]+n)`
-/

namespace A016266.P14305325365717885185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306453 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016192 (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)).toNat

end

end A016266.P14305325365717885185

/-! ## A016266.P4136518848569588510

`1-∑[char[A129227(3*A268232(n+1))]]%3`
-/

namespace A016266.P4136518848569588510
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129227 (3 * A268232 (n + 1)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (((∑ j ∈ Finset.range (n + 1), f1 j) % 3 : ℕ) : ℤ)

end

end A016266.P4136518848569588510

/-! ## A016266.P6748713207565448112

`1-∑[char[A250069(A331901(2*n+5)+18)+1]]`
-/

namespace A016266.P6748713207565448112
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250069 (A331901 (2 * n + 5) + 18).toNat + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A016266.P6748713207565448112

/-! ## A016266.P67861488502446449

`floor((99/(n+A317719(n+5)))^(1/4))`
-/

namespace A016266.P67861488502446449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(99 / ((n : ℤ) + A317719 (n + 5) : ℚ) : ℝ) ^ ((1 : ℚ) / 4 : ℝ)⌋

end

end A016266.P67861488502446449

/-! ## A016266.P16431664510035381817

`A010052(C(A110655(n), 8))`
-/

namespace A016266.P16431664510035381817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (Nat.choose (A110655 n).toNat 8)

end

end A016266.P16431664510035381817

/-! ## A016266.P4126562154514891705

`A010815(C(A345439(n), 10))`
-/

namespace A016266.P4126562154514891705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (Nat.choose (A345439 n).toNat 10)

end

end A016266.P4126562154514891705

/-! ## A016266.P13753079076538281784

`A000007(C(A230980(n), 12))`
-/

namespace A016266.P13753079076538281784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (Nat.choose (A230980 n).toNat 12)

end

end A016266.P13753079076538281784

/-! ## A016266.P5342443042513882324

`A010060(A341168(n+1)!)`
-/

namespace A016266.P5342443042513882324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (Nat.factorial (A341168 (n + 1 + 56)).toNat)

end

end A016266.P5342443042513882324

/-!
# A016267: Expansion of 1/((1-x)(1-10x)(1-12x)).

The programs for A016267, the canonical program `A016267.P17363633919416725824` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016267 has offset 0).

The definition of A016267 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+142x^2-120x^3))` (program `A016267.P17363633919416725824`, by `A016267.P17363633919416725824.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016267.P17363633919416725824

`ogf(1/(1-23x+142x^2-120x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016267

/-- `ogf(1/(1-23x+142x^2-120x^3))` -/
def P17363633919416725824.Spec : Prop :=
  ∀ n, P17363633919416725824.a n = A016267 n

theorem P17363633919416725824.correct : P17363633919416725824.Spec := by
  intro n
  simp only [A016267]

end A016267

/-! ## A016267.P17762589061692544057

`22*a(n-1)-120*a(n-2)+1` with `a(0)=1, a(1)=23`
-/

namespace A016267.P17762589061692544057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 23] fun n a =>
  22 * a (n - 1) - 120 * a (n - 2) + 1

end

end A016267.P17762589061692544057

namespace A016267

/-- `22*a(n-1)-120*a(n-2)+1` -/
def P17762589061692544057.Spec : Prop :=
  ∀ n, P17762589061692544057.a n = A016267 n

/-- Found by the tactic `generating_function`. -/
theorem P17762589061692544057.correct : P17762589061692544057.Spec := by
  sequence_tactic Tactics.generating_function [A016267] [A016267.P17762589061692544057.a, A016267.P17363633919416725824.a] [] {numerator := [1], denominator := [1, -23, 142, -120], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016267

/-! ## A016267.P12223601370831836626

`(648*12^n-550*10^n+1)/99`
-/

namespace A016267.P12223601370831836626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((648 * 12 ^ n : ℤ) - (550 * 10 ^ n : ℤ) + 1 : ℚ) / 99

end

end A016267.P12223601370831836626

namespace A016267

/-- `(648*12^n-550*10^n+1)/99` -/
def P12223601370831836626.Spec : Prop :=
  ∀ n, P12223601370831836626.a n = (A016267 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12223601370831836626.correct : P12223601370831836626.Spec := by
  sequence_tactic Tactics.generating_function [A016267] [A016267.P12223601370831836626.a, A016267.P17363633919416725824.a] [] {numerator := [1], denominator := [1, -23, 142, -120], expansion := "canonical", features := []}

end A016267

/-! ## A016267.P1252559424185425200

`∑[A016196(n)]`
-/

namespace A016267.P1252559424185425200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016196 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016267.P1252559424185425200

namespace A016267

/-- `∑[A016196(n)]` -/
def P1252559424185425200.Spec : Prop :=
  ∀ n, P1252559424185425200.a n = A016267 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1252559424185425200.correct : P1252559424185425200.Spec := by
  sequence_tactic Tactics.common_recurrence [A016267] [A016267.P1252559424185425200.f1, A016267.P1252559424185425200.a, A016267.P17363633919416725824.a] [A016196, A016196.P17568209083229454691.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 142, -120], common := [1, -23, 142, -120], part := [1, -22, 120], cofactor := [1], base := 3, partial_sum := 1, terms := [[[1], [1, -22, 120], [1], 0, 0, []]]}

end A016267

/-! ## A016267.P2055585338588377463

`∑[2^n*∑[A257286(n)]]`
-/

namespace A016267.P2055585338588377463
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257286 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016267.P2055585338588377463

namespace A016267

/-- `∑[2^n*∑[A257286(n)]]` -/
def P2055585338588377463.Spec : Prop :=
  ∀ n, P2055585338588377463.a n = A016267 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2055585338588377463.correct : P2055585338588377463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016267] [A016267.P2055585338588377463.f2, A016267.P2055585338588377463.f1, A016267.P2055585338588377463.a, A016267.P17363633919416725824.a] [A257286, A257286.P16793242784399166819.a]

end A016267

/-! ## A016267.P4944346526106533616

`A016125(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A016267.P4944346526106533616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016125 n + 10 * a (n - 1)

end

end A016267.P4944346526106533616

namespace A016267

/-- `A016125(n)+10*a(n-1)` -/
def P4944346526106533616.Spec : Prop :=
  ∀ n, P4944346526106533616.a n = A016267 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4944346526106533616.correct : P4944346526106533616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016267] [A016267.P4944346526106533616.a, A016267.P17363633919416725824.a] [A016125, A016125.P3021173108386415644.a]

end A016267

/-! ## A016267.P11561706977426732795

`A000042(n+1)+12*a(n-1)` with `a(0)=1`
-/

namespace A016267.P11561706977426732795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000042 (n + 1) + 12 * a (n - 1)

end

end A016267.P11561706977426732795

namespace A016267

/-- `A000042(n+1)+12*a(n-1)` -/
def P11561706977426732795.Spec : Prop :=
  ∀ n, P11561706977426732795.a n = A016267 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11561706977426732795.correct : P11561706977426732795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016267] [A016267.P11561706977426732795.a, A016267.P17363633919416725824.a] [A000042, A000042.P15089885815703470759.a]

end A016267

/-! ## A016267.P7704310938490712250

`2*A016326(n)-∑[A016326(n)]`
-/

namespace A016267.P7704310938490712250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016326 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016326 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016267.P7704310938490712250

namespace A016267

/-- `2*A016326(n)-∑[A016326(n)]` -/
def P7704310938490712250.Spec : Prop :=
  ∀ n, P7704310938490712250.a n = A016267 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7704310938490712250.correct : P7704310938490712250.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016267] [A016267.P7704310938490712250.f1, A016267.P7704310938490712250.a, A016267.P17363633919416725824.a] [A016326, A016326.P8213885468996060004.a]

end A016267

/-! ## A016267.P16229518123227237422

`A358600(n+1)-A358599(n+1)`
-/

namespace A016267.P16229518123227237422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358600 (n + 1) - A358599 (n + 1)

end

end A016267.P16229518123227237422

namespace A016267

/-- `A358600(n+1)-A358599(n+1)` -/
def P16229518123227237422.Spec : Prop :=
  ∀ n, P16229518123227237422.a n = A016267 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16229518123227237422.correct : P16229518123227237422.Spec := by
  sequence_tactic Tactics.common_recurrence [A016267] [A016267.P16229518123227237422.a, A016267.P17363633919416725824.a] [A358599, A358599.P12441695265762368246.a, A358600, A358600.P15031490716760162885.a] {expansion := "canonical", numerator := [1], denominator := [1, -23, 142, -120], common := [1, -36, 473, -2722, 6564, -6680, 2400], part := [1, -36, 473, -2722, 6564, -6680, 2400], cofactor := [1, -13, 32, -20], base := 6, partial_sum := 0, terms := [[[0, 0, 0], [1, -13, 32, -20], [1, -23, 142, -120], 1, 0, [3, 1, 2, 3]], [[0, 0, 0], [1, -15, 38, -24], [1, -21, 120, -100], 1, 0, [3, 1, 2, 3]]]}

end A016267

/-!
# A016268: Expansion of 1/((1-x)(1-11x)(1-12x)).

The programs for A016268, the canonical program `A016268.P13622500498115509029` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016268 has offset 0).

The definition of A016268 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+155x^2-132x^3))` (program `A016268.P13622500498115509029`, by `A016268.P13622500498115509029.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016268.P13622500498115509029

`ogf(1/(1-24x+155x^2-132x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016268

/-- `ogf(1/(1-24x+155x^2-132x^3))` -/
def P13622500498115509029.Spec : Prop :=
  ∀ n, P13622500498115509029.a n = A016268 n

theorem P13622500498115509029.correct : P13622500498115509029.Spec := by
  intro n
  simp only [A016268]

end A016268

/-! ## A016268.P4779273043877821969

`24*a(n-1)-155*a(n-2)+132*a(n-3)` with `a(0)=1, a(1)=24, a(2)=421`
-/

namespace A016268.P4779273043877821969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 24, 421] fun n a =>
  24 * a (n - 1) - 155 * a (n - 2) + 132 * a (n - 3)

end

end A016268.P4779273043877821969

namespace A016268

/-- `24*a(n-1)-155*a(n-2)+132*a(n-3)` -/
def P4779273043877821969.Spec : Prop :=
  ∀ n, P4779273043877821969.a n = A016268 n

/-- Found by the tactic `generating_function`. -/
theorem P4779273043877821969.correct : P4779273043877821969.Spec := by
  sequence_tactic Tactics.generating_function [A016268] [A016268.P4779273043877821969.a, A016268.P13622500498115509029.a] [] {numerator := [1], denominator := [1, -24, 155, -132], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A016268

/-! ## A016268.P13919521518841357485

`(10*12^(n+2)-11^(n+3)+1)/110`
-/

namespace A016268.P13919521518841357485
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 * 12 ^ (n + 2) : ℤ) - (11 ^ (n + 3) : ℤ) + 1 : ℚ) / 110

end

end A016268.P13919521518841357485

namespace A016268

/-- `(10*12^(n+2)-11^(n+3)+1)/110` -/
def P13919521518841357485.Spec : Prop :=
  ∀ n, P13919521518841357485.a n = (A016268 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13919521518841357485.correct : P13919521518841357485.Spec := by
  sequence_tactic Tactics.generating_function [A016268] [A016268.P13919521518841357485.a, A016268.P13622500498115509029.a] [] {numerator := [1], denominator := [1, -24, 155, -132], expansion := "canonical", features := ["zpow"]}

end A016268

/-! ## A016268.P16388629321579618785

`∑[A016197(1+n)]`
-/

namespace A016268.P16388629321579618785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016197 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016268.P16388629321579618785

namespace A016268

/-- `∑[A016197(1+n)]` -/
def P16388629321579618785.Spec : Prop :=
  ∀ n, P16388629321579618785.a n = A016268 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16388629321579618785.correct : P16388629321579618785.Spec := by
  sequence_tactic Tactics.window7_closers_references [A016268] [A016268.P16388629321579618785.f1, A016268.P16388629321579618785.a, A016268.P13622500498115509029.a] [A016197, A016197.P3762851250638389126.a]

end A016268

/-! ## A016268.P1920317636899841052

`A016197(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A016268.P1920317636899841052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016197 (n + 1) + a (n - 1)

end

end A016268.P1920317636899841052

namespace A016268

/-- `A016197(n+1)+a(n-1)` -/
def P1920317636899841052.Spec : Prop :=
  ∀ n, P1920317636899841052.a n = A016268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1920317636899841052.correct : P1920317636899841052.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016268] [A016268.P1920317636899841052.a, A016268.P13622500498115509029.a] [A016197, A016197.P3762851250638389126.a]

end A016268

/-! ## A016268.P3560983812938667775

`A016123(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A016268.P3560983812938667775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016123 n + 12 * a (n - 1)

end

end A016268.P3560983812938667775

namespace A016268

/-- `A016123(n)+12*a(n-1)` -/
def P3560983812938667775.Spec : Prop :=
  ∀ n, P3560983812938667775.a n = A016268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3560983812938667775.correct : P3560983812938667775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016268] [A016268.P3560983812938667775.a, A016268.P13622500498115509029.a] [A016123, A016123.P12151105359055444619.a]

end A016268

/-! ## A016268.P17055702958984237407

`2*A016267(n)-A016265(n)`
-/

namespace A016268.P17055702958984237407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016267 n - A016265 n

end

end A016268.P17055702958984237407

namespace A016268

/-- `2*A016267(n)-A016265(n)` -/
def P17055702958984237407.Spec : Prop :=
  ∀ n, P17055702958984237407.a n = A016268 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17055702958984237407.correct : P17055702958984237407.Spec := by
  sequence_tactic Tactics.common_recurrence [A016268] [A016268.P17055702958984237407.a, A016268.P13622500498115509029.a] [A016265, A016265.P11619284277882755989.a, A016267, A016267.P17363633919416725824.a] {expansion := "canonical", numerator := [1], denominator := [1, -24, 155, -132], common := [1, -46, 814, -6796, 25849, -34342, 14520], part := [1, -46, 814, -6796, 25849, -34342, 14520], cofactor := [1, -22, 131, -110], base := 6, partial_sum := 0, terms := [[[1], [1, -22, 131, -110], [1, -24, 155, -132], 0, 0, []], [[1], [1, -23, 142, -120], [1, -23, 143, -121], 0, 0, []]]}

end A016268

/-! ## A016268.P5788432722529851482

`2*A016633(n)-∑[A016633(n)]`
-/

namespace A016268.P5788432722529851482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016633 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016633 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016268.P5788432722529851482

namespace A016268

/-- `2*A016633(n)-∑[A016633(n)]` -/
def P5788432722529851482.Spec : Prop :=
  ∀ n, P5788432722529851482.a n = A016268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5788432722529851482.correct : P5788432722529851482.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016268] [A016268.P5788432722529851482.f1, A016268.P5788432722529851482.a, A016268.P13622500498115509029.a] [A016633, A016633.P13745256763483574386.a]

end A016268

/-! ## A016268.P11771593739710445015

`A016125(n+1)-A016123(n+1)`
-/

namespace A016268.P11771593739710445015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016125 (n + 1) - A016123 (n + 1)

end

end A016268.P11771593739710445015

namespace A016268

/-- `A016125(n+1)-A016123(n+1)` -/
def P11771593739710445015.Spec : Prop :=
  ∀ n, P11771593739710445015.a n = A016268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11771593739710445015.correct : P11771593739710445015.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016268] [A016268.P11771593739710445015.a, A016268.P13622500498115509029.a] [A016123, A016123.P12151105359055444619.a, A016125, A016125.P3021173108386415644.a]

end A016268

/-! ## A016268.P2913374645889793903

`Δ[A014882(n+1)-A014881(n+1)]`
-/

namespace A016268.P2913374645889793903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014882 (n + 1) - A014881 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016268.P2913374645889793903

namespace A016268

/-- `Δ[A014882(n+1)-A014881(n+1)]` -/
def P2913374645889793903.Spec : Prop :=
  ∀ n, P2913374645889793903.a n = A016268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2913374645889793903.correct : P2913374645889793903.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016268] [A016268.P2913374645889793903.f1, A016268.P2913374645889793903.a, A016268.P13622500498115509029.a] [A014881, A014881.P17775345361805548799.a, A014882, A014882.P7900666385490449814.a]

end A016268

/-!
# A016269: Number of monotone Boolean functions of n variables with 2 mincuts. Also number of Sperner systems with 2 blocks.

The programs for A016269, the canonical program `A016269.P629723056826128420` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016269 has offset 0).

The definition of A016269 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016269.P13001406655123610083

`ogf(1/(1-9x+26x^2-24x^3))`
-/

namespace A016269.P13001406655123610083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -9, 26, -24] n

end

end A016269.P13001406655123610083

namespace A016269

/-- `ogf(1/(1-9x+26x^2-24x^3))` -/
def P13001406655123610083.Spec : Prop :=
  ∀ n, P13001406655123610083.a n = A016269 n

/-- Found by the tactic `generating_function`. -/
theorem P13001406655123610083.correct : P13001406655123610083.Spec := by
  sequence_tactic Tactics.generating_function [A016269] [A016269.P13001406655123610083.a, A016269.P629723056826128420.a] [] {numerator := [1], denominator := [1, -9, 26, -24], expansion := "program", features := ["zpow"]}

end A016269

/-! ## A016269.P629723056826128420

`2^(n+1)*(1+2^(n+2))-3^(n+2)`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016269

/-- `2^(n+1)*(1+2^(n+2))-3^(n+2)` -/
def P629723056826128420.Spec : Prop :=
  ∀ n, P629723056826128420.a n = A016269 n

theorem P629723056826128420.correct : P629723056826128420.Spec := by
  intro n
  simp only [A016269]

end A016269

/-! ## A016269.P16124929384614831335

`A006516(n+1)+3*a(n-1)` with `a(0)=1`
-/

namespace A016269.P16124929384614831335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006516 (n + 1) + 3 * a (n - 1)

end

end A016269.P16124929384614831335

namespace A016269

/-- `A006516(n+1)+3*a(n-1)` -/
def P16124929384614831335.Spec : Prop :=
  ∀ n, P16124929384614831335.a n = A016269 n

end A016269

/-! ## A016269.P8119300193631030296

`∑[A027650(n)]`
-/

namespace A016269.P8119300193631030296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027650 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016269.P8119300193631030296

namespace A016269

/-- `∑[A027650(n)]` -/
def P8119300193631030296.Spec : Prop :=
  ∀ n, P8119300193631030296.a n = A016269 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8119300193631030296.correct : P8119300193631030296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016269] [A016269.P8119300193631030296.f1, A016269.P8119300193631030296.a, A016269.P629723056826128420.a] [A027650, A027650.P18314882017031302540.a]

end A016269

/-! ## A016269.P17341592646157514165

`A038721(n+1)/2`
-/

namespace A016269.P17341592646157514165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038721 (n + 1) : ℚ) / 2

end

end A016269.P17341592646157514165

namespace A016269

/-- `A038721(n+1)/2` -/
def P17341592646157514165.Spec : Prop :=
  ∀ n, P17341592646157514165.a n = (A016269 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17341592646157514165.correct : P17341592646157514165.Spec := by
  sequence_tactic Tactics.unfold_references [A016269] [A016269.P17341592646157514165.a, A016269.P629723056826128420.a] [A038721, A038721.P7529972670454928615.a] {features := ["zpow"]}

end A016269

/-! ## A016269.P5848916809119653588

`Δ[A056473(2*(n+3))]`
-/

namespace A016269.P5848916809119653588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056473 (2 * (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016269.P5848916809119653588

namespace A016269

/-- `Δ[A056473(2*(n+3))]` -/
def P5848916809119653588.Spec : Prop :=
  ∀ n, P5848916809119653588.a n = A016269 n

end A016269

/-! ## A016269.P14413571333926384169

`Δ[A056510(2*n+5)]`
-/

namespace A016269.P14413571333926384169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056510 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016269.P14413571333926384169

namespace A016269

/-- `Δ[A056510(2*n+5)]` -/
def P14413571333926384169.Spec : Prop :=
  ∀ n, P14413571333926384169.a n = A016269 n

end A016269

/-! ## A016269.P14650081566958016569

`∑{#}[n+1, C(n+1, #)*A091344(#)]`
-/

namespace A016269.P14650081566958016569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A091344 k

end

end A016269.P14650081566958016569

namespace A016269

/-- `∑{#}[n+1, C(n+1, #)*A091344(#)]` -/
def P14650081566958016569.Spec : Prop :=
  ∀ n, P14650081566958016569.a n = A016269 n

end A016269

/-! ## A016269.P4413758660407309445

`∑[∑[A291002(n)-A291010(n)]]`
-/

namespace A016269.P4413758660407309445
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291002 n - A291010 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016269.P4413758660407309445

namespace A016269

/-- `∑[∑[A291002(n)-A291010(n)]]` -/
def P4413758660407309445.Spec : Prop :=
  ∀ n, P4413758660407309445.a n = A016269 n

end A016269

/-! ## A016269.P2097526907206879471

`∑[∑[A291010(n)-A291009(n)]]`
-/

namespace A016269.P2097526907206879471
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291010 n - A291009 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016269.P2097526907206879471

namespace A016269

/-- `∑[∑[A291010(n)-A291009(n)]]` -/
def P2097526907206879471.Spec : Prop :=
  ∀ n, P2097526907206879471.a n = A016269 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2097526907206879471.correct : P2097526907206879471.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016269] [A016269.P2097526907206879471.f2, A016269.P2097526907206879471.f1, A016269.P2097526907206879471.a, A016269.P629723056826128420.a] [A291009, A291009.P10886884581987463371.a, A291010, A291010.P17764415568857091039.a]

end A016269

/-! ## A016269.P6986731044771606519

`(A016208(n)+A000453(n+4))/2`
-/

namespace A016269.P6986731044771606519
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016208 n + A000453 (n + 4) : ℚ) / 2

end

end A016269.P6986731044771606519

namespace A016269

/-- `(A016208(n)+A000453(n+4))/2` -/
def P6986731044771606519.Spec : Prop :=
  ∀ n, P6986731044771606519.a n = (A016269 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6986731044771606519.correct : P6986731044771606519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016269] [A016269.P6986731044771606519.a, A016269.P629723056826128420.a] [A000453, A000453.P2227300644151805457.a, A016208, A016208.P12265354449877673901.a]

end A016269

/-! ## A016269.P4924946002901439836

`Δ[A032263(n+2)+A006095(n+1)]`
-/

namespace A016269.P4924946002901439836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032263 (n + 2) + A006095 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016269.P4924946002901439836

namespace A016269

/-- `Δ[A032263(n+2)+A006095(n+1)]` -/
def P4924946002901439836.Spec : Prop :=
  ∀ n, P4924946002901439836.a n = A016269 n

end A016269

/-! ## A016269.P15191603588507715989

`Δ[A032263(n+3)/3]`
-/

namespace A016269.P15191603588507715989
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032263 (n + 3) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016269.P15191603588507715989

namespace A016269

/-- `Δ[A032263(n+3)/3]` -/
def P15191603588507715989.Spec : Prop :=
  ∀ n, P15191603588507715989.a n = (A016269 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15191603588507715989.correct : P15191603588507715989.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016269] [A016269.P15191603588507715989.f1, A016269.P15191603588507715989.a, A016269.P629723056826128420.a] [A032263, A032263.P12576081667448150934.a]

end A016269

/-! ## A016269.P16052840303614718792

`A126643(n+1)%A126642(n+1)`
-/

namespace A016269.P16052840303614718792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A126643 (n + 1)) (A126642 (n + 1))

end

end A016269.P16052840303614718792

namespace A016269

/-- `A126643(n+1)%A126642(n+1)` -/
def P16052840303614718792.Spec : Prop :=
  ∀ n, P16052840303614718792.a n = A016269 n

end A016269

/-! ## A016269.P3714023452468051605

`A126718(n+1)%A126643(n+1)`
-/

namespace A016269.P3714023452468051605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A126718 (n + 1)) (A126643 (n + 1))

end

end A016269.P3714023452468051605

namespace A016269

/-- `A126718(n+1)%A126643(n+1)` -/
def P3714023452468051605.Spec : Prop :=
  ∀ n, P3714023452468051605.a n = A016269 n

end A016269

/-! ## A016269.P11801900684908427035

`(A126718(n+1)-A126642(n+1))/2`
-/

namespace A016269.P11801900684908427035
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126718 (n + 1) - A126642 (n + 1) : ℚ) / 2

end

end A016269.P11801900684908427035

namespace A016269

/-- `(A126718(n+1)-A126642(n+1))/2` -/
def P11801900684908427035.Spec : Prop :=
  ∀ n, P11801900684908427035.a n = (A016269 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11801900684908427035.correct : P11801900684908427035.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016269] [A016269.P11801900684908427035.a, A016269.P629723056826128420.a] [A126642, A126642.P15282125430874118244.a, A126718, A126718.P13969018438012484406.a]

end A016269

/-! ## A016269.P7551069275163100284

`A019333(n)/A000079(n)`
-/

namespace A016269.P7551069275163100284
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019333 n : ℚ) / (A000079 n : ℚ)

end

end A016269.P7551069275163100284

namespace A016269

/-- `A019333(n)/A000079(n)` -/
def P7551069275163100284.Spec : Prop :=
  ∀ n, P7551069275163100284.a n = (A016269 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7551069275163100284.correct : P7551069275163100284.Spec := by
  sequence_tactic Tactics.window7_closers_references [A016269] [A016269.P7551069275163100284.a, A016269.P629723056826128420.a] [A000079, A000079.P10855139691139572931.a, A019333, A019333.P15463991720174380794.a]

end A016269

/-!
# A016270: Inverse of 2261st cyclotomic polynomial.

The programs for A016270, there is no canonical definition to state claims against.
-/

/-! ## A016270.P2490313503840091016

`Δ[A351290(3*n+5)%A006337(n+1)]`
-/

namespace A016270.P2490313503840091016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A351290 (3 * n + 5)) (A006337 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016270.P2490313503840091016

/-! ## A016270.P1908842056517154053

`Δ[A286939(A051698(n)+A000045(n))]`
-/

namespace A016270.P1908842056517154053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286939 (A051698 n + A000045 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016270.P1908842056517154053

/-!
# A016271: Inverse of 2262nd cyclotomic polynomial.

The programs for A016271, there is no canonical definition to state claims against.
-/

/-! ## A016271.P7278049512834178797

`A015140(n)*A033999(n)`
-/

namespace A016271.P7278049512834178797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015140 n * A033999 n

end

end A016271.P7278049512834178797

/-! ## A016271.P15435130267705550705

`A015140(n)/A033999(A168205(n+1))`
-/

namespace A016271.P15435130267705550705
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015140 n : ℚ) / (A033999 (A168205 (n + 1)).toNat : ℚ)

end

end A016271.P15435130267705550705

/-! ## A016271.P7085596235384796172

`A015140(n)/A033999(n)^A004273(n+1)`
-/

namespace A016271.P7085596235384796172
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015140 n : ℚ) / (A033999 n : ℚ) ^ (A004273 (n + 1) : ℤ)

end

end A016271.P7085596235384796172

/-! ## A016271.P10990796988766167500

`A015140(n)/A033999(n)^A002181(n+2)`
-/

namespace A016271.P10990796988766167500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015140 n : ℚ) / (A033999 n : ℚ) ^ (A002181 (n + 2) : ℤ)

end

end A016271.P10990796988766167500

/-! ## A016271.P12528059697801541510

`A011652(A288657(n+1))`
-/

namespace A016271.P12528059697801541510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011652 (A288657 (n + 1)).toNat

end

end A016271.P12528059697801541510

/-!
# A016272: Inverse of 2263rd cyclotomic polynomial.

The programs for A016272, there is no canonical definition to state claims against.
-/

/-! ## A016272.P17635996806538539975

`A016210(A122987(n+1)-(n-1))`
-/

namespace A016272.P17635996806538539975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016210 (A122987 (n + 1) - ((n : ℤ) - 1)).toNat

end

end A016272.P17635996806538539975

/-! ## A016272.P9303286683075640818

`A016068(n-A334028(n))`
-/

namespace A016272.P9303286683075640818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016068 ((n : ℤ) - A334028 n).toNat

end

end A016272.P9303286683075640818

/-! ## A016272.P17838286573784350872

`A015952(A304681(n+1)-A327406(n+1))`
-/

namespace A016272.P17838286573784350872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015952 (A304681 (n + 1) - A327406 (n + 1)).toNat

end

end A016272.P17838286573784350872

/-! ## A016272.P14210705877002994808

`round(7/A108186(n))`
-/

namespace A016272.P14210705877002994808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (7 / (A108186 (n + 10) : ℚ))

end

end A016272.P14210705877002994808

/-! ## A016272.P4556809188633090860

`and(a(n-1), A394447(n))` with `a(0)=1`
-/

namespace A016272.P4556809188633090860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land (a (n - 1)) (A394447 n)

end

end A016272.P4556809188633090860

/-! ## A016272.P6214840943120528686

`C(n, lt[A200370(3*n+2), 20])`
-/

namespace A016272.P6214840943120528686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200370 (3 * n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  20

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A016272.P6214840943120528686

/-! ## A016272.P18365631752958824492

`C(n, A339629(round(sqrt(n))²+1)*n)`
-/

namespace A016272.P18365631752958824492
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (A339629 (SequenceMachineLib.roundAway (Real.sqrt (n : ℝ)) ^ 2 + 1).toNat * (n : ℤ)).toNat

end

end A016272.P18365631752958824492

/-! ## A016272.P16024333284442220612

`A016056(A091245(n+1))`
-/

namespace A016272.P16024333284442220612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016056 (A091245 (n + 1)).toNat

end

end A016272.P16024333284442220612

/-! ## A016272.P18374874524038416300

`A168182(A207901(n+1))`
-/

namespace A016272.P18374874524038416300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168182 (A207901 (n + 1)).toNat

end

end A016272.P18374874524038416300

/-! ## A016272.P17563556193399683395

`A386585(C(A000194(n), 6))`
-/

namespace A016272.P17563556193399683395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386585 (Nat.choose (A000194 n).toNat 6)

end

end A016272.P17563556193399683395

/-!
# A016273: Expansion of g.f. 1/((1-2x)(1-3x)(1-5x)).

The programs for A016273, the canonical program `A016273.P7529474171696526174` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016273 has offset 0).

The definition of A016273 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+31x^2-30x^3))` (program `A016273.P7529474171696526174`, by `A016273.P7529474171696526174.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016273.P7529474171696526174

`ogf(1/(1-10x+31x^2-30x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016273

/-- `ogf(1/(1-10x+31x^2-30x^3))` -/
def P7529474171696526174.Spec : Prop :=
  ∀ n, P7529474171696526174.a n = A016273 n

theorem P7529474171696526174.correct : P7529474171696526174.Spec := by
  intro n
  simp only [A016273]

end A016273

/-! ## A016273.P10556526844261981339

`(2^(n+3)+5^(n+2)-3^(n+3))/6`
-/

namespace A016273.P10556526844261981339
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ (n + 3) + 5 ^ (n + 2) : ℤ) - (3 ^ (n + 3) : ℤ) : ℚ) / 6

end

end A016273.P10556526844261981339

namespace A016273

/-- `(2^(n+3)+5^(n+2)-3^(n+3))/6` -/
def P10556526844261981339.Spec : Prop :=
  ∀ n, P10556526844261981339.a n = (A016273 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10556526844261981339.correct : P10556526844261981339.Spec := by
  sequence_tactic Tactics.generating_function [A016273] [A016273.P10556526844261981339.a, A016273.P7529474171696526174.a] [] {numerator := [1], denominator := [1, -10, 31, -30], expansion := "canonical", features := ["zpow"]}

end A016273

/-! ## A016273.P16484502482163297800

`8*a(n-1)-15*a(n-2)+2^n` with `a(0)=1, a(1)=10`
-/

namespace A016273.P16484502482163297800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  8 * a (n - 1) - 15 * a (n - 2) + (2 ^ n : ℤ)

end

end A016273.P16484502482163297800

namespace A016273

/-- `8*a(n-1)-15*a(n-2)+2^n` -/
def P16484502482163297800.Spec : Prop :=
  ∀ n, P16484502482163297800.a n = A016273 n

/-- Found by the tactic `generating_function`. -/
theorem P16484502482163297800.correct : P16484502482163297800.Spec := by
  sequence_tactic Tactics.generating_function [A016273] [A016273.P16484502482163297800.a, A016273.P7529474171696526174.a] [] {numerator := [1], denominator := [1, -10, 31, -30], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016273

/-! ## A016273.P14940962764813365275

`∑{#}[n, C(n, #)*A171480(#)]`
-/

namespace A016273.P14940962764813365275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A171480 k

end

end A016273.P14940962764813365275

namespace A016273

/-- `∑{#}[n, C(n, #)*A171480(#)]` -/
def P14940962764813365275.Spec : Prop :=
  ∀ n, P14940962764813365275.a n = A016273 n

end A016273

/-! ## A016273.P10322710190965576331

`A005059(n+1)+2*a(n-1)` with `a(0)=1`
-/

namespace A016273.P10322710190965576331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A005059 (n + 1) + 2 * a (n - 1)

end

end A016273.P10322710190965576331

namespace A016273

/-- `A005059(n+1)+2*a(n-1)` -/
def P10322710190965576331.Spec : Prop :=
  ∀ n, P10322710190965576331.a n = A016273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10322710190965576331.correct : P10322710190965576331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016273] [A016273.P10322710190965576331.a, A016273.P7529474171696526174.a] [A005059, A005059.P6285211703840618083.a]

end A016273

/-! ## A016273.P182329732631604558

`A001047(n+1)+5*a(n-1)` with `a(0)=1`
-/

namespace A016273.P182329732631604558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001047 (n + 1) + 5 * a (n - 1)

end

end A016273.P182329732631604558

namespace A016273

/-- `A001047(n+1)+5*a(n-1)` -/
def P182329732631604558.Spec : Prop :=
  ∀ n, P182329732631604558.a n = A016273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P182329732631604558.correct : P182329732631604558.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016273] [A016273.P182329732631604558.a, A016273.P7529474171696526174.a] [A001047, A001047.P13659031121335709313.a]

end A016273

/-! ## A016273.P1900531400630130644

`A016209(n)+A016209(n)-A016198(n)`
-/

namespace A016273.P1900531400630130644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016209 n + (A016209 n - A016198 n)

end

end A016273.P1900531400630130644

namespace A016273

/-- `A016209(n)+A016209(n)-A016198(n)` -/
def P1900531400630130644.Spec : Prop :=
  ∀ n, P1900531400630130644.a n = A016273 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1900531400630130644.correct : P1900531400630130644.Spec := by
  sequence_tactic Tactics.common_recurrence [A016273] [A016273.P1900531400630130644.a, A016273.P7529474171696526174.a] [A016198, A016198.P4926417984542034305.a, A016209, A016209.P3978607685772921139.a] {expansion := "canonical", numerator := [1], denominator := [1, -10, 31, -30], common := [1, -18, 128, -458, 867, -820, 300], part := [1, -18, 128, -458, 867, -820, 300], cofactor := [1, -8, 17, -10], base := 6, partial_sum := 0, terms := [[[1], [1, -8, 17, -10], [1, -10, 31, -30], 0, 0, []], [[1], [1, -9, 23, -15], [1, -9, 24, -20], 0, 0, []]]}

end A016273

/-! ## A016273.P8883489112054912027

`A099621(n+1)+A099622(n+1)-A094705(n+1)`
-/

namespace A016273.P8883489112054912027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099621 (n + 1) + (A099622 (n + 1) - A094705 (n + 1))

end

end A016273.P8883489112054912027

namespace A016273

/-- `A099621(n+1)+A099622(n+1)-A094705(n+1)` -/
def P8883489112054912027.Spec : Prop :=
  ∀ n, P8883489112054912027.a n = A016273 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8883489112054912027.correct : P8883489112054912027.Spec := by
  sequence_tactic Tactics.common_recurrence [A016273] [A016273.P8883489112054912027.a, A016273.P7529474171696526174.a] [A094705, A094705.P6205004324361361156.a, A099621, A099621.P16145661402150636597.a, A099622, A099622.P3607902079564970212.a] {expansion := "canonical", numerator := [1], denominator := [1, -10, 31, -30], common := [1, -20, 161, -648, 1231, -316, -2557, 2952, 972, -2160], part := [1, -20, 161, -648, 1231, -316, -2557, 2952, 972, -2160], cofactor := [1, -10, 30, -8, -79, 42, 72], base := 9, partial_sum := 0, terms := [[[0, 0, 0], [1, -4, 1, 6], [1, -16, 96, -254, 215, 222, -360], 1, 0, [3, 1, 2, 3]], [[0, 0, 0], [1, -6, 5, 12], [1, -14, 72, -158, 91, 156, -180], 1, 0, [3, 1, 2, 3]], [[0, 0, 0], [1, -8, 11, 20], [1, -12, 54, -104, 45, 108, -108], 1, 0, [3, 1, 2, 3]]]}

end A016273

/-! ## A016273.P16683041278012017566

`Δ[A016209(n)-A016198(n)]`
-/

namespace A016273.P16683041278012017566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016209 n - A016198 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016273.P16683041278012017566

namespace A016273

/-- `Δ[A016209(n)-A016198(n)]` -/
def P16683041278012017566.Spec : Prop :=
  ∀ n, P16683041278012017566.a n = A016273 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16683041278012017566.correct : P16683041278012017566.Spec := by
  sequence_tactic Tactics.common_recurrence [A016273] [A016273.P16683041278012017566.f1, A016273.P16683041278012017566.a, A016273.P7529474171696526174.a] [A016198, A016198.P4926417984542034305.a, A016209, A016209.P3978607685772921139.a] {expansion := "canonical", numerator := [1], denominator := [1, -10, 31, -30], common := [1, -18, 128, -458, 867, -820, 300], part := [1, -18, 128, -458, 867, -820, 300], cofactor := [1, -8, 17, -10], base := 6, partial_sum := 0, terms := [[[1], [1, -8, 17, -10], [1, -10, 31, -30], 0, 0, []], [[1], [1, -8, 17, -10], [1, -10, 31, -30], 1, 0, []], [[1], [1, -9, 23, -15], [1, -9, 24, -20], 0, 0, []], [[1], [1, -9, 23, -15], [1, -9, 24, -20], 1, 0, []]]}

end A016273

/-! ## A016273.P13359586836476172693

`A005059(n+2)-A016127(n+1)`
-/

namespace A016273.P13359586836476172693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005059 (n + 2) - A016127 (n + 1)

end

end A016273.P13359586836476172693

namespace A016273

/-- `A005059(n+2)-A016127(n+1)` -/
def P13359586836476172693.Spec : Prop :=
  ∀ n, P13359586836476172693.a n = A016273 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13359586836476172693.correct : P13359586836476172693.Spec := by
  sequence_tactic Tactics.common_recurrence [A016273] [A016273.P13359586836476172693.a, A016273.P7529474171696526174.a] [A005059, A005059.P6285211703840618083.a, A016127, A016127.P11311616760606984199.a] {expansion := "canonical", numerator := [1], denominator := [1, -10, 31, -30], common := [1, -10, 31, -30], part := [1, -10, 31, -30], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0], [1, -8, 15], [1, -2], 2, 0, [2, 1, 2]], [[1], [1, -7, 10], [1, -3], 1, 0, []]]}

end A016273

/-!
# A016274: Numbers k where the fractional part of tan(k) decreases monotonically to 0.

The programs for A016274, there is no canonical definition to state claims against.
-/

/-! ## A016274.P10884039651211789308

`record[gcd(A055635(n+1), A317685(n))]`
-/

namespace A016274.P10884039651211789308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A055635 (n + 1)) (A317685 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016274.P10884039651211789308

/-! ## A016274.P12073462402123653172

`A002266(A176682(2*n+1)+A161798(n))`
-/

namespace A016274.P12073462402123653172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (A176682 (2 * n + 1) + A161798 n).toNat

end

end A016274.P12073462402123653172

/-!
# A016275: Inverse of 2266th cyclotomic polynomial.

The programs for A016275, there is no canonical definition to state claims against.
-/

/-! ## A016275.P6275036645857476352

`(-1)^n*A015142(n)`
-/

namespace A016275.P6275036645857476352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A015142 n

end

end A016275.P6275036645857476352

/-! ## A016275.P13911387732049718343

`A015142(n)*A033999(n)`
-/

namespace A016275.P13911387732049718343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015142 n * A033999 n

end

end A016275.P13911387732049718343

/-! ## A016275.P13143853457859699281

`A056594(A017377(n)-A015142(n))`
-/

namespace A016275.P13143853457859699281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A017377 n - A015142 n).toNat

end

end A016275.P13143853457859699281

/-! ## A016275.P6744875174717093547

`(A377191(n-1)-1)*a(n-1)` with `a(0)=1`
-/

namespace A016275.P6744875174717093547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (A377191 (n - 1) - 1) * a (n - 1)

end

end A016275.P6744875174717093547

/-! ## A016275.P508826608362850048

`(C(A179932(n+1), 4)-1)*a(n-1)` with `a(0)=1`
-/

namespace A016275.P508826608362850048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((Nat.choose (A179932 (n + 1)).toNat 4 : ℤ) - 1) * a (n - 1)

end

end A016275.P508826608362850048

/-! ## A016275.P18439328145633456646

`A008683(A330008(2*n+5))*a(n-1)` with `a(0)=1`
-/

namespace A016275.P18439328145633456646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008683 (A330008 (2 * n + 5)).toNat * a (n - 1)

end

end A016275.P18439328145633456646

/-! ## A016275.P7733056596480267430

`A016126(A000700(n))*A016143(n)`
-/

namespace A016275.P7733056596480267430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016126 (A000700 n).toNat * A016143 n

end

end A016275.P7733056596480267430

/-! ## A016275.P12476794313757547950

`A015076(n)*A033999(n)*A016126(A000700(n))`
-/

namespace A016275.P12476794313757547950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015076 n * A033999 n * A016126 (A000700 n).toNat

end

end A016275.P12476794313757547950

/-!
# A016276: Expansion of 1/((1-2x)(1-3x)(1-7x)).

The programs for A016276, the canonical program `A016276.P12987353142247608090` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016276 has offset 0).

The definition of A016276 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-12x+41x^2-42x^3))` (program `A016276.P12987353142247608090`, by `A016276.P12987353142247608090.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016276.P12987353142247608090

`ogf(1/(1-12x+41x^2-42x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016276

/-- `ogf(1/(1-12x+41x^2-42x^3))` -/
def P12987353142247608090.Spec : Prop :=
  ∀ n, P12987353142247608090.a n = A016276 n

theorem P12987353142247608090.correct : P12987353142247608090.Spec := by
  intro n
  simp only [A016276]

end A016276

/-! ## A016276.P7989410940148495998

`10*a(n-1)-21*a(n-2)+2^n` with `a(0)=1, a(1)=12`
-/

namespace A016276.P7989410940148495998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  10 * a (n - 1) - 21 * a (n - 2) + (2 ^ n : ℤ)

end

end A016276.P7989410940148495998

namespace A016276

/-- `10*a(n-1)-21*a(n-2)+2^n` -/
def P7989410940148495998.Spec : Prop :=
  ∀ n, P7989410940148495998.a n = A016276 n

/-- Found by the tactic `generating_function`. -/
theorem P7989410940148495998.correct : P7989410940148495998.Spec := by
  sequence_tactic Tactics.generating_function [A016276] [A016276.P7989410940148495998.a, A016276.P12987353142247608090.a] [] {numerator := [1], denominator := [1, -12, 41, -42], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016276

/-! ## A016276.P10142660405341881070

`4*2^n/5-9*3^n/4+49*7^n/20`
-/

namespace A016276.P10142660405341881070
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * 2 ^ n : ℚ) / 5 - (9 * 3 ^ n : ℚ) / 4 + (49 * 7 ^ n : ℚ) / 20

end

end A016276.P10142660405341881070

namespace A016276

/-- `4*2^n/5-9*3^n/4+49*7^n/20` -/
def P10142660405341881070.Spec : Prop :=
  ∀ n, P10142660405341881070.a n = (A016276 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10142660405341881070.correct : P10142660405341881070.Spec := by
  sequence_tactic Tactics.generating_function [A016276] [A016276.P10142660405341881070.a, A016276.P12987353142247608090.a] [] {numerator := [1], denominator := [1, -12, 41, -42], expansion := "canonical", features := []}

end A016276

/-! ## A016276.P9906790884295807785

`Δ[A016212(n)-A016201(n)]`
-/

namespace A016276.P9906790884295807785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016212 n - A016201 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016276.P9906790884295807785

namespace A016276

/-- `Δ[A016212(n)-A016201(n)]` -/
def P9906790884295807785.Spec : Prop :=
  ∀ n, P9906790884295807785.a n = A016276 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9906790884295807785.correct : P9906790884295807785.Spec := by
  sequence_tactic Tactics.common_recurrence [A016276] [A016276.P9906790884295807785.f1, A016276.P9906790884295807785.a, A016276.P12987353142247608090.a] [A016201, A016201.P10001800118573744383.a, A016212, A016212.P2905293140480455599.a] {expansion := "canonical", numerator := [1], denominator := [1, -12, 41, -42], common := [1, -22, 184, -742, 1531, -1540, 588], part := [1, -22, 184, -742, 1531, -1540, 588], cofactor := [1, -10, 23, -14], base := 6, partial_sum := 0, terms := [[[1], [1, -10, 23, -14], [1, -12, 41, -42], 0, 0, []], [[1], [1, -10, 23, -14], [1, -12, 41, -42], 1, 0, []], [[1], [1, -11, 31, -21], [1, -11, 32, -28], 0, 0, []], [[1], [1, -11, 31, -21], [1, -11, 32, -28], 1, 0, []]]}

end A016276

/-! ## A016276.P16656268662563403921

`(A016212(n)+A016212(n+1)-A016201(n+1))/2`
-/

namespace A016276.P16656268662563403921
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016212 n + (A016212 (n + 1) - A016201 (n + 1)) : ℚ) / 2

end

end A016276.P16656268662563403921

namespace A016276

/-- `(A016212(n)+A016212(n+1)-A016201(n+1))/2` -/
def P16656268662563403921.Spec : Prop :=
  ∀ n, P16656268662563403921.a n = (A016276 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16656268662563403921.correct : P16656268662563403921.Spec := by
  sequence_tactic Tactics.common_recurrence [A016276] [A016276.P16656268662563403921.a, A016276.P12987353142247608090.a] [A016201, A016201.P10001800118573744383.a, A016212, A016212.P2905293140480455599.a] {expansion := "canonical", numerator := [1], denominator := [1, -12, 41, -42], common := [1, -22, 184, -742, 1531, -1540, 588], part := [1, -22, 184, -742, 1531, -1540, 588], cofactor := [1, -10, 23, -14], base := 6, partial_sum := 0, terms := [[[1], [1, -10, 23, -14], [1, -12, 41, -42], 1, 0, []], [[1], [1, -11, 31, -21], [1, -11, 32, -28], 0, 0, []], [[1], [1, -11, 31, -21], [1, -11, 32, -28], 1, 0, []]]}

end A016276

/-!
# A016277: Expansion of 1/((1-2x)(1-3x)(1-8x)).

The programs for A016277, the canonical program `A016277.P16052130479154128871` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016277 has offset 0).

The definition of A016277 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-13x+46x^2-48x^3))` (program `A016277.P16052130479154128871`, by `A016277.P16052130479154128871.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016277.P16052130479154128871

`ogf(1/(1-13x+46x^2-48x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016277

/-- `ogf(1/(1-13x+46x^2-48x^3))` -/
def P16052130479154128871.Spec : Prop :=
  ∀ n, P16052130479154128871.a n = A016277 n

theorem P16052130479154128871.correct : P16052130479154128871.Spec := by
  intro n
  simp only [A016277]

end A016277

/-! ## A016277.P617245277307540597

`11*a(n-1)-24*a(n-2)+2^n` with `a(0)=1, a(1)=13`
-/

namespace A016277.P617245277307540597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13] fun n a =>
  11 * a (n - 1) - 24 * a (n - 2) + (2 ^ n : ℤ)

end

end A016277.P617245277307540597

namespace A016277

/-- `11*a(n-1)-24*a(n-2)+2^n` -/
def P617245277307540597.Spec : Prop :=
  ∀ n, P617245277307540597.a n = A016277 n

/-- Found by the tactic `generating_function`. -/
theorem P617245277307540597.correct : P617245277307540597.Spec := by
  sequence_tactic Tactics.generating_function [A016277] [A016277.P617245277307540597.a, A016277.P16052130479154128871.a] [] {numerator := [1], denominator := [1, -13, 46, -48], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016277

/-! ## A016277.P1687595482440592036

`2*2^n/3-9*3^n/5+32*8^n/15`
-/

namespace A016277.P1687595482440592036
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * 2 ^ n : ℚ) / 3 - (9 * 3 ^ n : ℚ) / 5 + (32 * 8 ^ n : ℚ) / 15

end

end A016277.P1687595482440592036

namespace A016277

/-- `2*2^n/3-9*3^n/5+32*8^n/15` -/
def P1687595482440592036.Spec : Prop :=
  ∀ n, P1687595482440592036.a n = (A016277 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1687595482440592036.correct : P1687595482440592036.Spec := by
  sequence_tactic Tactics.generating_function [A016277] [A016277.P1687595482440592036.a, A016277.P16052130479154128871.a] [] {numerator := [1], denominator := [1, -13, 46, -48], expansion := "canonical", features := []}

end A016277

/-! ## A016277.P15786958496312700565

`(A025467(n)+A016269(n))/2`
-/

namespace A016277.P15786958496312700565
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025467 n + A016269 n : ℚ) / 2

end

end A016277.P15786958496312700565

namespace A016277

/-- `(A025467(n)+A016269(n))/2` -/
def P15786958496312700565.Spec : Prop :=
  ∀ n, P15786958496312700565.a n = (A016277 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15786958496312700565.correct : P15786958496312700565.Spec := by
  sequence_tactic Tactics.common_recurrence [A016277] [A016277.P15786958496312700565.a, A016277.P16052130479154128871.a] [A016269, A016269.P629723056826128420.a, A025467, A025467.P9708826209833724043.a] {expansion := "canonical", numerator := [1], denominator := [1, -13, 46, -48], common := [1, -30, 365, -2336, 8532, -17872, 19968, -9216], part := [1, -30, 365, -2336, 8532, -17872, 19968, -9216], cofactor := [1, -17, 98, -232, 192], base := 7, partial_sum := 0, terms := [[[1], [1, -17, 98, -232, 192], [1, -13, 46, -48], 0, 0, []]]}

end A016277

/-! ## A016277.P11095992758461372562

`Δ[A016214(n)-A016203(n)]`
-/

namespace A016277.P11095992758461372562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016214 n - A016203 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016277.P11095992758461372562

namespace A016277

/-- `Δ[A016214(n)-A016203(n)]` -/
def P11095992758461372562.Spec : Prop :=
  ∀ n, P11095992758461372562.a n = A016277 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11095992758461372562.correct : P11095992758461372562.Spec := by
  sequence_tactic Tactics.common_recurrence [A016277] [A016277.P11095992758461372562.f1, A016277.P11095992758461372562.a, A016277.P16052130479154128871.a] [A016203, A016203.P7126407393667645327.a, A016214, A016214.P5556812510382951738.a] {expansion := "canonical", numerator := [1], denominator := [1, -13, 46, -48], common := [1, -24, 215, -908, 1932, -1984, 768], part := [1, -24, 215, -908, 1932, -1984, 768], cofactor := [1, -11, 26, -16], base := 6, partial_sum := 0, terms := [[[1], [1, -11, 26, -16], [1, -13, 46, -48], 0, 0, []], [[1], [1, -11, 26, -16], [1, -13, 46, -48], 1, 0, []], [[1], [1, -12, 35, -24], [1, -12, 36, -32], 0, 0, []], [[1], [1, -12, 35, -24], [1, -12, 36, -32], 1, 0, []]]}

end A016277

/-!
# A016278: Expansion of g.f. 1/((1-2x)(1-3x)(1-9x)).

The programs for A016278, the canonical program `A016278.P17667329446787708800` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016278 has offset 0).

The definition of A016278 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+51x^2-54x^3))` (program `A016278.P17667329446787708800`, by `A016278.P17667329446787708800.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016278.P17667329446787708800

`ogf(1/(1-14x+51x^2-54x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016278

/-- `ogf(1/(1-14x+51x^2-54x^3))` -/
def P17667329446787708800.Spec : Prop :=
  ∀ n, P17667329446787708800.a n = A016278 n

theorem P17667329446787708800.correct : P17667329446787708800.Spec := by
  intro n
  simp only [A016278]

end A016278

/-! ## A016278.P4141200260468694315

`14*a(n-1)-51*a(n-2)+54*a(n-3)` with `a(0)=1, a(1)=14, a(2)=145`
-/

namespace A016278.P4141200260468694315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14, 145] fun n a =>
  14 * a (n - 1) - 51 * a (n - 2) + 54 * a (n - 3)

end

end A016278.P4141200260468694315

namespace A016278

/-- `14*a(n-1)-51*a(n-2)+54*a(n-3)` -/
def P4141200260468694315.Spec : Prop :=
  ∀ n, P4141200260468694315.a n = A016278 n

/-- Found by the tactic `generating_function`. -/
theorem P4141200260468694315.correct : P4141200260468694315.Spec := by
  sequence_tactic Tactics.generating_function [A016278] [A016278.P4141200260468694315.a, A016278.P17667329446787708800.a] [] {numerator := [1], denominator := [1, -14, 51, -54], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A016278

/-! ## A016278.P9044791253088092818

`2*a(n-1)+3^n*∑[3^n]` with `a(0)=1`
-/

namespace A016278.P9044791253088092818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + 3 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016278.P9044791253088092818

namespace A016278

/-- `2*a(n-1)+3^n*∑[3^n]` -/
def P9044791253088092818.Spec : Prop :=
  ∀ n, (P9044791253088092818.a n : ℤ) = A016278 n

/-- Found by the tactic `generating_function`. -/
theorem P9044791253088092818.correct : P9044791253088092818.Spec := by
  sequence_tactic Tactics.generating_function [A016278] [A016278.P9044791253088092818.f1, A016278.P9044791253088092818.a, A016278.P17667329446787708800.a] [] {numerator := [1], denominator := [1, -14, 51, -54], expansion := "canonical", seeds := 1, shifts := [1], features := ["sum"]}

end A016278

/-! ## A016278.P14557362245935277965

`A016142(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016278.P14557362245935277965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016142 n + 2 * a (n - 1)

end

end A016278.P14557362245935277965

namespace A016278

/-- `A016142(n)+2*a(n-1)` -/
def P14557362245935277965.Spec : Prop :=
  ∀ n, P14557362245935277965.a n = A016278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14557362245935277965.correct : P14557362245935277965.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016278] [A016278.P14557362245935277965.a, A016278.P17667329446787708800.a] [A016142, A016142.P2605436109561722732.a]

end A016278

/-! ## A016278.P4156867334598799257

`A016133(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A016278.P4156867334598799257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016133 n + 3 * a (n - 1)

end

end A016278.P4156867334598799257

namespace A016278

/-- `A016133(n)+3*a(n-1)` -/
def P4156867334598799257.Spec : Prop :=
  ∀ n, P4156867334598799257.a n = A016278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4156867334598799257.correct : P4156867334598799257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016278] [A016278.P4156867334598799257.a, A016278.P17667329446787708800.a] [A016133, A016133.P5590822613162043042.a]

end A016278

/-! ## A016278.P11243632446827378025

`A001047(n+1)+9*a(n-1)` with `a(0)=1`
-/

namespace A016278.P11243632446827378025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001047 (n + 1) + 9 * a (n - 1)

end

end A016278.P11243632446827378025

namespace A016278

/-- `A001047(n+1)+9*a(n-1)` -/
def P11243632446827378025.Spec : Prop :=
  ∀ n, P11243632446827378025.a n = A016278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11243632446827378025.correct : P11243632446827378025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016278] [A016278.P11243632446827378025.a, A016278.P17667329446787708800.a] [A001047, A001047.P13659031121335709313.a]

end A016278

/-! ## A016278.P10319491113826713677

`A016142(n+1)-A016133(n+1)`
-/

namespace A016278.P10319491113826713677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016142 (n + 1) - A016133 (n + 1)

end

end A016278.P10319491113826713677

namespace A016278

/-- `A016142(n+1)-A016133(n+1)` -/
def P10319491113826713677.Spec : Prop :=
  ∀ n, P10319491113826713677.a n = A016278 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10319491113826713677.correct : P10319491113826713677.Spec := by
  sequence_tactic Tactics.common_recurrence [A016278] [A016278.P10319491113826713677.a, A016278.P17667329446787708800.a] [A016133, A016133.P5590822613162043042.a, A016142, A016142.P2605436109561722732.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 51, -54], common := [1, -14, 51, -54], part := [1, -14, 51, -54], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1], [1, -11, 18], [1, -3], 1, 0, []], [[1], [1, -12, 27], [1, -2], 1, 0, []]]}

end A016278

/-!
# A016279: Expansion of 1/((1-2x)(1-3x)(1-10x)).

The programs for A016279, the canonical program `A016279.P18218203448534516739` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016279 has offset 0).

The definition of A016279 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+56x^2-60x^3))` (program `A016279.P18218203448534516739`, by `A016279.P18218203448534516739.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016279.P18218203448534516739

`ogf(1/(1-15x+56x^2-60x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016279

/-- `ogf(1/(1-15x+56x^2-60x^3))` -/
def P18218203448534516739.Spec : Prop :=
  ∀ n, P18218203448534516739.a n = A016279 n

theorem P18218203448534516739.correct : P18218203448534516739.Spec := by
  intro n
  simp only [A016279]

end A016279

/-! ## A016279.P14616873308467691903

`15*a(n-1)-56*a(n-2)+60*a(n-3)` with `a(0)=1, a(1)=15, a(2)=169`
-/

namespace A016279.P14616873308467691903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15, 169] fun n a =>
  15 * a (n - 1) - 56 * a (n - 2) + 60 * a (n - 3)

end

end A016279.P14616873308467691903

namespace A016279

/-- `15*a(n-1)-56*a(n-2)+60*a(n-3)` -/
def P14616873308467691903.Spec : Prop :=
  ∀ n, P14616873308467691903.a n = A016279 n

/-- Found by the tactic `generating_function`. -/
theorem P14616873308467691903.correct : P14616873308467691903.Spec := by
  sequence_tactic Tactics.generating_function [A016279] [A016279.P14616873308467691903.a, A016279.P18218203448534516739.a] [] {numerator := [1], denominator := [1, -15, 56, -60], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A016279

/-! ## A016279.P14925494328066806294

`2^n/2-9*3^n/7+25*10^n/14`
-/

namespace A016279.P14925494328066806294
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) / 2 - (9 * 3 ^ n : ℚ) / 7 + (25 * 10 ^ n : ℚ) / 14

end

end A016279.P14925494328066806294

namespace A016279

/-- `2^n/2-9*3^n/7+25*10^n/14` -/
def P14925494328066806294.Spec : Prop :=
  ∀ n, P14925494328066806294.a n = (A016279 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14925494328066806294.correct : P14925494328066806294.Spec := by
  sequence_tactic Tactics.generating_function [A016279] [A016279.P14925494328066806294.a, A016279.P18218203448534516739.a] [] {numerator := [1], denominator := [1, -15, 56, -60], expansion := "canonical", features := []}

end A016279

/-! ## A016279.P12318558575194162584

`∑[A027649(n)+10*a(n-1)]` with `a(0)=1`
-/

namespace A016279.P12318558575194162584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A027649 n + 10 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016279.P12318558575194162584

namespace A016279

/-- `∑[A027649(n)+10*a(n-1)]` -/
def P12318558575194162584.Spec : Prop :=
  ∀ n, P12318558575194162584.a n = A016279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12318558575194162584.correct : P12318558575194162584.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016279] [A016279.P12318558575194162584.f1, A016279.P12318558575194162584.a, A016279.P18218203448534516739.a] [A027649, A027649.P2434933350896167885.a]

end A016279

/-! ## A016279.P6305525714898803822

`(A021049(n)+A016215(n))/2`
-/

namespace A016279.P6305525714898803822
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021049 n + A016215 n : ℚ) / 2

end

end A016279.P6305525714898803822

namespace A016279

/-- `(A021049(n)+A016215(n))/2` -/
def P6305525714898803822.Spec : Prop :=
  ∀ n, P6305525714898803822.a n = (A016279 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P6305525714898803822.correct : P6305525714898803822.Spec := by
  sequence_tactic Tactics.common_recurrence [A016279] [A016279.P6305525714898803822.a, A016279.P18218203448534516739.a] [A016215, A016215.P9365550559352683158.a, A021049, A021049.P12472805449362523376.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 56, -60], common := [1, -29, 309, -1519, 3698, -4260, 1800], part := [1, -29, 309, -1519, 3698, -4260, 1800], cofactor := [1, -14, 43, -30], base := 6, partial_sum := 0, terms := [[[1], [1, -14, 43, -30], [1, -15, 56, -60], 0, 0, []], [[1], [1, -16, 71, -116, 60], [1, -13, 30], 0, 0, []]]}

end A016279

/-! ## A016279.P8718281364091910320

`Δ[A016215(n)-A016205(n)]`
-/

namespace A016279.P8718281364091910320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016215 n - A016205 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016279.P8718281364091910320

namespace A016279

/-- `Δ[A016215(n)-A016205(n)]` -/
def P8718281364091910320.Spec : Prop :=
  ∀ n, P8718281364091910320.a n = A016279 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8718281364091910320.correct : P8718281364091910320.Spec := by
  sequence_tactic Tactics.common_recurrence [A016279] [A016279.P8718281364091910320.f1, A016279.P8718281364091910320.a, A016279.P18218203448534516739.a] [A016205, A016205.P10468132449793103415.a, A016215, A016215.P9365550559352683158.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 56, -60], common := [1, -28, 283, -1288, 2872, -3040, 1200], part := [1, -28, 283, -1288, 2872, -3040, 1200], cofactor := [1, -13, 32, -20], base := 6, partial_sum := 0, terms := [[[1], [1, -13, 32, -20], [1, -15, 56, -60], 0, 0, []], [[1], [1, -13, 32, -20], [1, -15, 56, -60], 1, 0, []], [[1], [1, -14, 43, -30], [1, -14, 44, -40], 0, 0, []], [[1], [1, -14, 43, -30], [1, -14, 44, -40], 1, 0, []]]}

end A016279

/-! ## A016279.P13170175567997350078

`Δ[A016215(n)-∑[A016134(n)]]`
-/

namespace A016279.P13170175567997350078
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016134 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016215 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016279.P13170175567997350078

namespace A016279

/-- `Δ[A016215(n)-∑[A016134(n)]]` -/
def P13170175567997350078.Spec : Prop :=
  ∀ n, P13170175567997350078.a n = A016279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13170175567997350078.correct : P13170175567997350078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016279] [A016279.P13170175567997350078.f2, A016279.P13170175567997350078.f1, A016279.P13170175567997350078.a, A016279.P18218203448534516739.a] [A016134, A016134.P6392671410781912586.a, A016215, A016215.P9365550559352683158.a]

end A016279

/-!
# A016280: Expansion of 1/((1-2x)(1-3x)(1-11x)).

The programs for A016280, the canonical program `A016280.P5252343045995162919` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016280 has offset 0).

The definition of A016280 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+61x^2-66x^3))` (program `A016280.P5252343045995162919`, by `A016280.P5252343045995162919.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016280.P5252343045995162919

`ogf(1/(1-16x+61x^2-66x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016280

/-- `ogf(1/(1-16x+61x^2-66x^3))` -/
def P5252343045995162919.Spec : Prop :=
  ∀ n, P5252343045995162919.a n = A016280 n

theorem P5252343045995162919.correct : P5252343045995162919.Spec := by
  intro n
  simp only [A016280]

end A016280

/-! ## A016280.P5751178886915315157

`16*a(n-1)-61*a(n-2)+66*a(n-3)` with `a(0)=1, a(1)=16, a(2)=195`
-/

namespace A016280.P5751178886915315157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16, 195] fun n a =>
  16 * a (n - 1) - 61 * a (n - 2) + 66 * a (n - 3)

end

end A016280.P5751178886915315157

namespace A016280

/-- `16*a(n-1)-61*a(n-2)+66*a(n-3)` -/
def P5751178886915315157.Spec : Prop :=
  ∀ n, P5751178886915315157.a n = A016280 n

/-- Found by the tactic `generating_function`. -/
theorem P5751178886915315157.correct : P5751178886915315157.Spec := by
  sequence_tactic Tactics.generating_function [A016280] [A016280.P5751178886915315157.a, A016280.P5252343045995162919.a] [] {numerator := [1], denominator := [1, -16, 61, -66], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A016280

/-! ## A016280.P8977964348234686214

`4*2^n/9-9*3^n/8+121*11^n/72`
-/

namespace A016280.P8977964348234686214
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * 2 ^ n : ℚ) / 9 - (9 * 3 ^ n : ℚ) / 8 + (121 * 11 ^ n : ℚ) / 72

end

end A016280.P8977964348234686214

namespace A016280

/-- `4*2^n/9-9*3^n/8+121*11^n/72` -/
def P8977964348234686214.Spec : Prop :=
  ∀ n, P8977964348234686214.a n = (A016280 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8977964348234686214.correct : P8977964348234686214.Spec := by
  sequence_tactic Tactics.generating_function [A016280] [A016280.P8977964348234686214.a, A016280.P5252343045995162919.a] [] {numerator := [1], denominator := [1, -16, 61, -66], expansion := "canonical", features := []}

end A016280

/-! ## A016280.P3232515062785309852

`3^(n+1)-2^(n+1)+11*a(n-1)` with `a(0)=1`
-/

namespace A016280.P3232515062785309852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 11 * a (n - 1)

end

end A016280.P3232515062785309852

namespace A016280

/-- `3^(n+1)-2^(n+1)+11*a(n-1)` -/
def P3232515062785309852.Spec : Prop :=
  ∀ n, P3232515062785309852.a n = A016280 n

/-- Found by the tactic `generating_function`. -/
theorem P3232515062785309852.correct : P3232515062785309852.Spec := by
  sequence_tactic Tactics.generating_function [A016280] [A016280.P3232515062785309852.a, A016280.P5252343045995162919.a] [] {numerator := [1], denominator := [1, -16, 61, -66], expansion := "canonical", seeds := 1, shifts := [1], features := ["zpow"]}

end A016280

/-! ## A016280.P14968597934628380703

`Δ[A016216(n)-A016206(n)]`
-/

namespace A016280.P14968597934628380703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016216 n - A016206 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016280.P14968597934628380703

namespace A016280

/-- `Δ[A016216(n)-A016206(n)]` -/
def P14968597934628380703.Spec : Prop :=
  ∀ n, P14968597934628380703.a n = A016280 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14968597934628380703.correct : P14968597934628380703.Spec := by
  sequence_tactic Tactics.common_recurrence [A016280] [A016280.P14968597934628380703.f1, A016280.P14968597934628380703.a, A016280.P5252343045995162919.a] [A016206, A016206.P1387093161979373157.a, A016216, A016216.P16162817680465499595.a] {expansion := "canonical", numerator := [1], denominator := [1, -16, 61, -66], common := [1, -30, 320, -1502, 3411, -3652, 1452], part := [1, -30, 320, -1502, 3411, -3652, 1452], cofactor := [1, -14, 35, -22], base := 6, partial_sum := 0, terms := [[[1], [1, -14, 35, -22], [1, -16, 61, -66], 0, 0, []], [[1], [1, -14, 35, -22], [1, -16, 61, -66], 1, 0, []], [[1], [1, -15, 47, -33], [1, -15, 48, -44], 0, 0, []], [[1], [1, -15, 47, -33], [1, -15, 48, -44], 1, 0, []]]}

end A016280

/-! ## A016280.P14778606557980100082

`Δ[∑[A016146(n)]-A016206(n)]`
-/

namespace A016280.P14778606557980100082
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016146 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A016206 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016280.P14778606557980100082

namespace A016280

/-- `Δ[∑[A016146(n)]-A016206(n)]` -/
def P14778606557980100082.Spec : Prop :=
  ∀ n, P14778606557980100082.a n = A016280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14778606557980100082.correct : P14778606557980100082.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016280] [A016280.P14778606557980100082.f2, A016280.P14778606557980100082.f1, A016280.P14778606557980100082.a, A016280.P5252343045995162919.a] [A016146, A016146.P3732498993138726248.a, A016206, A016206.P1387093161979373157.a]

end A016280

/-!
# A016281: Expansion of g.f. 1/((1-2*x)*(1-3*x)*(1-12*x)).

The programs for A016281, the canonical program `A016281.P8341315224939399382` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016281 has offset 0).

The definition of A016281 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+66x^2-72x^3))` (program `A016281.P8341315224939399382`, by `A016281.P8341315224939399382.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016281.P8341315224939399382

`ogf(1/(1-17x+66x^2-72x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016281

/-- `ogf(1/(1-17x+66x^2-72x^3))` -/
def P8341315224939399382.Spec : Prop :=
  ∀ n, P8341315224939399382.a n = A016281 n

theorem P8341315224939399382.correct : P8341315224939399382.Spec := by
  intro n
  simp only [A016281]

end A016281

/-! ## A016281.P17823663082885965801

`17*a(n-1)-66*a(n-2)+72*a(n-3)` with `a(0)=1, a(1)=17, a(2)=223`
-/

namespace A016281.P17823663082885965801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17, 223] fun n a =>
  17 * a (n - 1) - 66 * a (n - 2) + 72 * a (n - 3)

end

end A016281.P17823663082885965801

namespace A016281

/-- `17*a(n-1)-66*a(n-2)+72*a(n-3)` -/
def P17823663082885965801.Spec : Prop :=
  ∀ n, P17823663082885965801.a n = A016281 n

/-- Found by the tactic `generating_function`. -/
theorem P17823663082885965801.correct : P17823663082885965801.Spec := by
  sequence_tactic Tactics.generating_function [A016281] [A016281.P17823663082885965801.a, A016281.P8341315224939399382.a] [] {numerator := [1], denominator := [1, -17, 66, -72], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A016281

/-! ## A016281.P16853802661261304837

`A016147(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016281.P16853802661261304837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016147 n + 2 * a (n - 1)

end

end A016281.P16853802661261304837

namespace A016281

/-- `A016147(n)+2*a(n-1)` -/
def P16853802661261304837.Spec : Prop :=
  ∀ n, P16853802661261304837.a n = A016281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16853802661261304837.correct : P16853802661261304837.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016281] [A016281.P16853802661261304837.a, A016281.P8341315224939399382.a] [A016147, A016147.P10969337429018647893.a]

end A016281

/-! ## A016281.P10829896334036311983

`A001047(n+1)+12*a(n-1)` with `a(0)=1`
-/

namespace A016281.P10829896334036311983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001047 (n + 1) + 12 * a (n - 1)

end

end A016281.P10829896334036311983

namespace A016281

/-- `A001047(n+1)+12*a(n-1)` -/
def P10829896334036311983.Spec : Prop :=
  ∀ n, P10829896334036311983.a n = A016281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10829896334036311983.correct : P10829896334036311983.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016281] [A016281.P10829896334036311983.a, A016281.P8341315224939399382.a] [A001047, A001047.P13659031121335709313.a]

end A016281

/-! ## A016281.P8353531817220353054

`2*A016217(n)-A016207(n)`
-/

namespace A016281.P8353531817220353054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016217 n - A016207 n

end

end A016281.P8353531817220353054

namespace A016281

/-- `2*A016217(n)-A016207(n)` -/
def P8353531817220353054.Spec : Prop :=
  ∀ n, P8353531817220353054.a n = A016281 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8353531817220353054.correct : P8353531817220353054.Spec := by
  sequence_tactic Tactics.common_recurrence [A016281] [A016281.P8353531817220353054.a, A016281.P8341315224939399382.a] [A016207, A016207.P7933709714898111587.a, A016217, A016217.P16398442337173217841.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 66, -72], common := [1, -32, 359, -1732, 3996, -4320, 1728], part := [1, -32, 359, -1732, 3996, -4320, 1728], cofactor := [1, -15, 38, -24], base := 6, partial_sum := 0, terms := [[[1], [1, -15, 38, -24], [1, -17, 66, -72], 0, 0, []], [[1], [1, -16, 51, -36], [1, -16, 52, -48], 0, 0, []]]}

end A016281

/-! ## A016281.P11629802874949368965

`2*A016309(n)-A025942(n)`
-/

namespace A016281.P11629802874949368965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016309 n - A025942 n

end

end A016281.P11629802874949368965

namespace A016281

/-- `2*A016309(n)-A025942(n)` -/
def P11629802874949368965.Spec : Prop :=
  ∀ n, P11629802874949368965.a n = A016281 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11629802874949368965.correct : P11629802874949368965.Spec := by
  sequence_tactic Tactics.common_recurrence [A016281] [A016281.P11629802874949368965.a, A016281.P8341315224939399382.a] [A016309, A016309.P2741069688019761080.a, A025942, A025942.P2671199277006489010.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 66, -72], common := [1, -37, 514, -3372, 11016, -17280, 10368], part := [1, -37, 514, -3372, 11016, -17280, 10368], cofactor := [1, -20, 108, -144], base := 6, partial_sum := 0, terms := [[[1], [1, -20, 108, -144], [1, -17, 66, -72], 0, 0, []], [[1], [1, -23, 168, -468, 432], [1, -14, 24], 0, 0, []]]}

end A016281

/-! ## A016281.P2405406423762082030

`∑[A016147(n)/A000079(n)]*A000079(n)`
-/

namespace A016281.P2405406423762082030
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016147 n : ℚ) / (A000079 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000079 n : ℚ)

end

end A016281.P2405406423762082030

namespace A016281

/-- `∑[A016147(n)/A000079(n)]*A000079(n)` -/
def P2405406423762082030.Spec : Prop :=
  ∀ n, P2405406423762082030.a n = (A016281 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P2405406423762082030.correct : P2405406423762082030.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A016281] [A016281.P2405406423762082030.f1, A016281.P2405406423762082030.a, A016281.P8341315224939399382.a] [A000079, A000079.P10855139691139572931.a, A016147, A016147.P10969337429018647893.a]

end A016281

/-! ## A016281.P17650347290866924581

`Δ[A016217(n)-A016207(n)]`
-/

namespace A016281.P17650347290866924581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016217 n - A016207 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016281.P17650347290866924581

namespace A016281

/-- `Δ[A016217(n)-A016207(n)]` -/
def P17650347290866924581.Spec : Prop :=
  ∀ n, P17650347290866924581.a n = A016281 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17650347290866924581.correct : P17650347290866924581.Spec := by
  sequence_tactic Tactics.common_recurrence [A016281] [A016281.P17650347290866924581.f1, A016281.P17650347290866924581.a, A016281.P8341315224939399382.a] [A016207, A016207.P7933709714898111587.a, A016217, A016217.P16398442337173217841.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 66, -72], common := [1, -32, 359, -1732, 3996, -4320, 1728], part := [1, -32, 359, -1732, 3996, -4320, 1728], cofactor := [1, -15, 38, -24], base := 6, partial_sum := 0, terms := [[[1], [1, -15, 38, -24], [1, -17, 66, -72], 0, 0, []], [[1], [1, -15, 38, -24], [1, -17, 66, -72], 1, 0, []], [[1], [1, -16, 51, -36], [1, -16, 52, -48], 0, 0, []], [[1], [1, -16, 51, -36], [1, -16, 52, -48], 1, 0, []]]}

end A016281

/-!
# A016282: Expansion of 1/((1-2*x)*(1-4*x)*(1-5*x)).

The programs for A016282, the canonical program `A016282.P13695704468692177965` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016282 has offset 0).

The definition of A016282 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-11x+38x^2-40x^3))` (program `A016282.P13695704468692177965`, by `A016282.P13695704468692177965.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016282.P13695704468692177965

`ogf(1/(1-11x+38x^2-40x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016282

/-- `ogf(1/(1-11x+38x^2-40x^3))` -/
def P13695704468692177965.Spec : Prop :=
  ∀ n, P13695704468692177965.a n = A016282 n

theorem P13695704468692177965.correct : P13695704468692177965.Spec := by
  intro n
  simp only [A016282]

end A016282

/-! ## A016282.P13213864495726131740

`2/3*2^n-8*4^n+25/3*5^n`
-/

namespace A016282.P13213864495726131740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * (2 ^ n : ℚ) - (8 * 4 ^ n : ℚ) + (25 : ℚ) / 3 * (5 ^ n : ℚ)

end

end A016282.P13213864495726131740

namespace A016282

/-- `2/3*2^n-8*4^n+25/3*5^n` -/
def P13213864495726131740.Spec : Prop :=
  ∀ n, P13213864495726131740.a n = (A016282 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13213864495726131740.correct : P13213864495726131740.Spec := by
  sequence_tactic Tactics.generating_function [A016282] [A016282.P13213864495726131740.a, A016282.P13695704468692177965.a] [] {numerator := [1], denominator := [1, -11, 38, -40], expansion := "canonical", features := []}

end A016282

/-! ## A016282.P14162692434902236524

`Δ[A304975(2*n+3)]`
-/

namespace A016282.P14162692434902236524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304975 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016282.P14162692434902236524

namespace A016282

/-- `Δ[A304975(2*n+3)]` -/
def P14162692434902236524.Spec : Prop :=
  ∀ n, P14162692434902236524.a n = A016282 n

end A016282

/-! ## A016282.P17939148225688988538

`Δ[record[A304975(A026741(n))]]`
-/

namespace A016282.P17939148225688988538
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304975 (A026741 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016282.P17939148225688988538

namespace A016282

/-- `Δ[record[A304975(A026741(n))]]` -/
def P17939148225688988538.Spec : Prop :=
  ∀ n, P17939148225688988538.a n = A016282 n

end A016282

/-! ## A016282.P889192376339357445

`Δ[record[A304975(A000265(n+1))]]`
-/

namespace A016282.P889192376339357445
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304975 (A000265 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016282.P889192376339357445

namespace A016282

/-- `Δ[record[A304975(A000265(n+1))]]` -/
def P889192376339357445.Spec : Prop :=
  ∀ n, P889192376339357445.a n = A016282 n

end A016282

/-! ## A016282.P9505834071385048149

`A019671(n)/2^n`
-/

namespace A016282.P9505834071385048149
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019671 n : ℚ) / (2 ^ n : ℚ)

end

end A016282.P9505834071385048149

namespace A016282

/-- `A019671(n)/2^n` -/
def P9505834071385048149.Spec : Prop :=
  ∀ n, P9505834071385048149.a n = (A016282 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P9505834071385048149.correct : P9505834071385048149.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A016282] [A016282.P9505834071385048149.a, A016282.P13695704468692177965.a] [A019671, A019671.P10798225209259944271.a]

end A016282

/-!
# A016283: a(n) = 6^n/8 - 4^(n-1) + 2^(n-3).

The programs for A016283, the canonical program `A016283.P1849661586854718766` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016283 has offset 0).

The definition of A016283 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6^n/8-4^(n-1)+2^(n-3)` (program `A016283.P15681658611015863755`, by `A016283.P15681658611015863755.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016283.P1849661586854718766

`ogf(x^2/(1-12x+44x^2-48x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016283

/-- `ogf(x^2/(1-12x+44x^2-48x^3))` -/
def P1849661586854718766.Spec : Prop :=
  ∀ n, P1849661586854718766.a n = A016283 n

theorem P1849661586854718766.correct : P1849661586854718766.Spec := by
  intro n
  simp only [A016283]

end A016283

/-! ## A016283.P10632640769537291988

`10*a(n-1)-24*a(n-2)+2^(n-2)` with `a(0)=0, a(1)=0`
-/

namespace A016283.P10632640769537291988
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 0] fun n a =>
  10 * a (n - 1) - 24 * a (n - 2) + (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

end

end A016283.P10632640769537291988

namespace A016283

/-- `10*a(n-1)-24*a(n-2)+2^(n-2)` -/
def P10632640769537291988.Spec : Prop :=
  ∀ n, P10632640769537291988.a n = (A016283 n : ℚ)

end A016283

/-! ## A016283.P15681658611015863755

`6^n/8-4^(n-1)+2^(n-3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A016283.P15681658611015863755
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 ^ n : ℚ) / 8 - (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (2 : ℚ) ^ ((n : ℤ) - 3 : ℤ)

end

end A016283.P15681658611015863755

namespace A016283

/-- `6^n/8-4^(n-1)+2^(n-3)` -/
def P15681658611015863755.Spec : Prop :=
  ∀ n, P15681658611015863755.a n = (A016283 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15681658611015863755.correct : P15681658611015863755.Spec := by
  sequence_tactic Tactics.generating_function [A016283] [A016283.P15681658611015863755.a, A016283.P1849661586854718766.a] [] {numerator := [0, 0, 1], denominator := [1, -12, 44, -48], expansion := "canonical", features := ["zpow"]}

end A016283

/-! ## A016283.P11274091874057108494

`2^(n-2)*A000392(n+1)`
-/

namespace A016283.P11274091874057108494
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (A000392 (n + 1) : ℚ)

end

end A016283.P11274091874057108494

namespace A016283

/-- `2^(n-2)*A000392(n+1)` -/
def P11274091874057108494.Spec : Prop :=
  ∀ n, P11274091874057108494.a n = (A016283 n : ℚ)

end A016283

/-! ## A016283.P1394726935545303398

`(∑[floor(3^(n-1))]-A000225(n))*2^(n-2)`
-/

namespace A016283.P1394726935545303398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j - A000225 n : ℤ) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

end

end A016283.P1394726935545303398

namespace A016283

/-- `(∑[floor(3^(n-1))]-A000225(n))*2^(n-2)` -/
def P1394726935545303398.Spec : Prop :=
  ∀ n, P1394726935545303398.a n = (A016283 n : ℚ)

end A016283

/-! ## A016283.P17791242984888646346

`A000392(n+1)*A034008(n)`
-/

namespace A016283.P17791242984888646346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000392 (n + 1) * A034008 n

end

end A016283.P17791242984888646346

namespace A016283

/-- `A000392(n+1)*A034008(n)` -/
def P17791242984888646346.Spec : Prop :=
  ∀ n, P17791242984888646346.a n = A016283 n

end A016283

/-! ## A016283.P8508262638669845123

`A056509(2*n+1)*A166444(n)`
-/

namespace A016283.P8508262638669845123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056509 (2 * n + 1) * A166444 n

end

end A016283.P8508262638669845123

namespace A016283

/-- `A056509(2*n+1)*A166444(n)` -/
def P8508262638669845123.Spec : Prop :=
  ∀ n, P8508262638669845123.a n = A016283 n

end A016283

/-! ## A016283.P17625932404812099156

`A028243(n+1)/4*A011782(n)`
-/

namespace A016283.P17625932404812099156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028243 (n + 1) : ℚ) / 4 * (A011782 n : ℚ)

end

end A016283.P17625932404812099156

namespace A016283

/-- `A028243(n+1)/4*A011782(n)` -/
def P17625932404812099156.Spec : Prop :=
  ∀ n, P17625932404812099156.a n = (A016283 n : ℚ)

end A016283

/-! ## A016283.P9374668680405439466

`A028243(n+1)/8*A000079(n)`
-/

namespace A016283.P9374668680405439466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028243 (n + 1) : ℚ) / 8 * (A000079 n : ℚ)

end

end A016283.P9374668680405439466

namespace A016283

/-- `A028243(n+1)/8*A000079(n)` -/
def P9374668680405439466.Spec : Prop :=
  ∀ n, P9374668680405439466.a n = (A016283 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9374668680405439466.correct : P9374668680405439466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016283] [A016283.P9374668680405439466.a, A016283.P1849661586854718766.a] [A000079, A000079.P10855139691139572931.a, A028243, A028243.P7259272612448304247.a]

end A016283

/-! ## A016283.P3680133417478305194

`A028243(n+1)/8*Δ[A036563(n)]`
-/

namespace A016283.P3680133417478305194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036563 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028243 (n + 1) : ℚ) / 8 * (f1 (n + 1) - f1 n : ℚ)

end

end A016283.P3680133417478305194

namespace A016283

/-- `A028243(n+1)/8*Δ[A036563(n)]` -/
def P3680133417478305194.Spec : Prop :=
  ∀ n, P3680133417478305194.a n = (A016283 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3680133417478305194.correct : P3680133417478305194.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016283] [A016283.P3680133417478305194.f1, A016283.P3680133417478305194.a, A016283.P1849661586854718766.a] [A028243, A028243.P7259272612448304247.a, A036563, A036563.P16747850807333830855.a]

end A016283

/-! ## A016283.P11810358205880629660

`(A007051(n)-record[A034008(n)])*A034008(n)`
-/

namespace A016283.P11810358205880629660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007051 n - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) * A034008 n

end

end A016283.P11810358205880629660

namespace A016283

/-- `(A007051(n)-record[A034008(n)])*A034008(n)` -/
def P11810358205880629660.Spec : Prop :=
  ∀ n, P11810358205880629660.a n = A016283 n

end A016283

/-! ## A016283.P12241585238717700261

`A000392(n+1)*A011782(A289207(n+1))`
-/

namespace A016283.P12241585238717700261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000392 (n + 1) * A011782 (A289207 (n + 1)).toNat

end

end A016283.P12241585238717700261

namespace A016283

/-- `A000392(n+1)*A011782(A289207(n+1))` -/
def P12241585238717700261.Spec : Prop :=
  ∀ n, P12241585238717700261.a n = A016283 n

end A016283

/-! ## A016283.P2175291581918342676

`A228701(n)/4`
-/

namespace A016283.P2175291581918342676
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228701 n : ℚ) / 4

end

end A016283.P2175291581918342676

namespace A016283

/-- `A228701(n)/4` -/
def P2175291581918342676.Spec : Prop :=
  ∀ n, P2175291581918342676.a n = (A016283 n : ℚ)

end A016283

/-!
# A016284: Inverse of 2275th cyclotomic polynomial.

The programs for A016284, there is no canonical definition to state claims against.
-/

/-! ## A016284.P17981903900162473891

`char[5*n]*A016384(3*n)`
-/

namespace A016284.P17981903900162473891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A016384 (3 * n)

end

end A016284.P17981903900162473891

/-! ## A016284.P8199531459198964149

`gcd(A016381(3*n+2), A016392(2*n+1))*A016346(n)`
-/

namespace A016284.P8199531459198964149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A016381 (3 * n + 2)) (A016392 (2 * n + 1)) : ℤ) * A016346 n

end

end A016284.P8199531459198964149

/-!
# A016285: Expansion of 1/((1-2x)(1-4x)(1-7x)).

The programs for A016285, the canonical program `A016285.P10250052277916323569` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016285 has offset 0).

The definition of A016285 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-13x+50x^2-56x^3))` (program `A016285.P10250052277916323569`, by `A016285.P10250052277916323569.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016285.P10250052277916323569

`ogf(1/(1-13x+50x^2-56x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016285

/-- `ogf(1/(1-13x+50x^2-56x^3))` -/
def P10250052277916323569.Spec : Prop :=
  ∀ n, P10250052277916323569.a n = A016285 n

theorem P10250052277916323569.correct : P10250052277916323569.Spec := by
  intro n
  simp only [A016285]

end A016285

/-! ## A016285.P3077142475723227168

`2/5*2^n-8/3*4^n+49/15*7^n`
-/

namespace A016285.P3077142475723227168
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 5 * (2 ^ n : ℚ) - (8 : ℚ) / 3 * (4 ^ n : ℚ) + (49 : ℚ) / 15 * (7 ^ n : ℚ)

end

end A016285.P3077142475723227168

namespace A016285

/-- `2/5*2^n-8/3*4^n+49/15*7^n` -/
def P3077142475723227168.Spec : Prop :=
  ∀ n, P3077142475723227168.a n = (A016285 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3077142475723227168.correct : P3077142475723227168.Spec := by
  sequence_tactic Tactics.generating_function [A016285] [A016285.P3077142475723227168.a, A016285.P10250052277916323569.a] [] {numerator := [1], denominator := [1, -13, 50, -56], expansion := "canonical", features := []}

end A016285

/-! ## A016285.P1923065152785359415

`13*a(n-1)-50*a(n-2)+56*a(n-3)` with `a(0)=1, a(1)=13, a(2)=119`
-/

namespace A016285.P1923065152785359415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13, 119] fun n a =>
  13 * a (n - 1) - 50 * a (n - 2) + 56 * a (n - 3)

end

end A016285.P1923065152785359415

namespace A016285

/-- `13*a(n-1)-50*a(n-2)+56*a(n-3)` -/
def P1923065152785359415.Spec : Prop :=
  ∀ n, P1923065152785359415.a n = A016285 n

/-- Found by the tactic `generating_function`. -/
theorem P1923065152785359415.correct : P1923065152785359415.Spec := by
  sequence_tactic Tactics.generating_function [A016285] [A016285.P1923065152785359415.a, A016285.P10250052277916323569.a] [] {numerator := [1], denominator := [1, -13, 50, -56], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A016285

/-! ## A016285.P12037411304839787333

`floor(A016130(n)+4*a(n-1))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A016285.P12037411304839787333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016130 n + 4 * a (n - 1)

end

end A016285.P12037411304839787333

namespace A016285

/-- `floor(A016130(n)+4*a(n-1))` -/
def P12037411304839787333.Spec : Prop :=
  ∀ n, P12037411304839787333.a n = A016285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12037411304839787333.correct : P12037411304839787333.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016285] [A016285.P12037411304839787333.a, A016285.P10250052277916323569.a] [A016130, A016130.P3892296667253208942.a]

end A016285

/-!
# A016286: Inverse of 2277th cyclotomic polynomial.

The programs for A016286, there is no canonical definition to state claims against.
-/

/-! ## A016286.P17446932817081620269

`A011648(n)`
-/

namespace A016286.P17446932817081620269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011648 n

end

end A016286.P17446932817081620269

/-! ## A016286.P5564840109365941909

`(-1)^n*A016354(n)`
-/

namespace A016286.P5564840109365941909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016354 n

end

end A016286.P5564840109365941909

/-! ## A016286.P14357946009963910634

`A016354(n)*A033999(n)`
-/

namespace A016286.P14357946009963910634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016354 n * A033999 n

end

end A016286.P14357946009963910634

/-! ## A016286.P14751794450021129795

`A016354(n)*A057079(n)`
-/

namespace A016286.P14751794450021129795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016354 n * A057079 n

end

end A016286.P14751794450021129795

/-! ## A016286.P424738011528998877

`A016354(n)*A081729(n)`
-/

namespace A016286.P424738011528998877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016354 n * A081729 n

end

end A016286.P424738011528998877

/-! ## A016286.P10905704679007915917

`A016354(n)*A101676(n)`
-/

namespace A016286.P10905704679007915917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016354 n * A101676 n

end

end A016286.P10905704679007915917

/-! ## A016286.P15129849748055097054

`A016354(n)*A103368(n)`
-/

namespace A016286.P15129849748055097054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016354 n * A103368 n

end

end A016286.P15129849748055097054

/-! ## A016286.P8345889154182963399

`A016354(n)*A117373(n)`
-/

namespace A016286.P8345889154182963399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016354 n * A117373 n

end

end A016286.P8345889154182963399

/-! ## A016286.P13778336900538179366

`A016354(n)*A117378(n)`
-/

namespace A016286.P13778336900538179366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016354 n * A117378 n

end

end A016286.P13778336900538179366

/-! ## A016286.P17672944756279346047

`A016354(n)*A128213(n)`
-/

namespace A016286.P17672944756279346047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016354 n * A128213 n

end

end A016286.P17672944756279346047

/-!
# A016287: Inverse of 2278th cyclotomic polynomial.

The programs for A016287, there is no canonical definition to state claims against.
-/

/-! ## A016287.P1911615453564359028

`A015148(n)*A033999(n)`
-/

namespace A016287.P1911615453564359028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015148 n * A033999 n

end

end A016287.P1911615453564359028

/-! ## A016287.P7144174738742345827

`(A004442(n)-n)*A015148(n)`
-/

namespace A016287.P7144174738742345827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004442 n - (n : ℤ)) * A015148 n

end

end A016287.P7144174738742345827

/-! ## A016287.P11579359745094956464

`(-A059108(A335376(n+1)-n))^n`
-/

namespace A016287.P11579359745094956464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-A059108 (A335376 (n + 1) - (n : ℤ)).toNat) ^ n

end

end A016287.P11579359745094956464

/-! ## A016287.P11725171963684029696

`A015012(n)*A033999(n)*A015046(A060970(n))`
-/

namespace A016287.P11725171963684029696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015012 n * A033999 n * A015046 (A060970 n).toNat

end

end A016287.P11725171963684029696

/-! ## A016287.P7147238322062953383

`A014655(A130575(n))`
-/

namespace A016287.P7147238322062953383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014655 (A130575 n).toNat

end

end A016287.P7147238322062953383

/-! ## A016287.P3117573562092566692

`∑[A059778(A056735(n+5))]*a(n-1)` with `a(0)=1`
-/

namespace A016287.P3117573562092566692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059778 (A056735 (n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * a (n - 1)

end

end A016287.P3117573562092566692

/-! ## A016287.P17072149818137644816

`A015063(A024652(n))`
-/

namespace A016287.P17072149818137644816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015063 (A024652 n).toNat

end

end A016287.P17072149818137644816

/-! ## A016287.P14420854869771563008

`(row(A070939(A355529(n+3)))-3)^n`
-/

namespace A016287.P14420854869771563008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow (A070939 (A355529 (n + 3)).toNat).toNat : ℤ) - 3) ^ n

end

end A016287.P14420854869771563008

/-! ## A016287.P17505182002910872496

`(-A014562(A122522(n+a(n-1))))^n` with `a(0)=1`
-/

namespace A016287.P17505182002910872496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (-A014562 (A122522 ((n : ℤ) + a (n - 1)).toNat).toNat) ^ n

end

end A016287.P17505182002910872496

/-!
# A016288: Inverse of 2279th cyclotomic polynomial.

The programs for A016288, there is no canonical definition to state claims against.
-/

/-! ## A016288.P16857444263797288145

`or(A015970(n), A015970(A305820(n)))`
-/

namespace A016288.P16857444263797288145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A015970 n) (A015970 (A305820 n).toNat)

end

end A016288.P16857444263797288145

/-! ## A016288.P18243053255835607282

`A015970(∑[A336569(1+n)])`
-/

namespace A016288.P18243053255835607282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336569 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015970 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016288.P18243053255835607282

/-! ## A016288.P2181247991648768788

`A015748(A374767(n+1)-n)`
-/

namespace A016288.P2181247991648768788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015748 (A374767 (n + 1) - (n : ℤ)).toNat

end

end A016288.P2181247991648768788

/-! ## A016288.P1984260294007307873

`A359609(ceil(A325768(n)/A000040(3*(n+1))))`
-/

namespace A016288.P1984260294007307873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359609 ⌈(A325768 n : ℚ) / (A000040 (3 * (n + 1)) : ℚ)⌉.toNat

end

end A016288.P1984260294007307873

/-! ## A016288.P9335974877194249452

`A292042(floor(A370803(n)/A140371(n+1)))`
-/

namespace A016288.P9335974877194249452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292042 ⌊(A370803 n : ℚ) / (A140371 (n + 1) : ℚ)⌋.toNat

end

end A016288.P9335974877194249452

/-! ## A016288.P7919449125480029753

`A379316(A151800(n))%2`
-/

namespace A016288.P7919449125480029753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A379316 (A151800 n).toNat) 2

end

end A016288.P7919449125480029753

/-! ## A016288.P11214884515430474815

`A010059(C(A022290(n), 21))`
-/

namespace A016288.P11214884515430474815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 (Nat.choose (A022290 n).toNat 21)

end

end A016288.P11214884515430474815

/-! ## A016288.P10399176260992751913

`C(2, A151878(A014601(n+2)))`
-/

namespace A016288.P10399176260992751913
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A151878 (A014601 (n + 2)).toNat).toNat

end

end A016288.P10399176260992751913

/-! ## A016288.P14617254623940994649

`A073202(C(A003056(n+2), 7))`
-/

namespace A016288.P14617254623940994649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073202 (Nat.choose (A003056 (n + 2)).toNat 7)

end

end A016288.P14617254623940994649

/-!
# A016289: Inverse of 2280th cyclotomic polynomial.

The programs for A016289, there is no canonical definition to state claims against.
-/

/-! ## A016289.P8813513769556622618

`A015149(lcm(2, n)/2)`
-/

namespace A016289.P8813513769556622618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015149 (SequenceMachineLib.roundAway ((Nat.lcm 2 n : ℚ) / 2)).toNat

end

end A016289.P8813513769556622618

/-!
# A016290: Expansion of g.f. 1/((1-2*x)*(1-4*x)*(1-8*x)).

The programs for A016290, the canonical program `A016290.P7348309858514203977` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016290 has offset 0).

The definition of A016290 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+56x^2-64x^3))` (program `A016290.P7348309858514203977`, by `A016290.P7348309858514203977.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016290.P7348309858514203977

`ogf(1/(1-14x+56x^2-64x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016290

/-- `ogf(1/(1-14x+56x^2-64x^3))` -/
def P7348309858514203977.Spec : Prop :=
  ∀ n, P7348309858514203977.a n = A016290 n

theorem P7348309858514203977.correct : P7348309858514203977.Spec := by
  intro n
  simp only [A016290]

end A016290

/-! ## A016290.P17602199607367041769

`12*a(n-1)-32*a(n-2)+2^n` with `a(0)=1, a(1)=14`
-/

namespace A016290.P17602199607367041769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14] fun n a =>
  12 * a (n - 1) - 32 * a (n - 2) + (2 ^ n : ℤ)

end

end A016290.P17602199607367041769

namespace A016290

/-- `12*a(n-1)-32*a(n-2)+2^n` -/
def P17602199607367041769.Spec : Prop :=
  ∀ n, P17602199607367041769.a n = A016290 n

/-- Found by the tactic `generating_function`. -/
theorem P17602199607367041769.correct : P17602199607367041769.Spec := by
  sequence_tactic Tactics.generating_function [A016290] [A016290.P17602199607367041769.a, A016290.P7348309858514203977.a] [] {numerator := [1], denominator := [1, -14, 56, -64], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016290

/-! ## A016290.P3737823729086370433

`(2^n-6*4^n+8*8^n)/3`
-/

namespace A016290.P3737823729086370433
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) - (6 * 4 ^ n : ℤ) + (8 * 8 ^ n : ℤ) : ℚ) / 3

end

end A016290.P3737823729086370433

namespace A016290

/-- `(2^n-6*4^n+8*8^n)/3` -/
def P3737823729086370433.Spec : Prop :=
  ∀ n, P3737823729086370433.a n = (A016290 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3737823729086370433.correct : P3737823729086370433.Spec := by
  sequence_tactic Tactics.generating_function [A016290] [A016290.P3737823729086370433.a, A016290.P7348309858514203977.a] [] {numerator := [1], denominator := [1, -14, 56, -64], expansion := "canonical", features := []}

end A016290

/-! ## A016290.P17071275598260134383

`∑[C(2^(n+1), 2)]*2^n`
-/

namespace A016290.P17071275598260134383
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 ^ (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * 2 ^ n

end

end A016290.P17071275598260134383

namespace A016290

/-- `∑[C(2^(n+1), 2)]*2^n` -/
def P17071275598260134383.Spec : Prop :=
  ∀ n, (P17071275598260134383.a n : ℤ) = A016290 n

/-- Found by the tactic `generating_function`. -/
theorem P17071275598260134383.correct : P17071275598260134383.Spec := by
  sequence_tactic Tactics.generating_function [A016290] [A016290.P17071275598260134383.f1, A016290.P17071275598260134383.a, A016290.P7348309858514203977.a] [] {numerator := [1], denominator := [1, -14, 56, -64], expansion := "canonical", features := ["choose", "sum"]}

end A016290

/-! ## A016290.P14072005169494910389

`2^n*A171477(n)`
-/

namespace A016290.P14072005169494910389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A171477 n

end

end A016290.P14072005169494910389

namespace A016290

/-- `2^n*A171477(n)` -/
def P14072005169494910389.Spec : Prop :=
  ∀ n, P14072005169494910389.a n = A016290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14072005169494910389.correct : P14072005169494910389.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016290] [A016290.P14072005169494910389.a, A016290.P7348309858514203977.a] [A171477, A171477.P14400577644854713326.a]

end A016290

/-! ## A016290.P5391371014008398350

`A016152(n+1)+2*a(n-1)` with `a(0)=1`
-/

namespace A016290.P5391371014008398350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016152 (n + 1) + 2 * a (n - 1)

end

end A016290.P5391371014008398350

namespace A016290

/-- `A016152(n+1)+2*a(n-1)` -/
def P5391371014008398350.Spec : Prop :=
  ∀ n, P5391371014008398350.a n = A016290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5391371014008398350.correct : P5391371014008398350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016290] [A016290.P5391371014008398350.a, A016290.P7348309858514203977.a] [A016152, A016152.P12719847848793856673.a]

end A016290

/-! ## A016290.P15730708274626384760

`lcm(∑[2^n*∑[2^n]], A000079(n))`
-/

namespace A016290.P15730708274626384760
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A000079 n)

end

end A016290.P15730708274626384760

namespace A016290

/-- `lcm(∑[2^n*∑[2^n]], A000079(n))` -/
def P15730708274626384760.Spec : Prop :=
  ∀ n, (P15730708274626384760.a n : ℤ) = A016290 n

end A016290

/-! ## A016290.P13588916193794747046

`∑{#}[n+1, C(n+1, #)*A109020(#)]`
-/

namespace A016290.P13588916193794747046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A109020 k

end

end A016290.P13588916193794747046

namespace A016290

/-- `∑{#}[n+1, C(n+1, #)*A109020(#)]` -/
def P13588916193794747046.Spec : Prop :=
  ∀ n, P13588916193794747046.a n = A016290 n

end A016290

/-! ## A016290.P9049931298383009602

`lcm(A000079(n), A171477(n))`
-/

namespace A016290.P9049931298383009602
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000079 n) (A171477 n)

end

end A016290.P9049931298383009602

namespace A016290

/-- `lcm(A000079(n), A171477(n))` -/
def P9049931298383009602.Spec : Prop :=
  ∀ n, (P9049931298383009602.a n : ℤ) = A016290 n

end A016290

/-! ## A016290.P9842030347816568943

`A000079(n)*A006095(n+2)`
-/

namespace A016290.P9842030347816568943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A006095 (n + 2)

end

end A016290.P9842030347816568943

namespace A016290

/-- `A000079(n)*A006095(n+2)` -/
def P9842030347816568943.Spec : Prop :=
  ∀ n, P9842030347816568943.a n = A016290 n

end A016290

/-! ## A016290.P2237306810912642423

`A006095(n+2)*A077957(2*n)`
-/

namespace A016290.P2237306810912642423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006095 (n + 2) * A077957 (2 * n)

end

end A016290.P2237306810912642423

namespace A016290

/-- `A006095(n+2)*A077957(2*n)` -/
def P2237306810912642423.Spec : Prop :=
  ∀ n, P2237306810912642423.a n = A016290 n

end A016290

/-! ## A016290.P2502983438099687098

`A006516(n+1)+2*A026740(n+1)`
-/

namespace A016290.P2502983438099687098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006516 (n + 1) + 2 * A026740 (n + 1)

end

end A016290.P2502983438099687098

namespace A016290

/-- `A006516(n+1)+2*A026740(n+1)` -/
def P2502983438099687098.Spec : Prop :=
  ∀ n, P2502983438099687098.a n = A016290 n

end A016290

/-! ## A016290.P7213321478926912947

`A083332(2*n+1)-A092055(n+1)`
-/

namespace A016290.P7213321478926912947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083332 (2 * n + 1) - A092055 (n + 1)

end

end A016290.P7213321478926912947

namespace A016290

/-- `A083332(2*n+1)-A092055(n+1)` -/
def P7213321478926912947.Spec : Prop :=
  ∀ n, P7213321478926912947.a n = A016290 n

end A016290

/-! ## A016290.P13065273382291354633

`A171477(n)+A000225(n)*A171477(n)`
-/

namespace A016290.P13065273382291354633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171477 n + A000225 n * A171477 n

end

end A016290.P13065273382291354633

namespace A016290

/-- `A171477(n)+A000225(n)*A171477(n)` -/
def P13065273382291354633.Spec : Prop :=
  ∀ n, P13065273382291354633.a n = A016290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13065273382291354633.correct : P13065273382291354633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016290] [A016290.P13065273382291354633.a, A016290.P7348309858514203977.a] [A000225, A000225.P6535533121115206393.a, A171477, A171477.P14400577644854713326.a]

end A016290

/-! ## A016290.P3461672446817545834

`A007583(n)+A000225(n)*A007583(n+1)`
-/

namespace A016290.P3461672446817545834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007583 n + A000225 n * A007583 (n + 1)

end

end A016290.P3461672446817545834

namespace A016290

/-- `A007583(n)+A000225(n)*A007583(n+1)` -/
def P3461672446817545834.Spec : Prop :=
  ∀ n, P3461672446817545834.a n = A016290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3461672446817545834.correct : P3461672446817545834.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016290] [A016290.P3461672446817545834.a, A016290.P7348309858514203977.a] [A000225, A000225.P6535533121115206393.a, A007583, A007583.P12280822276545964020.a]

end A016290

/-! ## A016290.P16942281631970912728

`A000051(n)*A007583(n+1)-A206373(n)`
-/

namespace A016290.P16942281631970912728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n * A007583 (n + 1) - A206373 n

end

end A016290.P16942281631970912728

namespace A016290

/-- `A000051(n)*A007583(n+1)-A206373(n)` -/
def P16942281631970912728.Spec : Prop :=
  ∀ n, P16942281631970912728.a n = A016290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16942281631970912728.correct : P16942281631970912728.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016290] [A016290.P16942281631970912728.a, A016290.P7348309858514203977.a] [A000051, A000051.P14067217022188782580.a, A007583, A007583.P12280822276545964020.a, A206373, A206373.P7508251975136867852.a]

end A016290

/-! ## A016290.P17035845622749728381

`(A007583(n+1)-A000079(n+1))*A000079(n)`
-/

namespace A016290.P17035845622749728381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007583 (n + 1) - A000079 (n + 1)) * A000079 n

end

end A016290.P17035845622749728381

namespace A016290

/-- `(A007583(n+1)-A000079(n+1))*A000079(n)` -/
def P17035845622749728381.Spec : Prop :=
  ∀ n, P17035845622749728381.a n = A016290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17035845622749728381.correct : P17035845622749728381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016290] [A016290.P17035845622749728381.a, A016290.P7348309858514203977.a] [A000079, A000079.P10855139691139572931.a, A007583, A007583.P12280822276545964020.a]

end A016290

/-! ## A016290.P10856953184213059297

`A000225(n+1)*A002450(n+1)-A006095(n+1)`
-/

namespace A016290.P10856953184213059297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) * A002450 (n + 1) - A006095 (n + 1)

end

end A016290.P10856953184213059297

namespace A016290

/-- `A000225(n+1)*A002450(n+1)-A006095(n+1)` -/
def P10856953184213059297.Spec : Prop :=
  ∀ n, P10856953184213059297.a n = A016290 n

end A016290

/-! ## A016290.P17273343729309231294

`A000079(n+1)*A002450(n+1)-A006516(n+1)`
-/

namespace A016290.P17273343729309231294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A002450 (n + 1) - A006516 (n + 1)

end

end A016290.P17273343729309231294

namespace A016290

/-- `A000079(n+1)*A002450(n+1)-A006516(n+1)` -/
def P17273343729309231294.Spec : Prop :=
  ∀ n, P17273343729309231294.a n = A016290 n

end A016290

/-! ## A016290.P3051104213651483177

`A026740(n+2)-A160873(n+2)`
-/

namespace A016290.P3051104213651483177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026740 (n + 2) - A160873 (n + 2)

end

end A016290.P3051104213651483177

namespace A016290

/-- `A026740(n+2)-A160873(n+2)` -/
def P3051104213651483177.Spec : Prop :=
  ∀ n, P3051104213651483177.a n = A016290 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3051104213651483177.correct : P3051104213651483177.Spec := by
  sequence_tactic Tactics.common_recurrence [A016290] [A016290.P3051104213651483177.a, A016290.P7348309858514203977.a] [A026740, A026740.P6480507900774407034.a, A160873, A160873.P17207499099020996969.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 56, -64], common := [1, -14, 56, -64], part := [1, -14, 56, -64], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0, 0], [1, -14, 56, -64], [1], 2, 0, [3, 1, 2, 3]], [[0, 3], [1, -14, 56, -64], [1], 2, 1, []]]}

end A016290

/-!
# A016291: Expansion of 1/((1-2x)*(1-4x)*(1-9x)).

The programs for A016291, the canonical program `A016291.P9334884809034888499` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016291 has offset 0).

The definition of A016291 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+62x^2-72x^3))` (program `A016291.P9334884809034888499`, by `A016291.P9334884809034888499.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016291.P9334884809034888499

`ogf(1/(1-15x+62x^2-72x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016291

/-- `ogf(1/(1-15x+62x^2-72x^3))` -/
def P9334884809034888499.Spec : Prop :=
  ∀ n, P9334884809034888499.a n = A016291 n

theorem P9334884809034888499.correct : P9334884809034888499.Spec := by
  intro n
  simp only [A016291]

end A016291

/-! ## A016291.P9645198488764327823

`2/7*2^n-8/5*4^n+81/35*9^n`
-/

namespace A016291.P9645198488764327823
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 7 * (2 ^ n : ℚ) - (8 : ℚ) / 5 * (4 ^ n : ℚ) + (81 : ℚ) / 35 * (9 ^ n : ℚ)

end

end A016291.P9645198488764327823

namespace A016291

/-- `2/7*2^n-8/5*4^n+81/35*9^n` -/
def P9645198488764327823.Spec : Prop :=
  ∀ n, P9645198488764327823.a n = (A016291 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9645198488764327823.correct : P9645198488764327823.Spec := by
  sequence_tactic Tactics.generating_function [A016291] [A016291.P9645198488764327823.a, A016291.P9334884809034888499.a] [] {numerator := [1], denominator := [1, -15, 62, -72], expansion := "canonical", features := []}

end A016291

/-! ## A016291.P14869122543681317841

`15*a(n-1)-62*a(n-2)+72*a(n-3)` with `a(0)=1, a(1)=15, a(2)=163`
-/

namespace A016291.P14869122543681317841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15, 163] fun n a =>
  15 * a (n - 1) - 62 * a (n - 2) + 72 * a (n - 3)

end

end A016291.P14869122543681317841

namespace A016291

/-- `15*a(n-1)-62*a(n-2)+72*a(n-3)` -/
def P14869122543681317841.Spec : Prop :=
  ∀ n, P14869122543681317841.a n = A016291 n

/-- Found by the tactic `generating_function`. -/
theorem P14869122543681317841.correct : P14869122543681317841.Spec := by
  sequence_tactic Tactics.generating_function [A016291] [A016291.P14869122543681317841.a, A016291.P9334884809034888499.a] [] {numerator := [1], denominator := [1, -15, 62, -72], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A016291

/-! ## A016291.P10056117534844240861

`(A021084(n)+A002451(n))/2`
-/

namespace A016291.P10056117534844240861
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021084 n + A002451 n : ℚ) / 2

end

end A016291.P10056117534844240861

namespace A016291

/-- `(A021084(n)+A002451(n))/2` -/
def P10056117534844240861.Spec : Prop :=
  ∀ n, P10056117534844240861.a n = (A016291 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10056117534844240861.correct : P10056117534844240861.Spec := by
  sequence_tactic Tactics.common_recurrence [A016291] [A016291.P10056117534844240861.a, A016291.P9334884809034888499.a] [A002451, A002451.P3369278863301505239.a, A021084, A021084.P18326648266188707244.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 62, -72], common := [1, -29, 321, -1711, 4586, -5760, 2592], part := [1, -29, 321, -1711, 4586, -5760, 2592], cofactor := [1, -14, 49, -36], base := 6, partial_sum := 0, terms := [[[1], [1, -14, 49, -36], [1, -15, 62, -72], 0, 0, []], [[1], [1, -16, 77, -134, 72], [1, -13, 36], 0, 0, []]]}

end A016291

/-! ## A016291.P4778096161585837922

`2*(A016306(n)-A019443(n)/2)`
-/

namespace A016291.P4778096161585837922
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A016306 n : ℚ) - (A019443 n : ℚ) / 2)

end

end A016291.P4778096161585837922

namespace A016291

/-- `2*(A016306(n)-A019443(n)/2)` -/
def P4778096161585837922.Spec : Prop :=
  ∀ n, P4778096161585837922.a n = (A016291 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P4778096161585837922.correct : P4778096161585837922.Spec := by
  sequence_tactic Tactics.common_recurrence [A016291] [A016291.P4778096161585837922.a, A016291.P9334884809034888499.a] [A016306, A016306.P14595320327137861710.a, A019443, A019443.P1733080711529265469.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 62, -72], common := [1, -32, 401, -2494, 8052, -12744, 7776], part := [1, -32, 401, -2494, 8052, -12744, 7776], cofactor := [1, -17, 84, -108], base := 6, partial_sum := 0, terms := [[[1], [1, -17, 84, -108], [1, -15, 62, -72], 0, 0, []], [[1], [1, -19, 114, -216], [1, -13, 40, -36], 0, 0, []]]}

end A016291

/-! ## A016291.P1344000979091170660

`(A002451(n)+(A021379(n)+A021048(n))/2)/2`
-/

namespace A016291.P1344000979091170660
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A002451 n : ℚ) + (A021379 n + A021048 n : ℚ) / 2) / 2

end

end A016291.P1344000979091170660

namespace A016291

/-- `(A002451(n)+(A021379(n)+A021048(n))/2)/2` -/
def P1344000979091170660.Spec : Prop :=
  ∀ n, P1344000979091170660.a n = (A016291 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P1344000979091170660.correct : P1344000979091170660.Spec := by
  sequence_tactic Tactics.common_recurrence [A016291] [A016291.P1344000979091170660.a, A016291.P9334884809034888499.a] [A002451, A002451.P3369278863301505239.a, A021048, A021048.P10855668712314099658.a, A021379, A021379.P12839643759343790784.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 62, -72], common := [1, -44, 821, -8516, 54215, -221036, 584071, -987204, 1020924, -583200, 139968], part := [1, -44, 821, -8516, 54215, -221036, 584071, -987204, 1020924, -583200, 139968], cofactor := [1, -29, 324, -1786, 5249, -8241, 6426, -1944], base := 10, partial_sum := 0, terms := [[[1], [1, -14, 49, -36], [1, -30, 352, -2082, 6739, -12000, 10908, -3888], 0, 0, []], [[1], [1, -15, 65, -105, 54], [1, -29, 321, -1711, 4586, -5760, 2592], 0, 0, []], [[1], [1, -17, 91, -183, 108], [1, -27, 271, -1269, 2932, -3204, 1296], 0, 0, []]]}

end A016291

/-! ## A016291.P9139118573455833834

`(A002451(n)+2*A021194(n)-A021824(n))/2`
-/

namespace A016291.P9139118573455833834
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002451 n + (2 * A021194 n - A021824 n) : ℚ) / 2

end

end A016291.P9139118573455833834

namespace A016291

/-- `(A002451(n)+2*A021194(n)-A021824(n))/2` -/
def P9139118573455833834.Spec : Prop :=
  ∀ n, P9139118573455833834.a n = (A016291 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P9139118573455833834.correct : P9139118573455833834.Spec := by
  sequence_tactic Tactics.common_recurrence [A016291] [A016291.P9139118573455833834.a, A016291.P9334884809034888499.a] [A002451, A002451.P3369278863301505239.a, A021194, A021194.P16034336651775927824.a, A021824, A021824.P16481986653914597002.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 62, -72], common := [1, -47, 944, -10610, 73481, -325883, 932638, -1693716, 1863000, -1119744, 279936], part := [1, -47, 944, -10610, 73481, -325883, 932638, -1693716, 1863000, -1119744, 279936], cofactor := [1, -32, 402, -2524, 8393, -14556, 12204, -3888], base := 10, partial_sum := 0, terms := [[[1], [1, -14, 49, -36], [1, -33, 433, -2895, 10546, -20796, 20520, -7776], 0, 0, []], [[1], [1, -18, 101, -192, 108], [1, -29, 321, -1711, 4586, -5760, 2592], 0, 0, []], [[1], [1, -20, 133, -330, 216], [1, -27, 271, -1269, 2932, -3204, 1296], 0, 0, []]]}

end A016291

/-! ## A016291.P5793292477156606306

`(A002451(n)+2*A021229(n)-A025972(n))/2`
-/

namespace A016291.P5793292477156606306
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002451 n + (2 * A021229 n - A025972 n) : ℚ) / 2

end

end A016291.P5793292477156606306

namespace A016291

/-- `(A002451(n)+2*A021229(n)-A025972(n))/2` -/
def P5793292477156606306.Spec : Prop :=
  ∀ n, P5793292477156606306.a n = (A016291 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5793292477156606306.correct : P5793292477156606306.Spec := by
  sequence_tactic Tactics.common_recurrence [A016291] [A016291.P5793292477156606306.a, A016291.P9334884809034888499.a] [A002451, A002451.P3369278863301505239.a, A021229, A021229.P11328576648863332156.a, A025972, A025972.P1650319519629071089.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 62, -72], common := [1, -48, 985, -11308, 79903, -360832, 1048827, -1929220, 2143692, -1298592, 326592], part := [1, -48, 985, -11308, 79903, -360832, 1048827, -1929220, 2143692, -1298592, 326592], cofactor := [1, -33, 428, -2770, 9441, -16661, 14130, -4536], base := 10, partial_sum := 0, terms := [[[1], [1, -14, 49, -36], [1, -34, 460, -3166, 11815, -23728, 23724, -9072], 0, 0, []], [[1], [1, -19, 113, -221, 126], [1, -29, 321, -1711, 4586, -5760, 2592], 0, 0, []], [[1], [1, -22, 167, -506, 504], [1, -26, 246, -1048, 2105, -1926, 648], 0, 0, []]]}

end A016291

/-! ## A016291.P7320259145268761594

`(A002451(n)+(A274870(2*(n+3))+A274869(2*(n+3)))/3)/2`
-/

namespace A016291.P7320259145268761594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A002451 n : ℚ) + (A274870 (2 * (n + 3)) + A274869 (2 * (n + 3)) : ℚ) / 3) / 2

end

end A016291.P7320259145268761594

namespace A016291

/-- `(A002451(n)+(A274870(2*(n+3))+A274869(2*(n+3)))/3)/2` -/
def P7320259145268761594.Spec : Prop :=
  ∀ n, P7320259145268761594.a n = (A016291 n : ℚ)

end A016291

/-! ## A016291.P3341540560754754860

`(A002451(n)+A021079(n)+A021864(n)-A021229(n))/2`
-/

namespace A016291.P3341540560754754860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002451 n + (A021079 n + (A021864 n - A021229 n)) : ℚ) / 2

end

end A016291.P3341540560754754860

namespace A016291

/-- `(A002451(n)+A021079(n)+A021864(n)-A021229(n))/2` -/
def P3341540560754754860.Spec : Prop :=
  ∀ n, P3341540560754754860.a n = (A016291 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3341540560754754860.correct : P3341540560754754860.Spec := by
  sequence_tactic Tactics.common_recurrence [A016291] [A016291.P3341540560754754860.a, A016291.P9334884809034888499.a] [A002451, A002451.P3369278863301505239.a, A021079, A021079.P17985615466560573406.a, A021229, A021229.P11328576648863332156.a, A021864, A021864.P2308451394105468355.a] {expansion := "canonical", numerator := [1], denominator := [1, -15, 62, -72], common := [1, -43, 790, -8138, 51893, -213407, 571492, -981100, 1030672, -597312, 145152], part := [1, -43, 790, -8138, 51893, -213407, 571492, -981100, 1030672, -597312, 145152], cofactor := [1, -28, 308, -1710, 5131, -8246, 6560, -2016], base := 10, partial_sum := 0, terms := [[[1], [1, -14, 49, -36], [1, -29, 335, -1991, 6560, -11948, 11104, -4032], 0, 0, []], [[1], [1, -14, 63, -106, 56], [1, -29, 321, -1711, 4586, -5760, 2592], 0, 0, []], [[1], [1, -19, 113, -221, 126], [1, -24, 221, -1006, 2376, -2720, 1152], 0, 0, []], [[1], [1, -21, 147, -379, 252], [1, -22, 181, -724, 1492, -1504, 576], 0, 0, []]]}

end A016291

/-!
# A016292: Expansion of 1/((1-2x)*(1-4x)*(1-10x)).

The programs for A016292, the canonical program `A016292.P6120383340727097075` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016292 has offset 0).

The definition of A016292 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+68x^2-80x^3))` (program `A016292.P6120383340727097075`, by `A016292.P6120383340727097075.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016292.P6120383340727097075

`ogf(1/(1-16x+68x^2-80x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016292

/-- `ogf(1/(1-16x+68x^2-80x^3))` -/
def P6120383340727097075.Spec : Prop :=
  ∀ n, P6120383340727097075.a n = A016292 n

theorem P6120383340727097075.correct : P6120383340727097075.Spec := by
  intro n
  simp only [A016292]

end A016292

/-! ## A016292.P15603484581278240016

`1/4*2^n-4/3*4^n+25/12*10^n`
-/

namespace A016292.P15603484581278240016
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 4 * (2 ^ n : ℚ) - (4 : ℚ) / 3 * (4 ^ n : ℚ) + (25 : ℚ) / 12 * (10 ^ n : ℚ)

end

end A016292.P15603484581278240016

namespace A016292

/-- `1/4*2^n-4/3*4^n+25/12*10^n` -/
def P15603484581278240016.Spec : Prop :=
  ∀ n, P15603484581278240016.a n = (A016292 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15603484581278240016.correct : P15603484581278240016.Spec := by
  sequence_tactic Tactics.generating_function [A016292] [A016292.P15603484581278240016.a, A016292.P6120383340727097075.a] [] {numerator := [1], denominator := [1, -16, 68, -80], expansion := "canonical", features := []}

end A016292

/-! ## A016292.P12222117223438532849

`16*a(n-1)-68*a(n-2)+80*a(n-3)` with `a(0)=1, a(1)=16, a(2)=188`
-/

namespace A016292.P12222117223438532849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16, 188] fun n a =>
  16 * a (n - 1) - 68 * a (n - 2) + 80 * a (n - 3)

end

end A016292.P12222117223438532849

namespace A016292

/-- `16*a(n-1)-68*a(n-2)+80*a(n-3)` -/
def P12222117223438532849.Spec : Prop :=
  ∀ n, P12222117223438532849.a n = A016292 n

/-- Found by the tactic `generating_function`. -/
theorem P12222117223438532849.correct : P12222117223438532849.Spec := by
  sequence_tactic Tactics.generating_function [A016292] [A016292.P12222117223438532849.a, A016292.P6120383340727097075.a] [] {numerator := [1], denominator := [1, -16, 68, -80], expansion := "canonical", seeds := 3, shifts := [1, 2, 3], features := []}

end A016292

/-! ## A016292.P14695287843481946638

`2^n*∑[A016127(n)]`
-/

namespace A016292.P14695287843481946638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016127 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016292.P14695287843481946638

namespace A016292

/-- `2^n*∑[A016127(n)]` -/
def P14695287843481946638.Spec : Prop :=
  ∀ n, P14695287843481946638.a n = A016292 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14695287843481946638.correct : P14695287843481946638.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016292] [A016292.P14695287843481946638.f1, A016292.P14695287843481946638.a, A016292.P6120383340727097075.a] [A016127, A016127.P11311616760606984199.a]

end A016292

/-! ## A016292.P18111189647792828728

`A000079(n)*A016198(n)`
-/

namespace A016292.P18111189647792828728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A016198 n

end

end A016292.P18111189647792828728

namespace A016292

/-- `A000079(n)*A016198(n)` -/
def P18111189647792828728.Spec : Prop :=
  ∀ n, P18111189647792828728.a n = A016292 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18111189647792828728.correct : P18111189647792828728.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016292] [A016292.P18111189647792828728.a, A016292.P6120383340727097075.a] [A000079, A000079.P10855139691139572931.a, A016198, A016198.P4926417984542034305.a]

end A016292

/-! ## A016292.P14835599322469026881

`abs(A016198(n)*A122803(n))`
-/

namespace A016292.P14835599322469026881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A016198 n * A122803 n|

end

end A016292.P14835599322469026881

namespace A016292

/-- `abs(A016198(n)*A122803(n))` -/
def P14835599322469026881.Spec : Prop :=
  ∀ n, P14835599322469026881.a n = A016292 n

end A016292

/-! ## A016292.P17283480969273970335

`∑[A016127(n)]*A000079(n)`
-/

namespace A016292.P17283480969273970335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016127 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A016292.P17283480969273970335

namespace A016292

/-- `∑[A016127(n)]*A000079(n)` -/
def P17283480969273970335.Spec : Prop :=
  ∀ n, P17283480969273970335.a n = A016292 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17283480969273970335.correct : P17283480969273970335.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016292] [A016292.P17283480969273970335.f1, A016292.P17283480969273970335.a, A016292.P6120383340727097075.a] [A000079, A000079.P10855139691139572931.a, A016127, A016127.P11311616760606984199.a]

end A016292

/-! ## A016292.P10018585703818788784

`(A021092(n)+A016225(n))/2`
-/

namespace A016292.P10018585703818788784
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021092 n + A016225 n : ℚ) / 2

end

end A016292.P10018585703818788784

namespace A016292

/-- `(A021092(n)+A016225(n))/2` -/
def P10018585703818788784.Spec : Prop :=
  ∀ n, P10018585703818788784.a n = (A016292 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10018585703818788784.correct : P10018585703818788784.Spec := by
  sequence_tactic Tactics.common_recurrence [A016292] [A016292.P10018585703818788784.a, A016292.P6120383340727097075.a] [A016225, A016225.P13761311199362023966.a, A021092, A021092.P7941050826969412147.a] {expansion := "canonical", numerator := [1], denominator := [1, -16, 68, -80], common := [1, -31, 362, -2004, 5512, -7040, 3200], part := [1, -31, 362, -2004, 5512, -7040, 3200], cofactor := [1, -15, 54, -40], base := 6, partial_sum := 0, terms := [[[1], [1, -15, 54, -40], [1, -16, 68, -80], 0, 0, []], [[1], [1, -17, 84, -148, 80], [1, -14, 40], 0, 0, []]]}

end A016292

/-! ## A016292.P15058847675021126864

`A016198(n)*A122803(n)/A033999(n)`
-/

namespace A016292.P15058847675021126864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016198 n * A122803 n : ℚ) / (A033999 n : ℚ)

end

end A016292.P15058847675021126864

namespace A016292

/-- `A016198(n)*A122803(n)/A033999(n)` -/
def P15058847675021126864.Spec : Prop :=
  ∀ n, P15058847675021126864.a n = (A016292 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P15058847675021126864.correct : P15058847675021126864.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A016292] [A016292.P15058847675021126864.a, A016292.P6120383340727097075.a] [A016198, A016198.P4926417984542034305.a, A033999, A033999.P17703899380244199787.a, A122803, A122803.P220057073400853330.a]

end A016292

/-! ## A016292.P12618955590872062273

`gcd(A016198(n)*A122803(n), A000038(n))`
-/

namespace A016292.P12618955590872062273
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A016198 n * A122803 n) (A000038 n)

end

end A016292.P12618955590872062273

namespace A016292

/-- `gcd(A016198(n)*A122803(n), A000038(n))` -/
def P12618955590872062273.Spec : Prop :=
  ∀ n, (P12618955590872062273.a n : ℤ) = A016292 n

end A016292

/-!
# A016293: Expansion of 1 / ((1-2*x) * (1-4*x) * (1-11*x)).

The programs for A016293, the canonical program `A016293.P10745021113694873338` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016293 has offset 0).

The definition of A016293 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+74x^2-88x^3))` (program `A016293.P10745021113694873338`, by `A016293.P10745021113694873338.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016293.P10745021113694873338

`ogf(1/(1-17x+74x^2-88x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016293

/-- `ogf(1/(1-17x+74x^2-88x^3))` -/
def P10745021113694873338.Spec : Prop :=
  ∀ n, P10745021113694873338.a n = A016293 n

theorem P10745021113694873338.correct : P10745021113694873338.Spec := by
  intro n
  simp only [A016293]

end A016293

/-! ## A016293.P795896110269082573

`15*a(n-1)-44*a(n-2)+2^n` with `a(0)=1, a(1)=17`
-/

namespace A016293.P795896110269082573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  15 * a (n - 1) - 44 * a (n - 2) + (2 ^ n : ℤ)

end

end A016293.P795896110269082573

namespace A016293

/-- `15*a(n-1)-44*a(n-2)+2^n` -/
def P795896110269082573.Spec : Prop :=
  ∀ n, P795896110269082573.a n = A016293 n

/-- Found by the tactic `generating_function`. -/
theorem P795896110269082573.correct : P795896110269082573.Spec := by
  sequence_tactic Tactics.generating_function [A016293] [A016293.P795896110269082573.a, A016293.P10745021113694873338.a] [] {numerator := [1], denominator := [1, -17, 74, -88], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016293

/-! ## A016293.P137030057940345673

`2^(n+1)/9-8*4^n/7+11^(n+2)/63`
-/

namespace A016293.P137030057940345673
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℚ) / 9 - (8 * 4 ^ n : ℚ) / 7 + (11 ^ (n + 2) : ℚ) / 63

end

end A016293.P137030057940345673

namespace A016293

/-- `2^(n+1)/9-8*4^n/7+11^(n+2)/63` -/
def P137030057940345673.Spec : Prop :=
  ∀ n, P137030057940345673.a n = (A016293 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P137030057940345673.correct : P137030057940345673.Spec := by
  sequence_tactic Tactics.generating_function [A016293] [A016293.P137030057940345673.a, A016293.P10745021113694873338.a] [] {numerator := [1], denominator := [1, -17, 74, -88], expansion := "canonical", features := []}

end A016293

/-! ## A016293.P3129081573548594325

`Δ[(A016226(n)-A016206(n))/2]`
-/

namespace A016293.P3129081573548594325
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016226 n - A016206 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016293.P3129081573548594325

namespace A016293

/-- `Δ[(A016226(n)-A016206(n))/2]` -/
def P3129081573548594325.Spec : Prop :=
  ∀ n, P3129081573548594325.a n = (A016293 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3129081573548594325.correct : P3129081573548594325.Spec := by
  sequence_tactic Tactics.common_recurrence [A016293] [A016293.P3129081573548594325.f1, A016293.P3129081573548594325.a, A016293.P10745021113694873338.a] [A016206, A016206.P1387093161979373157.a, A016226, A016226.P15509650281909040958.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 74, -88], common := [1, -31, 347, -1741, 4196, -4708, 1936], part := [1, -31, 347, -1741, 4196, -4708, 1936], cofactor := [1, -14, 35, -22], base := 6, partial_sum := 0, terms := [[[1], [1, -14, 35, -22], [1, -17, 74, -88], 0, 0, []], [[1], [1, -14, 35, -22], [1, -17, 74, -88], 1, 0, []], [[1], [1, -16, 59, -44], [1, -15, 48, -44], 0, 0, []], [[1], [1, -16, 59, -44], [1, -15, 48, -44], 1, 0, []]]}

end A016293

/-! ## A016293.P16673205651093531791

`(A016158(n+1)-A016135(n+1))/2`
-/

namespace A016293.P16673205651093531791
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016158 (n + 1) - A016135 (n + 1) : ℚ) / 2

end

end A016293.P16673205651093531791

namespace A016293

/-- `(A016158(n+1)-A016135(n+1))/2` -/
def P16673205651093531791.Spec : Prop :=
  ∀ n, P16673205651093531791.a n = (A016293 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16673205651093531791.correct : P16673205651093531791.Spec := by
  sequence_tactic Tactics.common_recurrence [A016293] [A016293.P16673205651093531791.a, A016293.P10745021113694873338.a] [A016135, A016135.P11266976335477864340.a, A016158, A016158.P1170342684443735014.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 74, -88], common := [1, -17, 74, -88], part := [1, -17, 74, -88], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1], [1, -13, 22], [1, -4], 1, 0, []], [[1], [1, -15, 44], [1, -2], 1, 0, []]]}

end A016293

/-!
# A016294: Expansion of 1/((1-2x)(1-4x)(1-12x)).

The programs for A016294, the canonical program `A016294.P9847724962132142562` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016294 has offset 0).

The definition of A016294 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+80x^2-96x^3))` (program `A016294.P9847724962132142562`, by `A016294.P9847724962132142562.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016294.P9847724962132142562

`ogf(1/(1-18x+80x^2-96x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016294

/-- `ogf(1/(1-18x+80x^2-96x^3))` -/
def P9847724962132142562.Spec : Prop :=
  ∀ n, P9847724962132142562.a n = A016294 n

theorem P9847724962132142562.correct : P9847724962132142562.Spec := by
  intro n
  simp only [A016294]

end A016294

/-! ## A016294.P16893392842862911908

`16*a(n-1)-48*a(n-2)+2^n` with `a(0)=1, a(1)=18`
-/

namespace A016294.P16893392842862911908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  16 * a (n - 1) - 48 * a (n - 2) + (2 ^ n : ℤ)

end

end A016294.P16893392842862911908

namespace A016294

/-- `16*a(n-1)-48*a(n-2)+2^n` -/
def P16893392842862911908.Spec : Prop :=
  ∀ n, P16893392842862911908.a n = A016294 n

/-- Found by the tactic `generating_function`. -/
theorem P16893392842862911908.correct : P16893392842862911908.Spec := by
  sequence_tactic Tactics.generating_function [A016294] [A016294.P16893392842862911908.a, A016294.P9847724962132142562.a] [] {numerator := [1], denominator := [1, -18, 80, -96], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016294

/-! ## A016294.P1830453680987632198

`9*12^n/5+2^n/5-4^n`
-/

namespace A016294.P1830453680987632198
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * 12 ^ n : ℚ) / 5 + (2 ^ n : ℚ) / 5 - (4 ^ n : ℚ)

end

end A016294.P1830453680987632198

namespace A016294

/-- `9*12^n/5+2^n/5-4^n` -/
def P1830453680987632198.Spec : Prop :=
  ∀ n, P1830453680987632198.a n = (A016294 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1830453680987632198.correct : P1830453680987632198.Spec := by
  sequence_tactic Tactics.generating_function [A016294] [A016294.P1830453680987632198.a, A016294.P9847724962132142562.a] [] {numerator := [1], denominator := [1, -18, 80, -96], expansion := "canonical", features := []}

end A016294

/-! ## A016294.P18242108040050557932

`2^n*A016200(n)`
-/

namespace A016294.P18242108040050557932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016200 n

end

end A016294.P18242108040050557932

namespace A016294

/-- `2^n*A016200(n)` -/
def P18242108040050557932.Spec : Prop :=
  ∀ n, P18242108040050557932.a n = A016294 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18242108040050557932.correct : P18242108040050557932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016294] [A016294.P18242108040050557932.a, A016294.P9847724962132142562.a] [A016200, A016200.P6171531235258922616.a]

end A016294

/-! ## A016294.P13962121791529297916

`lcm(∑[2^n*∑[3^n]], A000079(n))`
-/

namespace A016294.P13962121791529297916
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A000079 n)

end

end A016294.P13962121791529297916

namespace A016294

/-- `lcm(∑[2^n*∑[3^n]], A000079(n))` -/
def P13962121791529297916.Spec : Prop :=
  ∀ n, (P13962121791529297916.a n : ℤ) = A016294 n

end A016294

/-! ## A016294.P16581638732926778552

`∑[∑[lcm(2, 3^n)/2]/2^-n]*A112032(2*n+1)`
-/

namespace A016294.P16581638732926778552
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (3 ^ n) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) / (2 : ℚ) ^ (-(n : ℤ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A112032 (2 * n + 1) : ℚ)

end

end A016294.P16581638732926778552

namespace A016294

/-- `∑[∑[lcm(2, 3^n)/2]/2^-n]*A112032(2*n+1)` -/
def P16581638732926778552.Spec : Prop :=
  ∀ n, P16581638732926778552.a n = (A016294 n : ℚ)

end A016294

/-! ## A016294.P5930291485815001011

`∑[A016129(n)]*A000079(n)`
-/

namespace A016294.P5930291485815001011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A016294.P5930291485815001011

namespace A016294

/-- `∑[A016129(n)]*A000079(n)` -/
def P5930291485815001011.Spec : Prop :=
  ∀ n, P5930291485815001011.a n = A016294 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5930291485815001011.correct : P5930291485815001011.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016294] [A016294.P5930291485815001011.f1, A016294.P5930291485815001011.a, A016294.P9847724962132142562.a] [A000079, A000079.P10855139691139572931.a, A016129, A016129.P10937960504158751688.a]

end A016294

/-! ## A016294.P17035278428264460239

`lcm(∑[A016129(n)], A122803(n))`
-/

namespace A016294.P17035278428264460239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016129 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (∑ j ∈ Finset.range (n + 1), f1 j) (A122803 n)

end

end A016294.P17035278428264460239

namespace A016294

/-- `lcm(∑[A016129(n)], A122803(n))` -/
def P17035278428264460239.Spec : Prop :=
  ∀ n, (P17035278428264460239.a n : ℤ) = A016294 n

end A016294

/-!
# A016295: Expansion of 1/((1 - 2*x)*(1 - 5*x)*(1 - 6*x)).

The programs for A016295, the canonical program `A016295.P3620322207642147741` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016295 has offset 0).

The definition of A016295 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-13x+52x^2-60x^3))` (program `A016295.P3620322207642147741`, by `A016295.P3620322207642147741.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016295.P8125767538681755015

`7*a(n-1)-10*a(n-2)+6^n` with `a(0)=1, a(1)=13`
-/

namespace A016295.P8125767538681755015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13] fun n a =>
  7 * a (n - 1) - 10 * a (n - 2) + (6 ^ n : ℤ)

end

end A016295.P8125767538681755015

namespace A016295

/-- `7*a(n-1)-10*a(n-2)+6^n` -/
def P8125767538681755015.Spec : Prop :=
  ∀ n, P8125767538681755015.a n = A016295 n

/-- Found by the tactic `generating_function`. -/
theorem P8125767538681755015.correct : P8125767538681755015.Spec := by
  sequence_tactic Tactics.generating_function [A016295] [A016295.P8125767538681755015.a, A016295.P3620322207642147741.a] [] {numerator := [1], denominator := [1, -13, 52, -60], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016295

/-! ## A016295.P1552397373542060354

`A016129(n+1)-A016127(n+1)`
-/

namespace A016295.P1552397373542060354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016129 (n + 1) - A016127 (n + 1)

end

end A016295.P1552397373542060354

namespace A016295

/-- `A016129(n+1)-A016127(n+1)` -/
def P1552397373542060354.Spec : Prop :=
  ∀ n, P1552397373542060354.a n = A016295 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1552397373542060354.correct : P1552397373542060354.Spec := by
  sequence_tactic Tactics.common_recurrence [A016295] [A016295.P1552397373542060354.a, A016295.P3620322207642147741.a] [A016127, A016127.P11311616760606984199.a, A016129, A016129.P10937960504158751688.a] {expansion := "canonical", numerator := [1], denominator := [1, -13, 52, -60], common := [1, -13, 52, -60], part := [1, -13, 52, -60], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1], [1, -7, 10], [1, -6], 1, 0, []], [[1], [1, -8, 12], [1, -5], 1, 0, []]]}

end A016295

/-! ## A016295.P3620322207642147741

`ogf(1/(1-13x+52x^2-60x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016295

/-- `ogf(1/(1-13x+52x^2-60x^3))` -/
def P3620322207642147741.Spec : Prop :=
  ∀ n, P3620322207642147741.a n = A016295 n

theorem P3620322207642147741.correct : P3620322207642147741.Spec := by
  intro n
  simp only [A016295]

end A016295

/-! ## A016295.P10008391907399708808

`A005062(n+1)+a(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A016295.P10008391907399708808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A005062 (n + 1) + (a (n - 1) + a (n - 1))

end

end A016295.P10008391907399708808

namespace A016295

/-- `A005062(n+1)+a(n-1)+a(n-1)` -/
def P10008391907399708808.Spec : Prop :=
  ∀ n, P10008391907399708808.a n = A016295 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10008391907399708808.correct : P10008391907399708808.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016295] [A016295.P10008391907399708808.a, A016295.P3620322207642147741.a] [A005062, A005062.P7032567066321491039.a]

end A016295

/-! ## A016295.P7597439453954167936

`Δ[A016200(n)-A016198(n)]`
-/

namespace A016295.P7597439453954167936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016200 n - A016198 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016295.P7597439453954167936

namespace A016295

/-- `Δ[A016200(n)-A016198(n)]` -/
def P7597439453954167936.Spec : Prop :=
  ∀ n, P7597439453954167936.a n = A016295 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7597439453954167936.correct : P7597439453954167936.Spec := by
  sequence_tactic Tactics.common_recurrence [A016295] [A016295.P7597439453954167936.f1, A016295.P7597439453954167936.a, A016295.P3620322207642147741.a] [A016198, A016198.P4926417984542034305.a, A016200, A016200.P6171531235258922616.a] {expansion := "canonical", numerator := [1], denominator := [1, -13, 52, -60], common := [1, -21, 173, -707, 1494, -1540, 600], part := [1, -21, 173, -707, 1494, -1540, 600], cofactor := [1, -8, 17, -10], base := 6, partial_sum := 0, terms := [[[1], [1, -8, 17, -10], [1, -13, 52, -60], 0, 0, []], [[1], [1, -8, 17, -10], [1, -13, 52, -60], 1, 0, []], [[1], [1, -9, 20, -12], [1, -12, 45, -50], 0, 0, []], [[1], [1, -9, 20, -12], [1, -12, 45, -50], 1, 0, []]]}

end A016295

/-! ## A016295.P14819013385640734386

`2*A016296(n)-A016304(n)`
-/

namespace A016295.P14819013385640734386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016296 n - A016304 n

end

end A016295.P14819013385640734386

namespace A016295

/-- `2*A016296(n)-A016304(n)` -/
def P14819013385640734386.Spec : Prop :=
  ∀ n, P14819013385640734386.a n = A016295 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14819013385640734386.correct : P14819013385640734386.Spec := by
  sequence_tactic Tactics.common_recurrence [A016295] [A016295.P14819013385640734386.a, A016295.P3620322207642147741.a] [A016296, A016296.P14472339762622013823.a, A016304, A016304.P17050932384313392448.a] {expansion := "canonical", numerator := [1], denominator := [1, -13, 52, -60], common := [1, -27, 293, -1625, 4818, -7180, 4200], part := [1, -27, 293, -1625, 4818, -7180, 4200], cofactor := [1, -14, 59, -70], base := 6, partial_sum := 0, terms := [[[1], [1, -14, 59, -70], [1, -13, 52, -60], 0, 0, []], [[1], [1, -15, 68, -84], [1, -12, 45, -50], 0, 0, []]]}

end A016295

/-! ## A016295.P6026379581968618944

`A019747(n)/A000079(n)`
-/

namespace A016295.P6026379581968618944
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019747 n : ℚ) / (A000079 n : ℚ)

end

end A016295.P6026379581968618944

namespace A016295

/-- `A019747(n)/A000079(n)` -/
def P6026379581968618944.Spec : Prop :=
  ∀ n, P6026379581968618944.a n = (A016295 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P6026379581968618944.correct : P6026379581968618944.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A016295] [A016295.P6026379581968618944.a, A016295.P3620322207642147741.a] [A000079, A000079.P10855139691139572931.a, A019747, A019747.P2158911123553019833.a]

end A016295

/-! ## A016295.P15253787089245491064

`A019747(n)/A087207(A000040(n+1))`
-/

namespace A016295.P15253787089245491064
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019747 n : ℚ) / (A087207 (A000040 (n + 1)).toNat : ℚ)

end

end A016295.P15253787089245491064

namespace A016295

/-- `A019747(n)/A087207(A000040(n+1))` -/
def P15253787089245491064.Spec : Prop :=
  ∀ n, P15253787089245491064.a n = (A016295 n : ℚ)

end A016295

/-!
# A016296: Expansion of g.f. 1/((1 - 2*x)*(1 - 5*x)*(1 - 7*x)).

The programs for A016296, the canonical program `A016296.P14472339762622013823` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016296 has offset 0).

The definition of A016296 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+59x^2-70x^3))` (program `A016296.P14472339762622013823`, by `A016296.P14472339762622013823.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016296.P14472339762622013823

`ogf(1/(1-14x+59x^2-70x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016296

/-- `ogf(1/(1-14x+59x^2-70x^3))` -/
def P14472339762622013823.Spec : Prop :=
  ∀ n, P14472339762622013823.a n = A016296 n

theorem P14472339762622013823.correct : P14472339762622013823.Spec := by
  intro n
  simp only [A016296]

end A016296

/-! ## A016296.P8265631745306333220

`12*a(n-1)-35*a(n-2)+2^n` with `a(0)=1, a(1)=14`
-/

namespace A016296.P8265631745306333220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14] fun n a =>
  12 * a (n - 1) - 35 * a (n - 2) + (2 ^ n : ℤ)

end

end A016296.P8265631745306333220

namespace A016296

/-- `12*a(n-1)-35*a(n-2)+2^n` -/
def P8265631745306333220.Spec : Prop :=
  ∀ n, P8265631745306333220.a n = A016296 n

/-- Found by the tactic `generating_function`. -/
theorem P8265631745306333220.correct : P8265631745306333220.Spec := by
  sequence_tactic Tactics.generating_function [A016296] [A016296.P8265631745306333220.a, A016296.P14472339762622013823.a] [] {numerator := [1], denominator := [1, -14, 59, -70], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016296

/-! ## A016296.P14345044139351248304

`A016161(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016296.P14345044139351248304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016161 n + 2 * a (n - 1)

end

end A016296.P14345044139351248304

namespace A016296

/-- `A016161(n)+2*a(n-1)` -/
def P14345044139351248304.Spec : Prop :=
  ∀ n, P14345044139351248304.a n = A016296 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14345044139351248304.correct : P14345044139351248304.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016296] [A016296.P14345044139351248304.a, A016296.P14472339762622013823.a] [A016161, A016161.P18123315951589382043.a]

end A016296

/-! ## A016296.P17343554411307935482

`A016127(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A016296.P17343554411307935482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016127 n + 7 * a (n - 1)

end

end A016296.P17343554411307935482

namespace A016296

/-- `A016127(n)+7*a(n-1)` -/
def P17343554411307935482.Spec : Prop :=
  ∀ n, P17343554411307935482.a n = A016296 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17343554411307935482.correct : P17343554411307935482.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016296] [A016296.P17343554411307935482.a, A016296.P14472339762622013823.a] [A016127, A016127.P11311616760606984199.a]

end A016296

/-! ## A016296.P3038026732225093838

`2*A016276(n)-A016273(n)`
-/

namespace A016296.P3038026732225093838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016276 n - A016273 n

end

end A016296.P3038026732225093838

namespace A016296

/-- `2*A016276(n)-A016273(n)` -/
def P3038026732225093838.Spec : Prop :=
  ∀ n, P3038026732225093838.a n = A016296 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3038026732225093838.correct : P3038026732225093838.Spec := by
  sequence_tactic Tactics.common_recurrence [A016296] [A016296.P3038026732225093838.a, A016296.P14472339762622013823.a] [A016273, A016273.P7529474171696526174.a, A016276, A016276.P12987353142247608090.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 59, -70], common := [1, -24, 230, -1124, 2949, -3940, 2100], part := [1, -24, 230, -1124, 2949, -3940, 2100], cofactor := [1, -10, 31, -30], base := 6, partial_sum := 0, terms := [[[1], [1, -10, 31, -30], [1, -14, 59, -70], 0, 0, []], [[1], [1, -12, 41, -42], [1, -12, 45, -50], 0, 0, []]]}

end A016296

/-! ## A016296.P13148198627563049535

`(A016304(n)+A016295(n))/2`
-/

namespace A016296.P13148198627563049535
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016304 n + A016295 n : ℚ) / 2

end

end A016296.P13148198627563049535

namespace A016296

/-- `(A016304(n)+A016295(n))/2` -/
def P13148198627563049535.Spec : Prop :=
  ∀ n, P13148198627563049535.a n = (A016296 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13148198627563049535.correct : P13148198627563049535.Spec := by
  sequence_tactic Tactics.common_recurrence [A016296] [A016296.P13148198627563049535.a, A016296.P14472339762622013823.a] [A016295, A016295.P3620322207642147741.a, A016304, A016304.P17050932384313392448.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 59, -70], common := [1, -27, 293, -1625, 4818, -7180, 4200], part := [1, -27, 293, -1625, 4818, -7180, 4200], cofactor := [1, -13, 52, -60], base := 6, partial_sum := 0, terms := [[[1], [1, -13, 52, -60], [1, -14, 59, -70], 0, 0, []], [[1], [1, -15, 68, -84], [1, -12, 45, -50], 0, 0, []]]}

end A016296

/-! ## A016296.P8112389306241221685

`(A016130(n+1)-A016127(n+1))/2`
-/

namespace A016296.P8112389306241221685
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016130 (n + 1) - A016127 (n + 1) : ℚ) / 2

end

end A016296.P8112389306241221685

namespace A016296

/-- `(A016130(n+1)-A016127(n+1))/2` -/
def P8112389306241221685.Spec : Prop :=
  ∀ n, P8112389306241221685.a n = (A016296 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P8112389306241221685.correct : P8112389306241221685.Spec := by
  sequence_tactic Tactics.common_recurrence [A016296] [A016296.P8112389306241221685.a, A016296.P14472339762622013823.a] [A016127, A016127.P11311616760606984199.a, A016130, A016130.P3892296667253208942.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 59, -70], common := [1, -14, 59, -70], part := [1, -14, 59, -70], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1], [1, -7, 10], [1, -7], 1, 0, []], [[1], [1, -9, 14], [1, -5], 1, 0, []]]}

end A016296

/-! ## A016296.P4309913450564205472

`A016130(n)+A016161(n)-A016127(n)`
-/

namespace A016296.P4309913450564205472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016130 n + (A016161 n - A016127 n)

end

end A016296.P4309913450564205472

namespace A016296

/-- `A016130(n)+A016161(n)-A016127(n)` -/
def P4309913450564205472.Spec : Prop :=
  ∀ n, P4309913450564205472.a n = A016296 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4309913450564205472.correct : P4309913450564205472.Spec := by
  sequence_tactic Tactics.common_recurrence [A016296] [A016296.P4309913450564205472.a, A016296.P14472339762622013823.a] [A016127, A016127.P11311616760606984199.a, A016130, A016130.P3892296667253208942.a, A016161, A016161.P18123315951589382043.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 59, -70], common := [1, -14, 59, -70], part := [1, -14, 59, -70], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1], [1, -7, 10], [1, -7], 0, 0, []], [[1], [1, -9, 14], [1, -5], 0, 0, []], [[1], [1, -12, 35], [1, -2], 0, 0, []]]}

end A016296

/-! ## A016296.P423142127986617325

`2*A016311(n)-A019928(n)`
-/

namespace A016296.P423142127986617325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016311 n - A019928 n

end

end A016296.P423142127986617325

namespace A016296

/-- `2*A016311(n)-A019928(n)` -/
def P423142127986617325.Spec : Prop :=
  ∀ n, P423142127986617325.a n = A016296 n

/-- Found by the tactic `common_recurrence`. -/
theorem P423142127986617325.correct : P423142127986617325.Spec := by
  sequence_tactic Tactics.common_recurrence [A016296] [A016296.P423142127986617325.a, A016296.P14472339762622013823.a] [A016311, A016311.P7022180125595213816.a, A019928, A019928.P15031355812318697502.a] {expansion := "canonical", numerator := [1], denominator := [1, -14, 59, -70], common := [1, -31, 383, -2389, 7832, -12628, 7840], part := [1, -31, 383, -2389, 7832, -12628, 7840], cofactor := [1, -17, 86, -112], base := 6, partial_sum := 0, terms := [[[1], [1, -17, 86, -112], [1, -14, 59, -70], 0, 0, []], [[1], [1, -20, 131, -280], [1, -11, 32, -28], 0, 0, []]]}

end A016296

/-!
# A016297: Expansion of 1/((1-2*x) * (1-5*x) * (1-8*x)).

The programs for A016297, the canonical program `A016297.P4364611020213193519` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016297 has offset 0).

The definition of A016297 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+66x^2-80x^3))` (program `A016297.P4364611020213193519`, by `A016297.P4364611020213193519.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016297.P4364611020213193519

`ogf(1/(1-15x+66x^2-80x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016297

/-- `ogf(1/(1-15x+66x^2-80x^3))` -/
def P4364611020213193519.Spec : Prop :=
  ∀ n, P4364611020213193519.a n = A016297 n

theorem P4364611020213193519.correct : P4364611020213193519.Spec := by
  intro n
  simp only [A016297]

end A016297

/-! ## A016297.P9525863879766117420

`13*a(n-1)-40*a(n-2)+2^n` with `a(0)=1, a(1)=15`
-/

namespace A016297.P9525863879766117420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  13 * a (n - 1) - 40 * a (n - 2) + (2 ^ n : ℤ)

end

end A016297.P9525863879766117420

namespace A016297

/-- `13*a(n-1)-40*a(n-2)+2^n` -/
def P9525863879766117420.Spec : Prop :=
  ∀ n, P9525863879766117420.a n = A016297 n

/-- Found by the tactic `generating_function`. -/
theorem P9525863879766117420.correct : P9525863879766117420.Spec := by
  sequence_tactic Tactics.generating_function [A016297] [A016297.P9525863879766117420.a, A016297.P4364611020213193519.a] [] {numerator := [1], denominator := [1, -15, 66, -80], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016297

/-! ## A016297.P4220667476202072639

`4*8^(n+1)/9+2^(n+1)/9-5^(n+2)/9`
-/

namespace A016297.P4220667476202072639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * 8 ^ (n + 1) : ℚ) / 9 + (2 ^ (n + 1) : ℚ) / 9 - (5 ^ (n + 2) : ℚ) / 9

end

end A016297.P4220667476202072639

namespace A016297

/-- `4*8^(n+1)/9+2^(n+1)/9-5^(n+2)/9` -/
def P4220667476202072639.Spec : Prop :=
  ∀ n, P4220667476202072639.a n = (A016297 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4220667476202072639.correct : P4220667476202072639.Spec := by
  sequence_tactic Tactics.generating_function [A016297] [A016297.P4220667476202072639.a, A016297.P4364611020213193519.a] [] {numerator := [1], denominator := [1, -15, 66, -80], expansion := "canonical", features := []}

end A016297

/-! ## A016297.P9279301916334371063

`A225468(∑[n+2]+3)`
-/

namespace A016297.P9279301916334371063
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225468 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A016297.P9279301916334371063

namespace A016297

/-- `A225468(∑[n+2]+3)` -/
def P9279301916334371063.Spec : Prop :=
  ∀ n, P9279301916334371063.a n = A016297 n

end A016297

/-!
# A016298: Expansion of 1/((1-2x)(1-5x)(1-9x)).

The programs for A016298, the canonical program `A016298.P4630635340952147726` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016298 has offset 0).

The definition of A016298 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+73x^2-90x^3))` (program `A016298.P4630635340952147726`, by `A016298.P4630635340952147726.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016298.P4630635340952147726

`ogf(1/(1-16x+73x^2-90x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016298

/-- `ogf(1/(1-16x+73x^2-90x^3))` -/
def P4630635340952147726.Spec : Prop :=
  ∀ n, P4630635340952147726.a n = A016298 n

theorem P4630635340952147726.correct : P4630635340952147726.Spec := by
  intro n
  simp only [A016298]

end A016298

/-! ## A016298.P10093680459180150524

`14*a(n-1)-45*a(n-2)+2^n` with `a(0)=1, a(1)=16`
-/

namespace A016298.P10093680459180150524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n a =>
  14 * a (n - 1) - 45 * a (n - 2) + (2 ^ n : ℤ)

end

end A016298.P10093680459180150524

namespace A016298

/-- `14*a(n-1)-45*a(n-2)+2^n` -/
def P10093680459180150524.Spec : Prop :=
  ∀ n, P10093680459180150524.a n = A016298 n

/-- Found by the tactic `generating_function`. -/
theorem P10093680459180150524.correct : P10093680459180150524.Spec := by
  sequence_tactic Tactics.generating_function [A016298] [A016298.P10093680459180150524.a, A016298.P4630635340952147726.a] [] {numerator := [1], denominator := [1, -16, 73, -90], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016298

/-! ## A016298.P7274002678346663789

`2^(n+2)/21+9^(n+2)/28-5^(n+2)/12`
-/

namespace A016298.P7274002678346663789
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℚ) / 21 + (9 ^ (n + 2) : ℚ) / 28 - (5 ^ (n + 2) : ℚ) / 12

end

end A016298.P7274002678346663789

namespace A016298

/-- `2^(n+2)/21+9^(n+2)/28-5^(n+2)/12` -/
def P7274002678346663789.Spec : Prop :=
  ∀ n, P7274002678346663789.a n = (A016298 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7274002678346663789.correct : P7274002678346663789.Spec := by
  sequence_tactic Tactics.generating_function [A016298] [A016298.P7274002678346663789.a, A016298.P4630635340952147726.a] [] {numerator := [1], denominator := [1, -16, 73, -90], expansion := "canonical", features := []}

end A016298

/-! ## A016298.P8806220798852100573

`∑[2*A016133(n)-A016127(n)]`
-/

namespace A016298.P8806220798852100573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016133 n - A016127 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016298.P8806220798852100573

namespace A016298

/-- `∑[2*A016133(n)-A016127(n)]` -/
def P8806220798852100573.Spec : Prop :=
  ∀ n, P8806220798852100573.a n = A016298 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8806220798852100573.correct : P8806220798852100573.Spec := by
  sequence_tactic Tactics.common_recurrence [A016298] [A016298.P8806220798852100573.f1, A016298.P8806220798852100573.a, A016298.P4630635340952147726.a] [A016127, A016127.P11311616760606984199.a, A016133, A016133.P5590822613162043042.a] {expansion := "canonical", numerator := [1], denominator := [1, -16, 73, -90], common := [1, -17, 89, -163, 90], part := [1, -16, 73, -90], cofactor := [1, -1], base := 4, partial_sum := 1, terms := [[[1], [1, -7, 10], [1, -9], 0, 0, []], [[1], [1, -11, 18], [1, -5], 0, 0, []]]}

end A016298

/-! ## A016298.P4293343280923331121

`(A016312(n)+A016296(n))/2`
-/

namespace A016298.P4293343280923331121
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016312 n + A016296 n : ℚ) / 2

end

end A016298.P4293343280923331121

namespace A016298

/-- `(A016312(n)+A016296(n))/2` -/
def P4293343280923331121.Spec : Prop :=
  ∀ n, P4293343280923331121.a n = (A016298 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P4293343280923331121.correct : P4293343280923331121.Spec := by
  sequence_tactic Tactics.common_recurrence [A016298] [A016298.P4293343280923331121.a, A016298.P4630635340952147726.a] [A016296, A016296.P14472339762622013823.a, A016312, A016312.P11406788407636616888.a] {expansion := "canonical", numerator := [1], denominator := [1, -16, 73, -90], common := [1, -30, 356, -2126, 6687, -10420, 6300], part := [1, -30, 356, -2126, 6687, -10420, 6300], cofactor := [1, -14, 59, -70], base := 6, partial_sum := 0, terms := [[[1], [1, -14, 59, -70], [1, -16, 73, -90], 0, 0, []], [[1], [1, -18, 95, -126], [1, -12, 45, -50], 0, 0, []]]}

end A016298

/-!
# A016299: Expansion of 1/((1-2*x)*(1-5*x)*(1-10*x)).

The programs for A016299, the canonical program `A016299.P5753995686852618426` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016299 has offset 0).

The definition of A016299 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+80x^2-100x^3))` (program `A016299.P5753995686852618426`, by `A016299.P5753995686852618426.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016299.P5753995686852618426

`ogf(1/(1-17x+80x^2-100x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016299

/-- `ogf(1/(1-17x+80x^2-100x^3))` -/
def P5753995686852618426.Spec : Prop :=
  ∀ n, P5753995686852618426.a n = A016299 n

theorem P5753995686852618426.correct : P5753995686852618426.Spec := by
  intro n
  simp only [A016299]

end A016299

/-! ## A016299.P9978041680828877189

`15*a(n-1)-50*a(n-2)+2^n` with `a(0)=1, a(1)=17`
-/

namespace A016299.P9978041680828877189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  15 * a (n - 1) - 50 * a (n - 2) + (2 ^ n : ℤ)

end

end A016299.P9978041680828877189

namespace A016299

/-- `15*a(n-1)-50*a(n-2)+2^n` -/
def P9978041680828877189.Spec : Prop :=
  ∀ n, P9978041680828877189.a n = A016299 n

/-- Found by the tactic `generating_function`. -/
theorem P9978041680828877189.correct : P9978041680828877189.Spec := by
  sequence_tactic Tactics.generating_function [A016299] [A016299.P9978041680828877189.a, A016299.P5753995686852618426.a] [] {numerator := [1], denominator := [1, -17, 80, -100], expansion := "canonical", seeds := 2, shifts := [1, 2], features := []}

end A016299

/-! ## A016299.P14347094188932393132

`1/6*(2^n-10*5^n+15*10^n)`
-/

namespace A016299.P14347094188932393132
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 6 * ((2 ^ n : ℤ) - (10 * 5 ^ n : ℤ) + (15 * 10 ^ n : ℤ) : ℚ)

end

end A016299.P14347094188932393132

namespace A016299

/-- `1/6*(2^n-10*5^n+15*10^n)` -/
def P14347094188932393132.Spec : Prop :=
  ∀ n, P14347094188932393132.a n = (A016299 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14347094188932393132.correct : P14347094188932393132.Spec := by
  sequence_tactic Tactics.generating_function [A016299] [A016299.P14347094188932393132.a, A016299.P5753995686852618426.a] [] {numerator := [1], denominator := [1, -17, 80, -100], expansion := "canonical", features := []}

end A016299

/-! ## A016299.P6315933144902938640

`A016134(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A016299.P6315933144902938640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016134 n + 5 * a (n - 1)

end

end A016299.P6315933144902938640

namespace A016299

/-- `A016134(n)+5*a(n-1)` -/
def P6315933144902938640.Spec : Prop :=
  ∀ n, P6315933144902938640.a n = A016299 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6315933144902938640.correct : P6315933144902938640.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016299] [A016299.P6315933144902938640.a, A016299.P5753995686852618426.a] [A016134, A016134.P6392671410781912586.a]

end A016299

/-! ## A016299.P4665690343236199822

`a(n-1)+A016164(n)+a(n-1)` with `a(0)=1`
-/

namespace A016299.P4665690343236199822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016164 n + a (n - 1))

end

end A016299.P4665690343236199822

namespace A016299

/-- `a(n-1)+A016164(n)+a(n-1)` -/
def P4665690343236199822.Spec : Prop :=
  ∀ n, P4665690343236199822.a n = A016299 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4665690343236199822.correct : P4665690343236199822.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016299] [A016299.P4665690343236199822.a, A016299.P5753995686852618426.a] [A016164, A016164.P6708028263228457112.a]

end A016299

/-! ## A016299.P2865225535210226008

`2*A016134(n)-A016127(n)`
-/

namespace A016299.P2865225535210226008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016134 n - A016127 n

end

end A016299.P2865225535210226008

namespace A016299

/-- `2*A016134(n)-A016127(n)` -/
def P2865225535210226008.Spec : Prop :=
  ∀ n, P2865225535210226008.a n = A016299 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2865225535210226008.correct : P2865225535210226008.Spec := by
  sequence_tactic Tactics.common_recurrence [A016299] [A016299.P2865225535210226008.a, A016299.P5753995686852618426.a] [A016127, A016127.P11311616760606984199.a, A016134, A016134.P6392671410781912586.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 80, -100], common := [1, -17, 80, -100], part := [1, -17, 80, -100], cofactor := [1], base := 3, partial_sum := 0, terms := [[[1], [1, -7, 10], [1, -10], 0, 0, []], [[1], [1, -12, 20], [1, -5], 0, 0, []]]}

end A016299

/-! ## A016299.P15252559541354638794

`A016317(n)+A016317(n)-A020346(n)`
-/

namespace A016299.P15252559541354638794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016317 n + (A016317 n - A020346 n)

end

end A016299.P15252559541354638794

namespace A016299

/-- `A016317(n)+A016317(n)-A020346(n)` -/
def P15252559541354638794.Spec : Prop :=
  ∀ n, P15252559541354638794.a n = A016299 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15252559541354638794.correct : P15252559541354638794.Spec := by
  sequence_tactic Tactics.common_recurrence [A016299] [A016299.P15252559541354638794.a, A016299.P5753995686852618426.a] [A016317, A016317.P7368477840031860448.a, A020346, A020346.P16177700198743179575.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 80, -100], common := [1, -37, 536, -3832, 14000, -24400, 16000], part := [1, -37, 536, -3832, 14000, -24400, 16000], cofactor := [1, -20, 116, -160], base := 6, partial_sum := 0, terms := [[[1], [1, -20, 116, -160], [1, -17, 80, -100], 0, 0, []], [[1], [1, -23, 170, -400], [1, -14, 44, -40], 0, 0, []]]}

end A016299

/-! ## A016299.P10721845925196727279

`2*A016317(n)-A020346(n)`
-/

namespace A016299.P10721845925196727279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016317 n - A020346 n

end

end A016299.P10721845925196727279

namespace A016299

/-- `2*A016317(n)-A020346(n)` -/
def P10721845925196727279.Spec : Prop :=
  ∀ n, P10721845925196727279.a n = A016299 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10721845925196727279.correct : P10721845925196727279.Spec := by
  sequence_tactic Tactics.common_recurrence [A016299] [A016299.P10721845925196727279.a, A016299.P5753995686852618426.a] [A016317, A016317.P7368477840031860448.a, A020346, A020346.P16177700198743179575.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 80, -100], common := [1, -37, 536, -3832, 14000, -24400, 16000], part := [1, -37, 536, -3832, 14000, -24400, 16000], cofactor := [1, -20, 116, -160], base := 6, partial_sum := 0, terms := [[[1], [1, -20, 116, -160], [1, -17, 80, -100], 0, 0, []], [[1], [1, -23, 170, -400], [1, -14, 44, -40], 0, 0, []]]}

end A016299

/-! ## A016299.P14402446473288926154

`A016297(n)+A025998(n)-A020346(n)`
-/

namespace A016299.P14402446473288926154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016297 n + (A025998 n - A020346 n)

end

end A016299.P14402446473288926154

namespace A016299

/-- `A016297(n)+A025998(n)-A020346(n)` -/
def P14402446473288926154.Spec : Prop :=
  ∀ n, P14402446473288926154.a n = A016299 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14402446473288926154.correct : P14402446473288926154.Spec := by
  sequence_tactic Tactics.common_recurrence [A016299] [A016299.P14402446473288926154.a, A016299.P5753995686852618426.a] [A016297, A016297.P4364611020213193519.a, A020346, A020346.P16177700198743179575.a, A025998, A025998.P7992914598017662114.a] {expansion := "canonical", numerator := [1], denominator := [1, -17, 80, -100], common := [1, -32, 401, -2502, 8140, -13000, 8000], part := [1, -32, 401, -2502, 8140, -13000, 8000], cofactor := [1, -15, 66, -80], base := 6, partial_sum := 0, terms := [[[1], [1, -15, 66, -80], [1, -17, 80, -100], 0, 0, []], [[1], [1, -23, 170, -400], [1, -9, 24, -20], 0, 0, []], [[1], [1, -25, 216, -740, 800], [1, -7, 10], 0, 0, []]]}

end A016299

