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
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C008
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
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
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
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.window7_closers_references
import Tactics.generating_function
import Tactics.recursion_induction
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A066400: Smallest values of t arising in R. L. Graham's sequence (A006255).

The programs for A066400, there is no canonical definition to state claims against.
-/

/-! ## A066400.P341032917727268137

`A001511(or(A002182(n+6), A035116(n+1)))`
-/

namespace A066400.P341032917727268137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (Int.lor (A002182 (n + 6)) (A035116 (n + 1))).toNat

end

end A066400.P341032917727268137

/-!
# A066401: Square root of b_1*b_2*...*b_t corresponding to smallest values of t in R. L. Graham's sequence (A006255).

The programs for A066401, there is no canonical definition to state claims against.
-/

/-! ## A066401.P8469773457614420245

`sqrt(A245530(n+1))`
-/

namespace A066401.P8469773457614420245
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A245530 (n + 1) : ℝ)

end

end A066401.P8469773457614420245

/-! ## A066401.P6615088613128708970

`root(A245530(n+1), A040000(n))`
-/

namespace A066401.P6615088613128708970
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A245530 (n + 1) : ℝ) ^ (1 / (A040000 n : ℝ))

end

end A066401.P6615088613128708970

/-! ## A066401.P7425717688608699231

`root(lcm(A006255(n+1), A245530(n+1)), 2)`
-/

namespace A066401.P7425717688608699231
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A006255 (n + 1)) (A245530 (n + 1)) : ℝ) ^ (1 / (2 : ℝ))

end

end A066401.P7425717688608699231

/-! ## A066401.P11398206421591515816

`A245530(n+1)^(n/A000267(n²))`
-/

namespace A066401.P11398206421591515816
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A245530 (n + 1) : ℝ) ^ ((n : ℚ) / (A000267 (n ^ 2) : ℚ) : ℝ)

end

end A066401.P11398206421591515816

/-!
# A066405: From expansion of Belyi function for octahedron.

The programs for A066405, there is no canonical definition to state claims against.
-/

/-! ## A066405.P5950554841907563439

`(-1)^n*A113922(n)`
-/

namespace A066405.P5950554841907563439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A113922 n

end

end A066405.P5950554841907563439

/-! ## A066405.P15463210201968799416

`A113922(n)/A033999(A053735(n))`
-/

namespace A066405.P15463210201968799416
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A113922 n : ℚ) / (A033999 (A053735 n).toNat : ℚ)

end

end A066405.P15463210201968799416

/-! ## A066405.P590943204904554720

`A113922(n)/A033999(A007090(n))`
-/

namespace A066405.P590943204904554720
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A113922 n : ℚ) / (A033999 (A007090 n).toNat : ℚ)

end

end A066405.P590943204904554720

/-! ## A066405.P4194625276966334033

`A113922(n)/A033999(A338041(n+2))`
-/

namespace A066405.P4194625276966334033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A113922 n : ℚ) / (A033999 (A338041 (n + 2)).toNat : ℚ)

end

end A066405.P4194625276966334033

/-! ## A066405.P7695202983834221070

`A113922(n)/A033999(A000384(n))`
-/

namespace A066405.P7695202983834221070
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A113922 n : ℚ) / (A033999 (A000384 n).toNat : ℚ)

end

end A066405.P7695202983834221070

/-!
# A066406: a(n) = 2^n*(3^n-3).

The programs for A066406, the canonical program `A066406.P13494832108669392044` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066406 has offset 1).

The definition of A066406 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n+1)*(3^(n+1)-3)` (program `A066406.P13494832108669392044`, by `A066406.P13494832108669392044.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A066406.P1151736446670542258

`ogf(24x/(1-8x+12x^2))`
-/

namespace A066406.P1151736446670542258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 24] [1, -8, 12] n

end

end A066406.P1151736446670542258

namespace A066406

/-- `ogf(24x/(1-8x+12x^2))` -/
def P1151736446670542258.Spec : Prop :=
  ∀ n, P1151736446670542258.a n = A066406 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1151736446670542258.correct : P1151736446670542258.Spec := by
  sequence_tactic Tactics.generating_function [A066406] [A066406.P1151736446670542258.a, A066406.P13494832108669392044.a] [] {numerator := [0, 24], denominator := [1, -8, 12], expansion := "program", features := ["zpow"]}

end A066406

/-! ## A066406.P13494832108669392044

`2^(n+1)*(3^(n+1)-3)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066406

/-- `2^(n+1)*(3^(n+1)-3)` -/
def P13494832108669392044.Spec : Prop :=
  ∀ n, P13494832108669392044.a n = A066406 (n + 1)

theorem P13494832108669392044.correct : P13494832108669392044.Spec := by
  intro n
  simp only [A066406, Nat.add_sub_cancel]

end A066406

/-! ## A066406.P2771861522421339528

`8*a(n-1)-12*a(n-2)` with `a(0)=0, a(1)=24`
-/

namespace A066406.P2771861522421339528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 24] fun n a =>
  8 * a (n - 1) - 12 * a (n - 2)

end

end A066406.P2771861522421339528

namespace A066406

/-- `8*a(n-1)-12*a(n-2)` -/
def P2771861522421339528.Spec : Prop :=
  ∀ n, P2771861522421339528.a n = A066406 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P2771861522421339528.correct : P2771861522421339528.Spec := by
  sequence_tactic Tactics.recursion_induction [A066406] [A066406.P2771861522421339528.a, A066406.P13494832108669392044.a] [] {seeds := 2, shifts := [1, 2], recursive := "program"}

end A066406

/-! ## A066406.P5169668149121231371

`record[∑[a(n-1)/sqrt(1/9)]/2^-n]` with `a(0)=0, a(1)=-1, a(2)=1`
-/

namespace A066406.P5169668149121231371
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.rec [0, -1, 1] fun n f2 =>
  f2 (n - 1) / Real.sqrt ((1 : ℚ) / 9 : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) / ((2 : ℚ) ^ (-(n : ℤ) : ℤ) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066406.P5169668149121231371

namespace A066406

/-- `record[∑[a(n-1)/sqrt(1/9)]/2^-n]` -/
def P5169668149121231371.Spec : Prop :=
  ∀ n, P5169668149121231371.a n = (A066406 (n + 1) : ℝ)

end A066406

/-! ## A066406.P6959724767630472222

`2*A049294(n)-2`
-/

namespace A066406.P6959724767630472222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A049294 n - 2

end

end A066406.P6959724767630472222

namespace A066406

/-- `2*A049294(n)-2` -/
def P6959724767630472222.Spec : Prop :=
  ∀ n, P6959724767630472222.a n = A066406 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6959724767630472222.correct : P6959724767630472222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066406] [A066406.P6959724767630472222.a, A066406.P13494832108669392044.a] [A049294, A049294.P180278700101192581.a]

end A066406

/-! ## A066406.P1503537575980330648

`6^(n+1)-A007283(n+1)`
-/

namespace A066406.P1503537575980330648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 ^ (n + 1) : ℤ) - A007283 (n + 1)

end

end A066406.P1503537575980330648

namespace A066406

/-- `6^(n+1)-A007283(n+1)` -/
def P1503537575980330648.Spec : Prop :=
  ∀ n, P1503537575980330648.a n = A066406 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1503537575980330648.correct : P1503537575980330648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066406] [A066406.P1503537575980330648.a, A066406.P13494832108669392044.a] [A007283, A007283.P7218590649391847614.a]

end A066406

/-! ## A066406.P6730677201211888920

`6^(n+1)-A003945(n+2)`
-/

namespace A066406.P6730677201211888920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 ^ (n + 1) : ℤ) - A003945 (n + 2)

end

end A066406.P6730677201211888920

namespace A066406

/-- `6^(n+1)-A003945(n+2)` -/
def P6730677201211888920.Spec : Prop :=
  ∀ n, P6730677201211888920.a n = A066406 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6730677201211888920.correct : P6730677201211888920.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066406] [A066406.P6730677201211888920.a, A066406.P13494832108669392044.a] [A003945, A003945.P12788170286662564492.a]

end A066406

/-! ## A066406.P12493181989147163892

`6^(n+1)-A164095(2*(n+1))`
-/

namespace A066406.P12493181989147163892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 ^ (n + 1) : ℤ) - A164095 (2 * (n + 1))

end

end A066406.P12493181989147163892

namespace A066406

/-- `6^(n+1)-A164095(2*(n+1))` -/
def P12493181989147163892.Spec : Prop :=
  ∀ n, P12493181989147163892.a n = A066406 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12493181989147163892.correct : P12493181989147163892.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066406] [A066406.P12493181989147163892.a, A066406.P13494832108669392044.a] [A164095, A164095.P7744539145058880923.a]

end A066406

/-! ## A066406.P8036407324827967844

`A000400(n+1)-A042950(n+2)`
-/

namespace A066406.P8036407324827967844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000400 (n + 1) - A042950 (n + 2)

end

end A066406.P8036407324827967844

namespace A066406

/-- `A000400(n+1)-A042950(n+2)` -/
def P8036407324827967844.Spec : Prop :=
  ∀ n, P8036407324827967844.a n = A066406 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8036407324827967844.correct : P8036407324827967844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066406] [A066406.P8036407324827967844.a, A066406.P13494832108669392044.a] [A000400, A000400.P10889281521385558416.a, A042950, A042950.P4347672096873643109.a]

end A066406

/-! ## A066406.P6975491601420956079

`A248216(n+1)-A000079(n+2)`
-/

namespace A066406.P6975491601420956079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248216 (n + 1) - A000079 (n + 2)

end

end A066406.P6975491601420956079

namespace A066406

/-- `A248216(n+1)-A000079(n+2)` -/
def P6975491601420956079.Spec : Prop :=
  ∀ n, P6975491601420956079.a n = A066406 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6975491601420956079.correct : P6975491601420956079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066406] [A066406.P6975491601420956079.a, A066406.P13494832108669392044.a] [A000079, A000079.P10855139691139572931.a, A248216, A248216.P7506271375807777742.a]

end A066406

/-! ## A066406.P10200721352522285555

`A169604(n)+A169604(n)-A007283(n+1)`
-/

namespace A066406.P10200721352522285555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169604 n + (A169604 n - A007283 (n + 1))

end

end A066406.P10200721352522285555

namespace A066406

/-- `A169604(n)+A169604(n)-A007283(n+1)` -/
def P10200721352522285555.Spec : Prop :=
  ∀ n, P10200721352522285555.a n = A066406 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10200721352522285555.correct : P10200721352522285555.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066406] [A066406.P10200721352522285555.a, A066406.P13494832108669392044.a] [A007283, A007283.P7218590649391847614.a, A169604, A169604.P2454332461179498099.a]

end A066406

/-! ## A066406.P7371463879894060597

`A245804(n+1)+A000225(n)*A008776(n+1)`
-/

namespace A066406.P7371463879894060597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245804 (n + 1) + A000225 n * A008776 (n + 1)

end

end A066406.P7371463879894060597

namespace A066406

/-- `A245804(n+1)+A000225(n)*A008776(n+1)` -/
def P7371463879894060597.Spec : Prop :=
  ∀ n, P7371463879894060597.a n = A066406 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7371463879894060597.correct : P7371463879894060597.Spec := by
  sequence_tactic Tactics.unfold_references [A066406] [A066406.P7371463879894060597.a, A066406.P13494832108669392044.a] [A000225, A000225.P6535533121115206393.a, A008776, A008776.P11088121667404015999.a, A245804, A245804.P12793058916236791245.a] {features := ["zpow"]}

end A066406

/-! ## A066406.P17274769944981164737

`A000400(n+1)-A000400(n+1)/A000244(n)`
-/

namespace A066406.P17274769944981164737
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000400 (n + 1) : ℚ) - (A000400 (n + 1) : ℚ) / (A000244 n : ℚ)

end

end A066406.P17274769944981164737

namespace A066406

/-- `A000400(n+1)-A000400(n+1)/A000244(n)` -/
def P17274769944981164737.Spec : Prop :=
  ∀ n, P17274769944981164737.a n = (A066406 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17274769944981164737.correct : P17274769944981164737.Spec := by
  sequence_tactic Tactics.window7_closers_references [A066406] [A066406.P17274769944981164737.a, A066406.P13494832108669392044.a] [A000244, A000244.P17162167222172810417.a, A000400, A000400.P10889281521385558416.a]

end A066406

/-! ## A066406.P4262008085913552233

`A058809(n+1)+A000225(n+1)*A058809(n+1)`
-/

namespace A066406.P4262008085913552233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058809 (n + 1) + A000225 (n + 1) * A058809 (n + 1)

end

end A066406.P4262008085913552233

namespace A066406

/-- `A058809(n+1)+A000225(n+1)*A058809(n+1)` -/
def P4262008085913552233.Spec : Prop :=
  ∀ n, P4262008085913552233.a n = A066406 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4262008085913552233.correct : P4262008085913552233.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066406] [A066406.P4262008085913552233.a, A066406.P13494832108669392044.a] [A000225, A000225.P6535533121115206393.a, A058809, A058809.P80454205879263524.a]

end A066406

/-! ## A066406.P5164710774050092511

`A198396(n+1)-(A302689(n+2)+A005803(n+1))`
-/

namespace A066406.P5164710774050092511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198396 (n + 1) - (A302689 (n + 2) + A005803 (n + 1))

end

end A066406.P5164710774050092511

namespace A066406

/-- `A198396(n+1)-(A302689(n+2)+A005803(n+1))` -/
def P5164710774050092511.Spec : Prop :=
  ∀ n, P5164710774050092511.a n = A066406 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5164710774050092511.correct : P5164710774050092511.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066406] [A066406.P5164710774050092511.a, A066406.P13494832108669392044.a] [A005803, A005803.P14873078838690914956.a, A198396, A198396.P4608814914304942751.a, A302689, A302689.P12957386915617573721.a]

end A066406

/-! ## A066406.P14640511605414671602

`A000079(n+1)*A058481(n+1)-A000079(n+1)`
-/

namespace A066406.P14640511605414671602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A058481 (n + 1) - A000079 (n + 1)

end

end A066406.P14640511605414671602

namespace A066406

/-- `A000079(n+1)*A058481(n+1)-A000079(n+1)` -/
def P14640511605414671602.Spec : Prop :=
  ∀ n, P14640511605414671602.a n = A066406 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14640511605414671602.correct : P14640511605414671602.Spec := by
  sequence_tactic Tactics.unfold_references [A066406] [A066406.P14640511605414671602.a, A066406.P13494832108669392044.a] [A000079, A000079.P10855139691139572931.a, A058481, A058481.P14870397075544163787.a] {features := ["zpow"]}

end A066406

/-! ## A066406.P14399303334243677285

`A058481(n+1)*A171449(n+1)-A171449(n+1)`
-/

namespace A066406.P14399303334243677285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058481 (n + 1) * A171449 (n + 1) - A171449 (n + 1)

end

end A066406.P14399303334243677285

namespace A066406

/-- `A058481(n+1)*A171449(n+1)-A171449(n+1)` -/
def P14399303334243677285.Spec : Prop :=
  ∀ n, P14399303334243677285.a n = A066406 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14399303334243677285.correct : P14399303334243677285.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066406] [A066406.P14399303334243677285.a, A066406.P13494832108669392044.a] [A058481, A058481.P14870397075544163787.a, A171449, A171449.P7216295599149660589.a]

end A066406

/-!
# A066407: Number of orthogonal arrays OA(6,n,2,1).

The programs for A066407, the canonical program `A066407.P14327006728578835734` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066407 has offset 1).

The definition of A066407 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A066407.P14327006728578835734

`2^(n+1)*(10^(n+1)-15*4^(n+1)+45*2^(n+1)-40)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066407

/-- `2^(n+1)*(10^(n+1)-15*4^(n+1)+45*2^(n+1)-40)` -/
def P14327006728578835734.Spec : Prop :=
  ∀ n, P14327006728578835734.a n = A066407 (n + 1)

theorem P14327006728578835734.correct : P14327006728578835734.Spec := by
  intro n
  simp only [A066407, Nat.add_sub_cancel]

end A066407

/-!
# A066408: Numbers n such that the Eisenstein integer (1 - ω)^n - 1 has prime norm, where ω = -1/2 + sqrt(-3)/2.

The programs for A066408, there is no canonical definition to state claims against.
-/

/-! ## A066408.P2978330295325819552

`A163466(A004156(n)+1)`
-/

namespace A066408.P2978330295325819552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163466 (A004156 n + 1).toNat

end

end A066408.P2978330295325819552

/-! ## A066408.P2017241872702616004

`A181095(A004156(n)+1)`
-/

namespace A066408.P2017241872702616004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181095 (A004156 n + 1).toNat

end

end A066408.P2017241872702616004

/-! ## A066408.P12991089751161751693

`p?[A040000(n)+A016727(A000043(n+1))]`
-/

namespace A066408.P12991089751161751693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n + A016727 (A000043 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A066408.P12991089751161751693

/-!
# A066410: Maximal sum of divisors of any n-digit number.

The programs for A066410, there is no canonical definition to state claims against.
-/

/-! ## A066410.P6724320975516616661

`∑{d}[A066424(n+1), #]`
-/

namespace A066410.P6724320975516616661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066424 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A066410.P6724320975516616661

/-!
# A066411: Form a triangle with the numbers [0..n] on the base, where each number is the sum of the two below; a(n) is the number of different possible values for the apex.

The programs for A066411, there is no canonical definition to state claims against.
-/

/-! ## A066411.P8760476083893172670

`A131507(A074013(n+1))-2*n`
-/

namespace A066411.P8760476083893172670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131507 (A074013 (n + 1)).toNat - (2 * n : ℤ)

end

end A066411.P8760476083893172670

/-! ## A066411.P16181048961744329080

`or(comp[2*(n+1)], A359408(A025566(n)))`
-/

namespace A066411.P16181048961744329080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) (A359408 (A025566 n).toNat)

end

end A066411.P16181048961744329080

/-!
# A066412: Number of elements in the set phi_inverse(phi(n)).

The programs for A066412, there is no canonical definition to state claims against.
-/

/-! ## A066412.P15680623027448638749

`A014197(A000010(n+1))`
-/

namespace A066412.P15680623027448638749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014197 (A000010 (n + 1)).toNat

end

end A066412.P15680623027448638749

/-! ## A066412.P11811380913771241617

`A014197((n+1)/∏{p}[n+1, #]*∏{p}[1+n, #-1])`
-/

namespace A066412.P11811380913771241617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014197 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))).toNat

end

end A066412.P11811380913771241617

/-! ## A066412.P5829461135928650089

`A081373(A028476(n+1))`
-/

namespace A066412.P5829461135928650089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081373 (A028476 (n + 1)).toNat

end

end A066412.P5829461135928650089

/-! ## A066412.P1442693164465177790

`A014197(n+1-∑{#}[n, 1-floor(1/gcd(n+1, #))])`
-/

namespace A066412.P1442693164465177790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014197 ((n + 1 : ℤ) - ∑ k ∈ Finset.range (f1 n + 1), (1 - ⌊1 / (Nat.gcd (n + 1) k : ℚ)⌋)).toNat

end

end A066412.P1442693164465177790

/-! ## A066412.P13805994062919516211

`A105079(A353563(n+1))`
-/

namespace A066412.P13805994062919516211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105079 (A353563 (n + 1)).toNat

end

end A066412.P13805994062919516211

/-!
# A066414: Numerators of coefficients in series expansion of -512*(1+x)^3/(x-8)^3.

The programs for A066414, there is no canonical definition to state claims against.
-/

/-! ## A066414.P13335390734536097636

`A314191(5*A192810(n))`
-/

namespace A066414.P13335390734536097636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314191 (5 * A192810 n).toNat

end

end A066414.P13335390734536097636

/-!
# A066415: Denominators of coefficients in series expansion of -512*(1+x)^3/(x-8)^3.

The programs for A066415, there is no canonical definition to state claims against.
-/

/-! ## A066415.P6073809751164642387

`A001018(n)/A006519(A081441(n))`
-/

namespace A066415.P6073809751164642387
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001018 n : ℚ) / (A006519 (A081441 n).toNat : ℚ)

end

end A066415.P6073809751164642387

/-! ## A066415.P13726170085797169945

`A000079(3*n)/A006519(A081441(n))`
-/

namespace A066415.P13726170085797169945
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 (3 * n) : ℚ) / (A006519 (A081441 n).toNat : ℚ)

end

end A066415.P13726170085797169945

/-! ## A066415.P14021439060639920041

`A001018(n)/A006519(A024196(n+1))`
-/

namespace A066415.P14021439060639920041
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001018 n : ℚ) / (A006519 (A024196 (n + 1)).toNat : ℚ)

end

end A066415.P14021439060639920041

/-! ## A066415.P1532735827599756388

`A000079(3*n)/A006519(A024196(n+1))`
-/

namespace A066415.P1532735827599756388
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 (3 * n) : ℚ) / (A006519 (A024196 (n + 1)).toNat : ℚ)

end

end A066415.P1532735827599756388

/-! ## A066415.P10909468203281808343

`A000079(3*n)/A036036(A004117(n))`
-/

namespace A066415.P10909468203281808343
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 (3 * n) : ℚ) / (A036036 (A004117 n).toNat : ℚ)

end

end A066415.P10909468203281808343

/-!
# A066416: Number of numbers m such that the sum of the anti-divisors of m is n+1.

The programs for A066416, there is no canonical definition to state claims against.
-/

/-! ## A066416.P12835918984597985517

`A060953(record[3*A297165(n)]+9)`
-/

namespace A066416.P12835918984597985517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A297165 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060953 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 9).toNat

end

end A066416.P12835918984597985517

/-! ## A066416.P12817377665783378079

`A001222(gcd(A045872(n), A322833(n+1)))`
-/

namespace A066416.P12817377665783378079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.gcd (A045872 (n + 10)) (A322833 (n + 1)))

end

end A066416.P12817377665783378079

/-! ## A066416.P6226213312643909559

`A060528(2*n+5)%A023193(A273494(n+1))`
-/

namespace A066416.P6226213312643909559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060528 (2 * n + 5)) (A023193 (A273494 (n + 1)).toNat)

end

end A066416.P6226213312643909559

/-! ## A066416.P9540856234540833674

`A269243(A110873(n+2))`
-/

namespace A066416.P9540856234540833674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269243 (A110873 (n + 2)).toNat

end

end A066416.P9540856234540833674

/-!
# A066417: Sum of anti-divisors of n.

The programs for A066417, there is no canonical definition to state claims against.
-/

/-! ## A066417.P4938128629090181940

`A058838(1+n)-1`
-/

namespace A066417.P4938128629090181940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058838 (1 + n) - 1

end

end A066417.P4938128629090181940

/-! ## A066417.P7835508545912109732

`xor(-A058838(n+1), -1)`
-/

namespace A066417.P7835508545912109732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-A058838 (n + 1)) (-1)

end

end A066417.P7835508545912109732

/-! ## A066417.P2763298721027635398

`∑[1+n]-A378414(n+1)`
-/

namespace A066417.P2763298721027635398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A378414 (n + 1)

end

end A066417.P2763298721027635398

/-! ## A066417.P14358216769615102238

`A253145(n)%A378414(n+1)`
-/

namespace A066417.P14358216769615102238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A253145 n) (A378414 (n + 1))

end

end A066417.P14358216769615102238

/-! ## A066417.P9793805810922989477

`A023443(A058838(n+1))`
-/

namespace A066417.P9793805810922989477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A058838 (n + 1)).toNat

end

end A066417.P9793805810922989477

/-!
# A066420: Least m such that card(invphi(phi(m)))=n.

The programs for A066420, there is no canonical definition to state claims against.
-/

/-! ## A066420.P3329892525680358280

`A049283(A007374(n+2))`
-/

namespace A066420.P3329892525680358280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049283 (A007374 (n + 2)).toNat

end

end A066420.P3329892525680358280

/-! ## A066420.P15188683344098258073

`A224531(1+∑[n+1])`
-/

namespace A066420.P15188683344098258073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224531 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A066420.P15188683344098258073

/-! ## A066420.P18166480282059578227

`or(1, A224531(A134869(n+1)))`
-/

namespace A066420.P18166480282059578227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A224531 (A134869 (n + 1)).toNat)

end

end A066420.P18166480282059578227

/-! ## A066420.P16462059454384946949

`A224531(A134869(n+1))+A000007(n)`
-/

namespace A066420.P16462059454384946949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224531 (A134869 (n + 1)).toNat + A000007 n

end

end A066420.P16462059454384946949

/-! ## A066420.P6695564672198959434

`A015126(A224532(n+2))`
-/

namespace A066420.P6695564672198959434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015126 (A224532 (n + 2)).toNat

end

end A066420.P6695564672198959434

/-!
# A066421: a(n) = least k > 0 such that sigma^(k)(n) + 1 is prime, if such k exists; otherwise 0, where sigma^(k) denotes application of sigma k times.

The programs for A066421, there is no canonical definition to state claims against.
-/

/-! ## A066421.P14197081844783078765

`A001222(A261598(3*n+2)+A205488(n))`
-/

namespace A066421.P14197081844783078765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A261598 (3 * n + 2) + A205488 n).toNat

end

end A066421.P14197081844783078765

/-! ## A066421.P1999829137215695046

`A211999(A190430(3*(n+1))+A003963(n+2))`
-/

namespace A066421.P1999829137215695046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211999 (A190430 (3 * (n + 1)) + A003963 (n + 2)).toNat

end

end A066421.P1999829137215695046

/-! ## A066421.P17507721274160040120

`gcd(A131391(A186851(3*n+2)), A208749(2*n+3))`
-/

namespace A066421.P17507721274160040120
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A131391 (A186851 (3 * n + 2)).toNat) (A208749 (2 * n + 3))

end

end A066421.P17507721274160040120

/-!
# A066422: a(n) = least k such that phi^(k)(n) + 1 is prime, where phi^(k) denotes application of phi k times.

The programs for A066422, there is no canonical definition to state claims against.
-/

/-! ## A066422.P7174278305983408243

`A060118(A275870((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1))`
-/

namespace A066422.P7174278305983408243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060118 (A275870 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) + 1)).toNat).toNat

end

end A066422.P7174278305983408243

/-! ## A066422.P13554759246214478111

`A001221(A194560((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1))`
-/

namespace A066422.P13554759246214478111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A194560 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) + 1)).toNat).toNat

end

end A066422.P13554759246214478111

/-! ## A066422.P3272735818580593159

`A112798(A319056((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1))`
-/

namespace A066422.P3272735818580593159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112798 (A319056 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) + 1)).toNat).toNat

end

end A066422.P3272735818580593159

/-! ## A066422.P13412094769487249153

`A039508(A051953((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1)²)`
-/

namespace A066422.P13412094769487249153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039508 (A051953 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) + 1)).toNat ^ 2).toNat

end

end A066422.P13412094769487249153

/-! ## A066422.P14037752114399447537

`A055642(A353564((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1)²)`
-/

namespace A066422.P14037752114399447537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A353564 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) + 1)).toNat ^ 2).toNat

end

end A066422.P14037752114399447537

/-! ## A066422.P15738903556688754614

`A329326(A085392((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1)²)`
-/

namespace A066422.P15738903556688754614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329326 (A085392 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) + 1)).toNat ^ 2).toNat

end

end A066422.P15738903556688754614

/-!
# A066423: Composite numbers n such that the product of proper divisors of the n does not equal n.

The programs for A066423, the canonical program `A066423.P9402866707660472356` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066423 has offset 1).

The definition of A066423 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A066423.P13232486296955937847

`comp[A084116(1+n)-2]+2`
-/

namespace A066423.P13232486296955937847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084116 (1 + n) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A066423.P13232486296955937847

namespace A066423

/-- `comp[A084116(1+n)-2]+2` -/
def P13232486296955937847.Spec : Prop :=
  ∀ n, (P13232486296955937847.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P7520468644422587115

`∪[A007624(n+1), (n+2)²]`
-/

namespace A066423.P7520468644422587115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007624 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A066423.P7520468644422587115

namespace A066423

/-- `∪[A007624(n+1), (n+2)²]` -/
def P7520468644422587115.Spec : Prop :=
  ∀ n, (P7520468644422587115.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P4718011743109969522

`∪[A058080(n+1), (n+2)²]`
-/

namespace A066423.P4718011743109969522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058080 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A066423.P4718011743109969522

namespace A066423

/-- `∪[A058080(n+1), (n+2)²]` -/
def P4718011743109969522.Spec : Prop :=
  ∀ n, (P4718011743109969522.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P15782726888070344812

`lt[3, A000005(A226602(n))]`
-/

namespace A066423.P15782726888070344812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A226602 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A066423.P15782726888070344812

namespace A066423

/-- `lt[3, A000005(A226602(n))]` -/
def P15782726888070344812.Spec : Prop :=
  ∀ n, (P15782726888070344812.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P16044946988778883213

`lt[2, A300979(A226602(n)+1)]`
-/

namespace A066423.P16044946988778883213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300979 (A226602 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A066423.P16044946988778883213

namespace A066423

/-- `lt[2, A300979(A226602(n)+1)]` -/
def P16044946988778883213.Spec : Prop :=
  ∀ n, (P16044946988778883213.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P9402866707660472356

`lt[1, A009947(A000005(n+1))]+1`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A066423

/-- `lt[1, A009947(A000005(n+1))]+1` -/
def P9402866707660472356.Spec : Prop :=
  ∀ n, (P9402866707660472356.a n : ℤ) = A066423 (n + 1)

theorem P9402866707660472356.correct : P9402866707660472356.Spec := by
  intro n
  simp only [A066423, Nat.add_sub_cancel]

end A066423

/-! ## A066423.P11964446010568060023

`∪[A001248(n+1), A058080(n+1)]`
-/

namespace A066423.P11964446010568060023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058080 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A066423.P11964446010568060023

namespace A066423

/-- `∪[A001248(n+1), A058080(n+1)]` -/
def P11964446010568060023.Spec : Prop :=
  ∀ n, (P11964446010568060023.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P4621654071885070677

`∪[A072587(n+1), A007624(n+1)]`
-/

namespace A066423.P4621654071885070677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072587 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007624 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A066423.P4621654071885070677

namespace A066423

/-- `∪[A072587(n+1), A007624(n+1)]` -/
def P4621654071885070677.Spec : Prop :=
  ∀ n, (P4621654071885070677.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P8837574310047989007

`∪[A030140(n+1), A058080(n+1)]`
-/

namespace A066423.P8837574310047989007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030140 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058080 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A066423.P8837574310047989007

namespace A066423

/-- `∪[A030140(n+1), A058080(n+1)]` -/
def P8837574310047989007.Spec : Prop :=
  ∀ n, (P8837574310047989007.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P8246200301325837700

`∪[A038109(n+1), A058080(n+1)]`
-/

namespace A066423.P8246200301325837700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038109 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058080 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A066423.P8246200301325837700

namespace A066423

/-- `∪[A038109(n+1), A058080(n+1)]` -/
def P8246200301325837700.Spec : Prop :=
  ∀ n, (P8246200301325837700.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P15748656760312163332

`∪[A175592(n+1), A007624(n+1)]`
-/

namespace A066423.P15748656760312163332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175592 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007624 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A066423.P15748656760312163332

namespace A066423

/-- `∪[A175592(n+1), A007624(n+1)]` -/
def P15748656760312163332.Spec : Prop :=
  ∀ n, (P15748656760312163332.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P3935010120282094010

`∪[A320891(n+1), A058080(n+1)]`
-/

namespace A066423.P3935010120282094010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320891 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058080 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A066423.P3935010120282094010

namespace A066423

/-- `∪[A320891(n+1), A058080(n+1)]` -/
def P3935010120282094010.Spec : Prop :=
  ∀ n, (P3935010120282094010.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P5092924910119823069

`filter[A210994(n+1), A066247(#)]`
-/

namespace A066423.P5092924910119823069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A066423.P5092924910119823069

namespace A066423

/-- `filter[A210994(n+1), A066247(#)]` -/
def P5092924910119823069.Spec : Prop :=
  ∀ n, P5092924910119823069.a n = A066423 (n + 1)

end A066423

/-! ## A066423.P9567307025602867634

`filter[A210994(n+2), A005171(#)]`
-/

namespace A066423.P9567307025602867634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210994 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A066423.P9567307025602867634

namespace A066423

/-- `filter[A210994(n+2), A005171(#)]` -/
def P9567307025602867634.Spec : Prop :=
  ∀ n, P9567307025602867634.a n = A066423 (n + 1)

end A066423

/-! ## A066423.P9134885928046860533

`lt[3, lcm(3, A032741(n))]`
-/

namespace A066423.P9134885928046860533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (A032741 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A066423.P9134885928046860533

namespace A066423

/-- `lt[3, lcm(3, A032741(n))]` -/
def P9134885928046860533.Spec : Prop :=
  ∀ n, (P9134885928046860533.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P5268610980198228504

`lt[1, A084115(n+1)]+1`
-/

namespace A066423.P5268610980198228504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084115 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A066423.P5268610980198228504

namespace A066423

/-- `lt[1, A084115(n+1)]+1` -/
def P5268610980198228504.Spec : Prop :=
  ∀ n, (P5268610980198228504.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P11857708854102195543

`lt[2, A188902(n+2)]+2`
-/

namespace A066423.P11857708854102195543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188902 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2

end

end A066423.P11857708854102195543

namespace A066423

/-- `lt[2, A188902(n+2)]+2` -/
def P11857708854102195543.Spec : Prop :=
  ∀ n, (P11857708854102195543.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P2461746561579417811

`eq[4, gcd(4, A140635(n+1))]+1`
-/

namespace A066423.P2461746561579417811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 4 (A140635 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A066423.P2461746561579417811

namespace A066423

/-- `eq[4, gcd(4, A140635(n+1))]+1` -/
def P2461746561579417811.Spec : Prop :=
  ∀ n, (P2461746561579417811.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P361482800585376292

`lt[1, A008611(A032741(n)+1)]`
-/

namespace A066423.P361482800585376292
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A032741 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A066423.P361482800585376292

namespace A066423

/-- `lt[1, A008611(A032741(n)+1)]` -/
def P361482800585376292.Spec : Prop :=
  ∀ n, (P361482800585376292.a n : ℤ) = A066423 (n + 1)

end A066423

/-! ## A066423.P12626713973229835696

`eq[1, A000010(a(A084115(n)))]` with `a(0)=3, a(1)=3`
-/

namespace A066423.P12626713973229835696
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 3] fun n f2 =>
  A000010 (f2 (A084115 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066423.P12626713973229835696

namespace A066423

/-- `eq[1, A000010(a(A084115(n)))]` -/
def P12626713973229835696.Spec : Prop :=
  ∀ n, (P12626713973229835696.a n : ℤ) = A066423 (n + 1)

end A066423

/-!
# A066425: a(1) = 1; thereafter a(n) is the smallest number > a(n-1) such that a(n) minus any sum of distinct earlier terms is not already in the sequence.

The programs for A066425, there is no canonical definition to state claims against.
-/

/-! ## A066425.P2076089516256338978

`2*a(n-1)+A068058(n)` with `a(0)=1`
-/

namespace A066425.P2076089516256338978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + A068058 n

end

end A066425.P2076089516256338978

/-! ## A066425.P7628617709568651161

`Δ[A068739(n+1)]`
-/

namespace A066425.P7628617709568651161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068739 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A066425.P7628617709568651161

/-! ## A066425.P2535192576719463779

`A068739(n+2)-A068739(n+1)`
-/

namespace A066425.P2535192576719463779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068739 (n + 2) - A068739 (n + 1)

end

end A066425.P2535192576719463779

/-! ## A066425.P6363672931910927812

`A068054(n)+a(n-1)` with `a(0)=1`
-/

namespace A066425.P6363672931910927812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A068054 n + a (n - 1)

end

end A066425.P6363672931910927812

/-! ## A066425.P1156358801025923436

`A068054(n+1)-A068058(n+1)`
-/

namespace A066425.P1156358801025923436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068054 (n + 1) - A068058 (n + 1)

end

end A066425.P1156358801025923436

/-! ## A066425.P6755328517557403096

`A068055(n+2)-(A068055(n+1)+A068054(n+1))`
-/

namespace A066425.P6755328517557403096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068055 (n + 2) - (A068055 (n + 1) + A068054 (n + 1))

end

end A066425.P6755328517557403096

/-! ## A066425.P5046827357716217541

`A068054(n+1)+A068059(n+1)-A068059(n+2)`
-/

namespace A066425.P5046827357716217541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068054 (n + 1) + (A068059 (n + 1) - A068059 (n + 2))

end

end A066425.P5046827357716217541

/-!
# A066427: Numbers with mu = 0 and infinitary MoebiusMu = -1; (sum of binary digits of prime exponents is odd).

The programs for A066427, the canonical program `A066427.P8185841536175877705` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066427 has offset 1).

The definition of A066427 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9809 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A066427.P8185841536175877705

`lt[A064179(n+1), A008683(n+1)]+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A066427

/-- `lt[A064179(n+1), A008683(n+1)]+1` -/
def P8185841536175877705.Spec : Prop :=
  ∀ n, (P8185841536175877705.a n : ℤ) = A066427 (n + 1)

theorem P8185841536175877705.correct : P8185841536175877705.Spec := by
  intro n
  simp only [A066427, Nat.add_sub_cancel]

end A066427

/-! ## A066427.P4552771020036878770

`record[A105570(A000028(3+n))]`
-/

namespace A066427.P4552771020036878770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 (A000028 (3 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066427.P4552771020036878770

namespace A066427

/-- `record[A105570(A000028(3+n))]` -/
def P4552771020036878770.Spec : Prop :=
  ∀ n, P4552771020036878770.a n = A066427 (n + 1)

end A066427

/-! ## A066427.P14262701133971369792

`filter[A000028(n+1), A087049(#)]`
-/

namespace A066427.P14262701133971369792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000028 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A066427.P14262701133971369792

namespace A066427

/-- `filter[A000028(n+1), A087049(#)]` -/
def P14262701133971369792.Spec : Prop :=
  ∀ n, P14262701133971369792.a n = A066427 (n + 1)

end A066427

/-! ## A066427.P17068137954653186562

`∩[A000028(n+1), A013929(1+n)]`
-/

namespace A066427.P17068137954653186562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000028 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066427.P17068137954653186562

namespace A066427

/-- `∩[A000028(n+1), A013929(1+n)]` -/
def P17068137954653186562.Spec : Prop :=
  ∀ n, (P17068137954653186562.a n : ℤ) = A066427 (n + 1)

end A066427

/-! ## A066427.P11441508943625227564

`∩[A000028(n+1), A162966(n+1)]`
-/

namespace A066427.P11441508943625227564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000028 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066427.P11441508943625227564

namespace A066427

/-- `∩[A000028(n+1), A162966(n+1)]` -/
def P11441508943625227564.Spec : Prop :=
  ∀ n, (P11441508943625227564.a n : ℤ) = A066427 (n + 1)

end A066427

/-! ## A066427.P132475687298527125

`∩[A000028(n+1), A174891(n+1)]`
-/

namespace A066427.P132475687298527125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000028 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174891 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066427.P132475687298527125

namespace A066427

/-- `∩[A000028(n+1), A174891(n+1)]` -/
def P132475687298527125.Spec : Prop :=
  ∀ n, (P132475687298527125.a n : ℤ) = A066427 (n + 1)

end A066427

/-! ## A066427.P15993275272983888910

`filter[A000028(n+1), A107078(#)]`
-/

namespace A066427.P15993275272983888910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000028 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A107078 (f1 j).toNat = 1) n)

end

end A066427.P15993275272983888910

namespace A066427

/-- `filter[A000028(n+1), A107078(#)]` -/
def P15993275272983888910.Spec : Prop :=
  ∀ n, P15993275272983888910.a n = A066427 (n + 1)

end A066427

/-! ## A066427.P10293056176144974133

`eq[A064179(n+1), A076544(n+1)]+1`
-/

namespace A066427.P10293056176144974133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076544 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A066427.P10293056176144974133

namespace A066427

/-- `eq[A064179(n+1), A076544(n+1)]+1` -/
def P10293056176144974133.Spec : Prop :=
  ∀ n, (P10293056176144974133.a n : ℤ) = A066427 (n + 1)

end A066427

/-!
# A066428: Numbers with mu = 0 and infinitary MoebiusMu = +1 (sum of binary digits of prime exponents is even).

The programs for A066428, the canonical program `A066428.P8799136072068236919` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066428 has offset 1).

The definition of A066428 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9790 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A066428.P16096055737090114409

`filter[A013929(n+1), A359464(#)]`
-/

namespace A066428.P16096055737090114409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359464 (f1 j).toNat = 1) n)

end

end A066428.P16096055737090114409

namespace A066428

/-- `filter[A013929(n+1), A359464(#)]` -/
def P16096055737090114409.Spec : Prop :=
  ∀ n, P16096055737090114409.a n = A066428 (n + 1)

end A066428

/-! ## A066428.P8799136072068236919

`lt[A008683(n+1), A064179(n+1)]+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A066428

/-- `lt[A008683(n+1), A064179(n+1)]+1` -/
def P8799136072068236919.Spec : Prop :=
  ∀ n, (P8799136072068236919.a n : ℤ) = A066428 (n + 1)

theorem P8799136072068236919.correct : P8799136072068236919.Spec := by
  intro n
  simp only [A066428, Nat.add_sub_cancel]

end A066428

/-! ## A066428.P4885439683511646820

`filter[A080756(1+n), A359464(#)]`
-/

namespace A066428.P4885439683511646820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080756 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359464 (f1 j).toNat = 1) n)

end

end A066428.P4885439683511646820

namespace A066428

/-- `filter[A080756(1+n), A359464(#)]` -/
def P4885439683511646820.Spec : Prop :=
  ∀ n, P4885439683511646820.a n = A066428 (n + 1)

end A066428

/-! ## A066428.P8267405822187633711

`filter[A162966(n+2), A359464(#)]`
-/

namespace A066428.P8267405822187633711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162966 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359464 (f1 j).toNat = 1) n)

end

end A066428.P8267405822187633711

namespace A066428

/-- `filter[A162966(n+2), A359464(#)]` -/
def P8267405822187633711.Spec : Prop :=
  ∀ n, P8267405822187633711.a n = A066428 (n + 1)

end A066428

/-! ## A066428.P13672638413153509673

`record[A105570(A000379(n+3))]`
-/

namespace A066428.P13672638413153509673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 (A000379 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066428.P13672638413153509673

namespace A066428

/-- `record[A105570(A000379(n+3))]` -/
def P13672638413153509673.Spec : Prop :=
  ∀ n, P13672638413153509673.a n = A066428 (n + 1)

end A066428

/-! ## A066428.P12219083070739168182

`filter[A000379(n+2), A087049(#)]`
-/

namespace A066428.P12219083070739168182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000379 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A066428.P12219083070739168182

namespace A066428

/-- `filter[A000379(n+2), A087049(#)]` -/
def P12219083070739168182.Spec : Prop :=
  ∀ n, P12219083070739168182.a n = A066428 (n + 1)

end A066428

/-! ## A066428.P8488622484886685929

`filter[A000379(n+2), A401791(#)]`
-/

namespace A066428.P8488622484886685929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000379 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A401791 (f1 j).toNat = 1) n)

end

end A066428.P8488622484886685929

namespace A066428

/-- `filter[A000379(n+2), A401791(#)]` -/
def P8488622484886685929.Spec : Prop :=
  ∀ n, P8488622484886685929.a n = A066428 (n + 1)

end A066428

/-! ## A066428.P11067288392536043896

`∩[A000379(n+1), A013929(n+1)]`
-/

namespace A066428.P11067288392536043896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000379 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066428.P11067288392536043896

namespace A066428

/-- `∩[A000379(n+1), A013929(n+1)]` -/
def P11067288392536043896.Spec : Prop :=
  ∀ n, (P11067288392536043896.a n : ℤ) = A066428 (n + 1)

end A066428

/-! ## A066428.P16208603245167637217

`∩[A000379(n+1), A080756(n+1)]`
-/

namespace A066428.P16208603245167637217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000379 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080756 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066428.P16208603245167637217

namespace A066428

/-- `∩[A000379(n+1), A080756(n+1)]` -/
def P16208603245167637217.Spec : Prop :=
  ∀ n, (P16208603245167637217.a n : ℤ) = A066428 (n + 1)

end A066428

/-! ## A066428.P11712808243263438226

`filter[A383263(n+1), A359464(#)]`
-/

namespace A066428.P11712808243263438226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383263 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359464 (f1 j).toNat = 1) n)

end

end A066428.P11712808243263438226

namespace A066428

/-- `filter[A383263(n+1), A359464(#)]` -/
def P11712808243263438226.Spec : Prop :=
  ∀ n, P11712808243263438226.a n = A066428 (n + 1)

end A066428

/-! ## A066428.P15769359518795964180

`filter[A363597(n+2), A359464(#)]`
-/

namespace A066428.P15769359518795964180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363597 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359464 (f1 j).toNat = 1) n)

end

end A066428.P15769359518795964180

namespace A066428

/-- `filter[A363597(n+2), A359464(#)]` -/
def P15769359518795964180.Spec : Prop :=
  ∀ n, P15769359518795964180.a n = A066428 (n + 1)

end A066428

/-! ## A066428.P5652560499991095469

`∩[A000379(n+1), A383263(n+1)]`
-/

namespace A066428.P5652560499991095469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000379 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383263 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066428.P5652560499991095469

namespace A066428

/-- `∩[A000379(n+1), A383263(n+1)]` -/
def P5652560499991095469.Spec : Prop :=
  ∀ n, (P5652560499991095469.a n : ℤ) = A066428 (n + 1)

end A066428

/-! ## A066428.P1484768405393675367

`filter[A390278(n+1), A359464(#)]`
-/

namespace A066428.P1484768405393675367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390278 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359464 (f1 j).toNat = 1) n)

end

end A066428.P1484768405393675367

namespace A066428

/-- `filter[A390278(n+1), A359464(#)]` -/
def P1484768405393675367.Spec : Prop :=
  ∀ n, P1484768405393675367.a n = A066428 (n + 1)

end A066428

/-! ## A066428.P5992772587085716276

`∩[A000379(n+1), A390278(n+1)]`
-/

namespace A066428.P5992772587085716276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000379 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390278 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066428.P5992772587085716276

namespace A066428

/-- `∩[A000379(n+1), A390278(n+1)]` -/
def P5992772587085716276.Spec : Prop :=
  ∀ n, (P5992772587085716276.a n : ℤ) = A066428 (n + 1)

end A066428

/-! ## A066428.P17359244489357710923

`filter[A088610(2*(n+1)), A359464(#)]`
-/

namespace A066428.P17359244489357710923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088610 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359464 (f1 j).toNat = 1) n)

end

end A066428.P17359244489357710923

namespace A066428

/-- `filter[A088610(2*(n+1)), A359464(#)]` -/
def P17359244489357710923.Spec : Prop :=
  ∀ n, P17359244489357710923.a n = A066428 (n + 1)

end A066428

/-! ## A066428.P17958995951569745135

`filter[A000379(n+1), A107078(#)]`
-/

namespace A066428.P17958995951569745135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000379 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A107078 (f1 j).toNat = 1) n)

end

end A066428.P17958995951569745135

namespace A066428

/-- `filter[A000379(n+1), A107078(#)]` -/
def P17958995951569745135.Spec : Prop :=
  ∀ n, P17958995951569745135.a n = A066428 (n + 1)

end A066428

/-! ## A066428.P3137831885870854600

`eq[A007423(n+1), A064179(n+1)]+1`
-/

namespace A066428.P3137831885870854600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007423 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064179 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A066428.P3137831885870854600

namespace A066428

/-- `eq[A007423(n+1), A064179(n+1)]+1` -/
def P3137831885870854600.Spec : Prop :=
  ∀ n, (P3137831885870854600.a n : ℤ) = A066428 (n + 1)

end A066428

/-! ## A066428.P17090223775010381190

`eq[A076544(n+1)², A064179(n+1)]+1`
-/

namespace A066428.P17090223775010381190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076544 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064179 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A066428.P17090223775010381190

namespace A066428

/-- `eq[A076544(n+1)², A064179(n+1)]+1` -/
def P17090223775010381190.Spec : Prop :=
  ∀ n, (P17090223775010381190.a n : ℤ) = A066428 (n + 1)

end A066428

/-!
# A066429: a(n) = 7^n mod n^7.

The programs for A066429, the canonical program `A066429.P16012795310773591166` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066429 has offset 1).

The definition of A066429 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7^(n+1))%((n+1)^7)` (program `A066429.P16012795310773591166`, by `A066429.P16012795310773591166.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A066429.P16012795310773591166

`(7^(n+1))%((n+1)^7)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066429

/-- `(7^(n+1))%((n+1)^7)` -/
def P16012795310773591166.Spec : Prop :=
  ∀ n, (P16012795310773591166.a n : ℤ) = A066429 (n + 1)

theorem P16012795310773591166.correct : P16012795310773591166.Spec := by
  intro n
  simp only [A066429, Nat.add_sub_cancel]

end A066429

/-! ## A066429.P17588303322886134556

`A346255(5^(n+1))`
-/

namespace A066429.P17588303322886134556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346255 (5 ^ (n + 1))

end

end A066429.P17588303322886134556

namespace A066429

/-- `A346255(5^(n+1))` -/
def P17588303322886134556.Spec : Prop :=
  ∀ n, P17588303322886134556.a n = A066429 (n + 1)

end A066429

/-!
# A066430: a(n) = 8^n mod n^8.

The programs for A066430, the canonical program `A066430.P16633168278982870177` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066430 has offset 1).

The definition of A066430 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(8^(n+1))%((n+1)^8)` (program `A066430.P16633168278982870177`, by `A066430.P16633168278982870177.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A066430.P16633168278982870177

`(8^(n+1))%((n+1)^8)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066430

/-- `(8^(n+1))%((n+1)^8)` -/
def P16633168278982870177.Spec : Prop :=
  ∀ n, (P16633168278982870177.a n : ℤ) = A066430 (n + 1)

theorem P16633168278982870177.correct : P16633168278982870177.Spec := by
  intro n
  simp only [A066430, Nat.add_sub_cancel]

end A066430

/-! ## A066430.P12249711000396493487

`8^((1+T(n-2,k-1))*(n+1))` with `a(0)=0`
-/

namespace A066430.P12249711000396493487
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  8 ^ ((1 + SequenceMachineLib.triUp2Left a n) * (n + 1))

end

end A066430.P12249711000396493487

namespace A066430

/-- `8^((1+T(n-2,k-1))*(n+1))` -/
def P12249711000396493487.Spec : Prop :=
  ∀ n, (P12249711000396493487.a n : ℤ) = A066430 (n + 1)

end A066430

/-! ## A066430.P12347607246547086309

`A005064(4^n)^(n+1)`
-/

namespace A066430.P12347607246547086309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005064 (4 ^ n) ^ (n + 1)

end

end A066430.P12347607246547086309

namespace A066430

/-- `A005064(4^n)^(n+1)` -/
def P12347607246547086309.Spec : Prop :=
  ∀ n, P12347607246547086309.a n = A066430 (n + 1)

end A066430

/-!
# A066431: a(n) = 9^n mod n^9.

The programs for A066431, the canonical program `A066431.P7504177309257866580` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066431 has offset 1).

The definition of A066431 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(9^(n+1))%((n+1)^9)` (program `A066431.P7504177309257866580`, by `A066431.P7504177309257866580.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A066431.P7504177309257866580

`(9^(n+1))%((n+1)^9)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066431

/-- `(9^(n+1))%((n+1)^9)` -/
def P7504177309257866580.Spec : Prop :=
  ∀ n, (P7504177309257866580.a n : ℤ) = A066431 (n + 1)

theorem P7504177309257866580.correct : P7504177309257866580.Spec := by
  intro n
  simp only [A066431, Nat.add_sub_cancel]

end A066431

/-! ## A066431.P17627289151198824097

`Δ[A189120(3^n)]`
-/

namespace A066431.P17627289151198824097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189120 (3 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A066431.P17627289151198824097

namespace A066431

/-- `Δ[A189120(3^n)]` -/
def P17627289151198824097.Spec : Prop :=
  ∀ n, P17627289151198824097.a n = A066431 (n + 1)

end A066431

/-! ## A066431.P745200071501006522

`Δ[A023891(3^n)]²`
-/

namespace A066431.P745200071501006522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023891 (3 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A066431.P745200071501006522

namespace A066431

/-- `Δ[A023891(3^n)]²` -/
def P745200071501006522.Spec : Prop :=
  ∀ n, P745200071501006522.a n = A066431 (n + 1)

end A066431

/-! ## A066431.P13907984712795972775

`Δ[A069214(3^n)]²`
-/

namespace A066431.P13907984712795972775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069214 (3 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A066431.P13907984712795972775

namespace A066431

/-- `Δ[A069214(3^n)]²` -/
def P13907984712795972775.Spec : Prop :=
  ∀ n, P13907984712795972775.a n = A066431 (n + 1)

end A066431

/-!
# A066432: a(n) = 10^n mod n^10.

The programs for A066432, the canonical program `A066432.P15776913260726694301` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066432 has offset 1).

The definition of A066432 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(10^(n+1))%((n+1)^10)` (program `A066432.P15776913260726694301`, by `A066432.P15776913260726694301.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A066432.P15776913260726694301

`(10^(n+1))%((n+1)^10)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066432

/-- `(10^(n+1))%((n+1)^10)` -/
def P15776913260726694301.Spec : Prop :=
  ∀ n, (P15776913260726694301.a n : ℤ) = A066432 (n + 1)

theorem P15776913260726694301.correct : P15776913260726694301.Spec := by
  intro n
  simp only [A066432, Nat.add_sub_cancel]

end A066432

/-! ## A066432.P7994257650689807466

`A048529(comp[10*n]+n)`
-/

namespace A066432.P7994257650689807466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048529 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n)

end

end A066432.P7994257650689807466

namespace A066432

/-- `A048529(comp[10*n]+n)` -/
def P7994257650689807466.Spec : Prop :=
  ∀ n, P7994257650689807466.a n = A066432 (n + 1)

end A066432

/-! ## A066432.P9796666627241167162

`10^n*10%A003200(n)`
-/

namespace A066432.P9796666627241167162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) * Int.tmod 10 (A003200 n)

end

end A066432.P9796666627241167162

namespace A066432

/-- `10^n*10%A003200(n)` -/
def P9796666627241167162.Spec : Prop :=
  ∀ n, P9796666627241167162.a n = A066432 (n + 1)

end A066432

/-! ## A066432.P11547105194032438382

`char[A384781(n+1)+1]*10^(n+1)`
-/

namespace A066432.P11547105194032438382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384781 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) * 10 ^ (n + 1)

end

end A066432.P11547105194032438382

namespace A066432

/-- `char[A384781(n+1)+1]*10^(n+1)` -/
def P11547105194032438382.Spec : Prop :=
  ∀ n, (P11547105194032438382.a n : ℤ) = A066432 (n + 1)

end A066432

/-! ## A066432.P1547234735347717950

`floor(A020639(8*n+n!)/2)*10^(n+1)`
-/

namespace A066432.P1547234735347717950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A020639 (8 * n + Nat.factorial n) : ℚ) / 2⌋ * (10 ^ (n + 1) : ℤ)

end

end A066432.P1547234735347717950

namespace A066432

/-- `floor(A020639(8*n+n!)/2)*10^(n+1)` -/
def P1547234735347717950.Spec : Prop :=
  ∀ n, P1547234735347717950.a n = A066432 (n + 1)

end A066432

/-!
# A066434: a(n) = floor(Pi^n mod n^Pi).

The programs for A066434, there is no canonical definition to state claims against.
-/

/-! ## A066434.P16938534860216199508

`∑[A255530(n+1)]%((n+1)*Δ[n^3])`
-/

namespace A066434.P16938534860216199508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255530 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) ((n + 1 : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ)))

end

end A066434.P16938534860216199508

/-!
# A066436: Primes of the form 2*n^2 - 1.

The programs for A066436, the canonical program `A066436.P14967679808844480665` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066436 has offset 1).

The definition of A066436 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A066436.P16025158512841468875

`2*A066049(1+n)²-1`
-/

namespace A066436.P16025158512841468875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A066049 (1 + n) ^ 2 - 1

end

end A066436.P16025158512841468875

namespace A066436

/-- `2*A066049(1+n)²-1` -/
def P16025158512841468875.Spec : Prop :=
  ∀ n, P16025158512841468875.a n = A066436 (n + 1)

end A066436

/-! ## A066436.P10952701562323598368

`A090697(n+1)²/2-1`
-/

namespace A066436.P10952701562323598368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090697 (n + 1) ^ 2 : ℚ) / 2 - 1

end

end A066436.P10952701562323598368

namespace A066436

/-- `A090697(n+1)²/2-1` -/
def P10952701562323598368.Spec : Prop :=
  ∀ n, P10952701562323598368.a n = (A066436 (n + 1) : ℚ)

end A066436

/-! ## A066436.P14967679808844480665

`∪[A090684(n+1), A264823(n+1)]`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A066436

/-- `∪[A090684(n+1), A264823(n+1)]` -/
def P14967679808844480665.Spec : Prop :=
  ∀ n, (P14967679808844480665.a n : ℤ) = A066436 (n + 1)

theorem P14967679808844480665.correct : P14967679808844480665.Spec := by
  intro n
  simp only [A066436, Nat.add_sub_cancel]

end A066436

/-! ## A066436.P6745482869024652710

`A056220(A066049(n+1))`
-/

namespace A066436.P6745482869024652710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056220 (A066049 (n + 1)).toNat

end

end A066436.P6745482869024652710

namespace A066436

/-- `A056220(A066049(n+1))` -/
def P6745482869024652710.Spec : Prop :=
  ∀ n, P6745482869024652710.a n = A066436 (n + 1)

end A066436

/-! ## A066436.P9842853915610666379

`∩[A256917(n+1), A056220(n)]`
-/

namespace A066436.P9842853915610666379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056220 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066436.P9842853915610666379

namespace A066436

/-- `∩[A256917(n+1), A056220(n)]` -/
def P9842853915610666379.Spec : Prop :=
  ∀ n, (P9842853915610666379.a n : ℤ) = A066436 (n + 1)

end A066436

/-! ## A066436.P10421271398512617704

`∩[A155946(n+1), A256917(n+1)]`
-/

namespace A066436.P10421271398512617704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066436.P10421271398512617704

namespace A066436

/-- `∩[A155946(n+1), A256917(n+1)]` -/
def P10421271398512617704.Spec : Prop :=
  ∀ n, (P10421271398512617704.a n : ℤ) = A066436 (n + 1)

end A066436

/-! ## A066436.P7078217311872021967

`record[A059772(2*(n+2))]`
-/

namespace A066436.P7078217311872021967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059772 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066436.P7078217311872021967

namespace A066436

/-- `record[A059772(2*(n+2))]` -/
def P7078217311872021967.Spec : Prop :=
  ∀ n, P7078217311872021967.a n = A066436 (n + 1)

end A066436

/-! ## A066436.P13007888303439600477

`record[A164314(2*(n+2))]`
-/

namespace A066436.P13007888303439600477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164314 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066436.P13007888303439600477

namespace A066436

/-- `record[A164314(2*(n+2))]` -/
def P13007888303439600477.Spec : Prop :=
  ∀ n, P13007888303439600477.a n = A066436 (n + 1)

end A066436

/-! ## A066436.P11907205508315081981

`A047838(A090697(n+1))`
-/

namespace A066436.P11907205508315081981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047838 (A090697 (n + 1)).toNat

end

end A066436.P11907205508315081981

namespace A066436

/-- `A047838(A090697(n+1))` -/
def P11907205508315081981.Spec : Prop :=
  ∀ n, P11907205508315081981.a n = A066436 (n + 1)

end A066436

/-! ## A066436.P14561456760588900741

`∩[A074148(n+1), A256917(n+1)]`
-/

namespace A066436.P14561456760588900741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074148 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066436.P14561456760588900741

namespace A066436

/-- `∩[A074148(n+1), A256917(n+1)]` -/
def P14561456760588900741.Spec : Prop :=
  ∀ n, (P14561456760588900741.a n : ℤ) = A066436 (n + 1)

end A066436

/-! ## A066436.P8678035725097261030

`∩[A178218(n+1), A256917(n+1)]`
-/

namespace A066436.P8678035725097261030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066436.P8678035725097261030

namespace A066436

/-- `∩[A178218(n+1), A256917(n+1)]` -/
def P8678035725097261030.Spec : Prop :=
  ∀ n, (P8678035725097261030.a n : ℤ) = A066436 (n + 1)

end A066436

/-! ## A066436.P439084514247528235

`∩[A256917(n+1), A105638(n+3)]`
-/

namespace A066436.P439084514247528235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105638 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066436.P439084514247528235

namespace A066436

/-- `∩[A256917(n+1), A105638(n+3)]` -/
def P439084514247528235.Spec : Prop :=
  ∀ n, (P439084514247528235.a n : ℤ) = A066436 (n + 1)

end A066436

/-! ## A066436.P17554735043487212696

`∩[A144695(n+1), A256917(n+1)]`
-/

namespace A066436.P17554735043487212696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144695 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066436.P17554735043487212696

namespace A066436

/-- `∩[A144695(n+1), A256917(n+1)]` -/
def P17554735043487212696.Spec : Prop :=
  ∀ n, (P17554735043487212696.a n : ℤ) = A066436 (n + 1)

end A066436

/-! ## A066436.P16588878173723116338

`∩[A243009(n+1), A056220(n)]`
-/

namespace A066436.P16588878173723116338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243009 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056220 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066436.P16588878173723116338

namespace A066436

/-- `∩[A243009(n+1), A056220(n)]` -/
def P16588878173723116338.Spec : Prop :=
  ∀ n, (P16588878173723116338.a n : ℤ) = A066436 (n + 1)

end A066436

/-! ## A066436.P13820375053118337298

`∩[A243009(n+1), A128223(n)]`
-/

namespace A066436.P13820375053118337298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243009 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128223 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066436.P13820375053118337298

namespace A066436

/-- `∩[A243009(n+1), A128223(n)]` -/
def P13820375053118337298.Spec : Prop :=
  ∀ n, (P13820375053118337298.a n : ℤ) = A066436 (n + 1)

end A066436

/-! ## A066436.P8883729503907279444

`∩[A074148(n+1), A243009(n+1)]`
-/

namespace A066436.P8883729503907279444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074148 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243009 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066436.P8883729503907279444

namespace A066436

/-- `∩[A074148(n+1), A243009(n+1)]` -/
def P8883729503907279444.Spec : Prop :=
  ∀ n, (P8883729503907279444.a n : ℤ) = A066436 (n + 1)

end A066436

/-! ## A066436.P12018830056417097018

`∩[A144695(n+1), A243009(n+1)]`
-/

namespace A066436.P12018830056417097018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144695 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243009 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066436.P12018830056417097018

namespace A066436

/-- `∩[A144695(n+1), A243009(n+1)]` -/
def P12018830056417097018.Spec : Prop :=
  ∀ n, (P12018830056417097018.a n : ℤ) = A066436 (n + 1)

end A066436

/-! ## A066436.P4498239057747482402

`∩[A155946(n+1), A243009(n+1)]`
-/

namespace A066436.P4498239057747482402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243009 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066436.P4498239057747482402

namespace A066436

/-- `∩[A155946(n+1), A243009(n+1)]` -/
def P4498239057747482402.Spec : Prop :=
  ∀ n, (P4498239057747482402.a n : ℤ) = A066436 (n + 1)

end A066436

/-! ## A066436.P17175725995777350445

`∩[A178218(n+1), A243009(n+1)]`
-/

namespace A066436.P17175725995777350445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243009 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066436.P17175725995777350445

namespace A066436

/-- `∩[A178218(n+1), A243009(n+1)]` -/
def P17175725995777350445.Spec : Prop :=
  ∀ n, (P17175725995777350445.a n : ℤ) = A066436 (n + 1)

end A066436

/-! ## A066436.P6227668409004373932

`∩[A105638(n+3), A243009(n+1)]`
-/

namespace A066436.P6227668409004373932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105638 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243009 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066436.P6227668409004373932

namespace A066436

/-- `∩[A105638(n+3), A243009(n+1)]` -/
def P6227668409004373932.Spec : Prop :=
  ∀ n, (P6227668409004373932.a n : ℤ) = A066436 (n + 1)

end A066436

/-! ## A066436.P15485336891469547608

`p?[2*n²-1]`
-/

namespace A066436.P15485336891469547608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n ^ 2 : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A066436.P15485336891469547608

namespace A066436

/-- `p?[2*n²-1]` -/
def P15485336891469547608.Spec : Prop :=
  ∀ n, P15485336891469547608.a n = A066436 (n + 1)

end A066436

/-!
# A066437: a(n) = max_{k} {T(n,k)} where T(n,k) is the "phi/sigma tug-of-war sequence with seed n" defined by T(n,1) = phi(n), T(n,2) = sigma(phi(n)), T(n,3) = phi(sigma(phi(n))), ..., T(n,k) = phi(T(n,k-1)) if k is odd and = sigma(T(n,k-1)) if k is even.

The programs for A066437, there is no canonical definition to state claims against.
-/

/-! ## A066437.P16677105174257953282

`A096864(A062402(n+1))`
-/

namespace A066437.P16677105174257953282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096864 (A062402 (n + 1)).toNat

end

end A066437.P16677105174257953282

/-! ## A066437.P28395294129231568

`A096864(A015126(n+1))`
-/

namespace A066437.P28395294129231568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096864 (A015126 (n + 1)).toNat

end

end A066437.P28395294129231568

/-!
# A066438: a(n) = 7^n mod n.

The programs for A066438, the canonical program `A066438.P12602614700604528046` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066438 has offset 1).

The definition of A066438 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7^(n+1))%(n+1)` (program `A066438.P12602614700604528046`, by `A066438.P12602614700604528046.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A066438.P12602614700604528046

`(7^(n+1))%(n+1)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066438

/-- `(7^(n+1))%(n+1)` -/
def P12602614700604528046.Spec : Prop :=
  ∀ n, (P12602614700604528046.a n : ℤ) = A066438 (n + 1)

theorem P12602614700604528046.correct : P12602614700604528046.Spec := by
  intro n
  simp only [A066438, Nat.add_sub_cancel]

end A066438

/-! ## A066438.P10765554375164781101

`col(A083530(n+1)+A000217(n))`
-/

namespace A066438.P10765554375164781101
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A083530 (n + 1) + A000217 n).toNat

end

end A066438.P10765554375164781101

namespace A066438

/-- `col(A083530(n+1)+A000217(n))` -/
def P10765554375164781101.Spec : Prop :=
  ∀ n, (P10765554375164781101.a n : ℤ) = A066438 (n + 1)

end A066438

/-! ## A066438.P2929971270170118834

`A114448(A055999(n+4))`
-/

namespace A066438.P2929971270170118834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114448 (A055999 (n + 4)).toNat

end

end A066438.P2929971270170118834

namespace A066438

/-- `A114448(A055999(n+4))` -/
def P2929971270170118834.Spec : Prop :=
  ∀ n, P2929971270170118834.a n = A066438 (n + 1)

end A066438

/-!
# A066439: a(n) = 8^n mod n.

The programs for A066439, the canonical program `A066439.P3517508370660613833` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066439 has offset 1).

The definition of A066439 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(8^(n+1))%(n+1)` (program `A066439.P3517508370660613833`, by `A066439.P3517508370660613833.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A066439.P3517508370660613833

`(8^(n+1))%(n+1)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066439

/-- `(8^(n+1))%(n+1)` -/
def P3517508370660613833.Spec : Prop :=
  ∀ n, (P3517508370660613833.a n : ℤ) = A066439 (n + 1)

theorem P3517508370660613833.correct : P3517508370660613833.Spec := by
  intro n
  simp only [A066439, Nat.add_sub_cancel]

end A066439

/-! ## A066439.P3025761140967295554

`abs(A122803(2*n+n+3)%(n+1))`
-/

namespace A066439.P3025761140967295554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (A122803 (2 * n + (n + 3))) (n + 1 : ℤ)|

end

end A066439.P3025761140967295554

namespace A066439

/-- `abs(A122803(2*n+n+3)%(n+1))` -/
def P3025761140967295554.Spec : Prop :=
  ∀ n, P3025761140967295554.a n = A066439 (n + 1)

end A066439

/-! ## A066439.P2386481005045955067

`n-A163383(3*(n+1))%(n+1)`
-/

namespace A066439.P2386481005045955067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.tmod (A163383 (3 * (n + 1))) (n + 1 : ℤ)

end

end A066439.P2386481005045955067

namespace A066439

/-- `n-A163383(3*(n+1))%(n+1)` -/
def P2386481005045955067.Spec : Prop :=
  ∀ n, P2386481005045955067.a n = A066439 (n + 1)

end A066439

/-! ## A066439.P18038339727679939474

`A094263(A000096(n+8)-7)`
-/

namespace A066439.P18038339727679939474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094263 (A000096 (n + 8) - 7).toNat

end

end A066439.P18038339727679939474

namespace A066439

/-- `A094263(A000096(n+8)-7)` -/
def P18038339727679939474.Spec : Prop :=
  ∀ n, P18038339727679939474.a n = A066439 (n + 1)

end A066439

/-!
# A066440: a(n) = 9^n mod n.

The programs for A066440, the canonical program `A066440.P1115486426012071887` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066440 has offset 1).

The definition of A066440 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(9^(n+1))%(n+1)` (program `A066440.P1115486426012071887`, by `A066440.P1115486426012071887.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A066440.P1115486426012071887

`(9^(n+1))%(n+1)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066440

/-- `(9^(n+1))%(n+1)` -/
def P1115486426012071887.Spec : Prop :=
  ∀ n, (P1115486426012071887.a n : ℤ) = A066440 (n + 1)

theorem P1115486426012071887.correct : P1115486426012071887.Spec := by
  intro n
  simp only [A066440, Nat.add_sub_cancel]

end A066440

/-! ## A066440.P13169412004970778125

`A060154(A034856(7+n)+11)`
-/

namespace A066440.P13169412004970778125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060154 (A034856 (7 + n) + 11).toNat

end

end A066440.P13169412004970778125

namespace A066440

/-- `A060154(A034856(7+n)+11)` -/
def P13169412004970778125.Spec : Prop :=
  ∀ n, P13169412004970778125.a n = A066440 (n + 1)

end A066440

/-! ## A066440.P10357522596004281409

`A114448(Δ[A264443(2*(n+2))]/2)`
-/

namespace A066440.P10357522596004281409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114448 (SequenceMachineLib.roundAway ((f1 (n + 1) - f1 n : ℚ) / 2)).toNat

end

end A066440.P10357522596004281409

namespace A066440

/-- `A114448(Δ[A264443(2*(n+2))]/2)` -/
def P10357522596004281409.Spec : Prop :=
  ∀ n, P10357522596004281409.a n = A066440 (n + 1)

end A066440

/-! ## A066440.P2846028648676351597

`A094263(A000096(n+8)+n+2)`
-/

namespace A066440.P2846028648676351597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094263 (A000096 (n + 8) + (n + 2 : ℤ)).toNat

end

end A066440.P2846028648676351597

namespace A066440

/-- `A094263(A000096(n+8)+n+2)` -/
def P2846028648676351597.Spec : Prop :=
  ∀ n, P2846028648676351597.a n = A066440 (n + 1)

end A066440

/-!
# A066441: a(n) = 11^n mod n.

The programs for A066441, the canonical program `A066441.P15947786321128710794` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066441 has offset 1).

The definition of A066441 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(11^(n+1))%(n+1)` (program `A066441.P15947786321128710794`, by `A066441.P15947786321128710794.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A066441.P15947786321128710794

`(11^(n+1))%(n+1)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066441

/-- `(11^(n+1))%(n+1)` -/
def P15947786321128710794.Spec : Prop :=
  ∀ n, (P15947786321128710794.a n : ℤ) = A066441 (n + 1)

theorem P15947786321128710794.correct : P15947786321128710794.Spec := by
  intro n
  simp only [A066441, Nat.add_sub_cancel]

end A066441

/-! ## A066441.P17150168292826048851

`A060154(A000217(n+10)+11)`
-/

namespace A066441.P17150168292826048851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060154 (A000217 (n + 10) + 11).toNat

end

end A066441.P17150168292826048851

namespace A066441

/-- `A060154(A000217(n+10)+11)` -/
def P17150168292826048851.Spec : Prop :=
  ∀ n, P17150168292826048851.a n = A066441 (n + 1)

end A066441

/-! ## A066441.P12922433110894922555

`abs(∏[-a(n-1)]%(n+1))` with `a(0)=11`
-/

namespace A066441.P12922433110894922555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [11] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (∏ j ∈ Finset.range (n + 1), f1 j) (n + 1 : ℤ)|

end

end A066441.P12922433110894922555

namespace A066441

/-- `abs(∏[-a(n-1)]%(n+1))` -/
def P12922433110894922555.Spec : Prop :=
  ∀ n, P12922433110894922555.a n = A066441 (n + 1)

end A066441

/-!
# A066442: a(n) = 12^n mod n.

The programs for A066442, the canonical program `A066442.P352922937544455410` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066442 has offset 1).

The definition of A066442 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(12^(n+1))%(n+1)` (program `A066442.P352922937544455410`, by `A066442.P352922937544455410.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A066442.P352922937544455410

`(12^(n+1))%(n+1)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066442

/-- `(12^(n+1))%(n+1)` -/
def P352922937544455410.Spec : Prop :=
  ∀ n, (P352922937544455410.a n : ℤ) = A066442 (n + 1)

theorem P352922937544455410.correct : P352922937544455410.Spec := by
  intro n
  simp only [A066442, Nat.add_sub_cancel]

end A066442

/-!
# A066443: Number of distinct paths of length 2n+1 along edges of a unit cube between two fixed adjacent vertices.

The programs for A066443, the canonical program `A066443.P4391103697561392204` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066443 has offset 0).

The definition of A066443 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A066443.P9668224142435828316

`ogf((1-3x)/(1-10x+9x^2))`
-/

namespace A066443.P9668224142435828316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, -10, 9] n

end

end A066443.P9668224142435828316

namespace A066443

/-- `ogf((1-3x)/(1-10x+9x^2))` -/
def P9668224142435828316.Spec : Prop :=
  ∀ n, P9668224142435828316.a n = A066443 n

/-- Found by the tactic `generating_function`. -/
theorem P9668224142435828316.correct : P9668224142435828316.Spec := by
  sequence_tactic Tactics.generating_function [A066443] [A066443.P9668224142435828316.a, A066443.P4391103697561392204.a] [] {numerator := [1, -3], denominator := [1, -10, 9], expansion := "program", seeds := 1, shifts := [1], features := []}

end A066443

/-! ## A066443.P8455512194634833787

`∑{#}[2*n, (-3)^#]`
-/

namespace A066443.P8455512194634833787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-3) ^ k

end

end A066443.P8455512194634833787

namespace A066443

/-- `∑{#}[2*n, (-3)^#]` -/
def P8455512194634833787.Spec : Prop :=
  ∀ n, P8455512194634833787.a n = A066443 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8455512194634833787.correct : P8455512194634833787.Spec := by
  sequence_tactic Tactics.keepers_merged [A066443] [A066443.P8455512194634833787.f1, A066443.P8455512194634833787.a, A066443.P4391103697561392204.a] []

end A066443

/-! ## A066443.P4391103697561392204

`9*a(n-1)-2` with `a(0)=1`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066443

/-- `9*a(n-1)-2` -/
def P4391103697561392204.Spec : Prop :=
  ∀ n, P4391103697561392204.a n = A066443 n

theorem P4391103697561392204.correct : P4391103697561392204.Spec := by
  intro n
  simp only [A066443]

end A066443

/-! ## A066443.P5519562469334544633

`(3^(2*n+1)+1)/4`
-/

namespace A066443.P5519562469334544633
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ (2 * n + 1) + 1 : ℚ) / 4

end

end A066443.P5519562469334544633

namespace A066443

/-- `(3^(2*n+1)+1)/4` -/
def P5519562469334544633.Spec : Prop :=
  ∀ n, P5519562469334544633.a n = (A066443 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5519562469334544633.correct : P5519562469334544633.Spec := by
  sequence_tactic Tactics.recursion_induction [A066443] [A066443.P5519562469334544633.a, A066443.P4391103697561392204.a] [] {seeds := 1, shifts := [1], recursive := "canonical"}

end A066443

/-! ## A066443.P6981577500079258594

`A054880(n)+1`
-/

namespace A066443.P6981577500079258594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054880 n + 1

end

end A066443.P6981577500079258594

namespace A066443

/-- `A054880(n)+1` -/
def P6981577500079258594.Spec : Prop :=
  ∀ n, P6981577500079258594.a n = A066443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6981577500079258594.correct : P6981577500079258594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066443] [A066443.P6981577500079258594.a, A066443.P4391103697561392204.a] [A054880, A054880.P7813421718574232693.a]

end A066443

/-! ## A066443.P10971935972826940306

`6*A002452(n)+1`
-/

namespace A066443.P10971935972826940306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A002452 n + 1

end

end A066443.P10971935972826940306

namespace A066443

/-- `6*A002452(n)+1` -/
def P10971935972826940306.Spec : Prop :=
  ∀ n, P10971935972826940306.a n = A066443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10971935972826940306.correct : P10971935972826940306.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066443] [A066443.P10971935972826940306.a, A066443.P4391103697561392204.a] [A002452, A002452.P5938841596421156250.a]

end A066443

/-! ## A066443.P11446410994702152164

`record[∑[(-3)^n]]`
-/

namespace A066443.P11446410994702152164
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-3) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066443.P11446410994702152164

namespace A066443

/-- `record[∑[(-3)^n]]` -/
def P11446410994702152164.Spec : Prop :=
  ∀ n, P11446410994702152164.a n = A066443 n

end A066443

/-! ## A066443.P17938923124240791683

`lcm(9, a(n-1))-2` with `a(0)=1`
-/

namespace A066443.P17938923124240791683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lcm 9 (a (n - 1)) : ℤ) - 2

end

end A066443.P17938923124240791683

namespace A066443

/-- `lcm(9, a(n-1))-2` -/
def P17938923124240791683.Spec : Prop :=
  ∀ n, P17938923124240791683.a n = A066443 n

end A066443

/-! ## A066443.P10244144401910073867

`round(3^or(1, 2*n)/4)`
-/

namespace A066443.P10244144401910073867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((3 ^ Nat.lor 1 (2 * n) : ℚ) / 4)

end

end A066443.P10244144401910073867

namespace A066443

/-- `round(3^or(1, 2*n)/4)` -/
def P10244144401910073867.Spec : Prop :=
  ∀ n, P10244144401910073867.a n = A066443 n

end A066443

/-! ## A066443.P7793639732945891978

`round(3^xor(1, 2*n)/4)`
-/

namespace A066443.P7793639732945891978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((3 ^ Nat.xor 1 (2 * n) : ℚ) / 4)

end

end A066443.P7793639732945891978

namespace A066443

/-- `round(3^xor(1, 2*n)/4)` -/
def P7793639732945891978.Spec : Prop :=
  ∀ n, P7793639732945891978.a n = A066443 n

end A066443

/-! ## A066443.P10534300611407800245

`or(1, floor(3/4*9^n))`
-/

namespace A066443.P10534300611407800245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌊(3 : ℚ) / 4 * (9 ^ n : ℚ)⌋

end

end A066443.P10534300611407800245

namespace A066443

/-- `or(1, floor(3/4*9^n))` -/
def P10534300611407800245.Spec : Prop :=
  ∀ n, P10534300611407800245.a n = A066443 n

end A066443

/-! ## A066443.P8962113431099249578

`a(n-1)/(1/3)²-2` with `a(0)=1`
-/

namespace A066443.P8962113431099249578
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / ((1 : ℚ) / 3) ^ 2 - 2

end

end A066443.P8962113431099249578

namespace A066443

/-- `a(n-1)/(1/3)²-2` -/
def P8962113431099249578.Spec : Prop :=
  ∀ n, P8962113431099249578.a n = (A066443 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P8962113431099249578.correct : P8962113431099249578.Spec := by
  sequence_tactic Tactics.offset_window_closers [A066443] [A066443.P8962113431099249578.a, A066443.P4391103697561392204.a] []

end A066443

/-! ## A066443.P3501707096905688021

`∑[A092810(n)]`
-/

namespace A066443.P3501707096905688021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092810 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066443.P3501707096905688021

namespace A066443

/-- `∑[A092810(n)]` -/
def P3501707096905688021.Spec : Prop :=
  ∀ n, P3501707096905688021.a n = A066443 n

end A066443

/-! ## A066443.P6216269404671469503

`A014983(Δ[n²])`
-/

namespace A066443.P6216269404671469503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014983 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A066443.P6216269404671469503

namespace A066443

/-- `A014983(Δ[n²])` -/
def P6216269404671469503.Spec : Prop :=
  ∀ n, P6216269404671469503.a n = A066443 n

end A066443

/-! ## A066443.P5779275115443044111

`A015518(Δ[n²])`
-/

namespace A066443.P5779275115443044111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015518 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A066443.P5779275115443044111

namespace A066443

/-- `A015518(Δ[n²])` -/
def P5779275115443044111.Spec : Prop :=
  ∀ n, P5779275115443044111.a n = A066443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5779275115443044111.correct : P5779275115443044111.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066443] [A066443.P5779275115443044111.f1, A066443.P5779275115443044111.a, A066443.P4391103697561392204.a] [A015518, A015518.P6264788535366608161.a]

end A066443

/-! ## A066443.P8636387262708001728

`A122983(Δ[n²])`
-/

namespace A066443.P8636387262708001728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122983 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A066443.P8636387262708001728

namespace A066443

/-- `A122983(Δ[n²])` -/
def P8636387262708001728.Spec : Prop :=
  ∀ n, P8636387262708001728.a n = A066443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8636387262708001728.correct : P8636387262708001728.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066443] [A066443.P8636387262708001728.f1, A066443.P8636387262708001728.a, A066443.P4391103697561392204.a] [A122983, A122983.P4975975740937140405.a]

end A066443

/-! ## A066443.P9357919667400055167

`A167205(Δ[n²])`
-/

namespace A066443.P9357919667400055167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167205 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A066443.P9357919667400055167

namespace A066443

/-- `A167205(Δ[n²])` -/
def P9357919667400055167.Spec : Prop :=
  ∀ n, P9357919667400055167.a n = A066443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9357919667400055167.correct : P9357919667400055167.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066443] [A066443.P9357919667400055167.f1, A066443.P9357919667400055167.a, A066443.P4391103697561392204.a] [A167205, A167205.P7567646958544867269.a]

end A066443

/-! ## A066443.P9806429253575885587

`A329008(Δ[n²])`
-/

namespace A066443.P9806429253575885587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329008 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A066443.P9806429253575885587

namespace A066443

/-- `A329008(Δ[n²])` -/
def P9806429253575885587.Spec : Prop :=
  ∀ n, P9806429253575885587.a n = A066443 n

end A066443

/-! ## A066443.P2234613036775722931

`A382171(Δ[n²])`
-/

namespace A066443.P2234613036775722931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382171 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A066443.P2234613036775722931

namespace A066443

/-- `A382171(Δ[n²])` -/
def P2234613036775722931.Spec : Prop :=
  ∀ n, P2234613036775722931.a n = A066443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2234613036775722931.correct : P2234613036775722931.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A066443] [A066443.P2234613036775722931.f1, A066443.P2234613036775722931.a, A066443.P4391103697561392204.a] [A382171, A382171.P2091322236583926105.a]

end A066443

/-!
# A066444: a(n) = 11^n mod n^11.

The programs for A066444, the canonical program `A066444.P1706152699882441895` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066444 has offset 1).

The definition of A066444 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(11^(n+1))%((n+1)^11)` (program `A066444.P1706152699882441895`, by `A066444.P1706152699882441895.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A066444.P1706152699882441895

`(11^(n+1))%((n+1)^11)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066444

/-- `(11^(n+1))%((n+1)^11)` -/
def P1706152699882441895.Spec : Prop :=
  ∀ n, (P1706152699882441895.a n : ℤ) = A066444 (n + 1)

theorem P1706152699882441895.correct : P1706152699882441895.Spec := by
  intro n
  simp only [A066444, Nat.add_sub_cancel]

end A066444

/-! ## A066444.P12847650854230210771

`11^(a(floor(n/10))+n+1)` with `a(0)=0`
-/

namespace A066444.P12847650854230210771
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  11 ^ (a ⌊(n : ℚ) / 10⌋.toNat + n + 1)

end

end A066444.P12847650854230210771

namespace A066444

/-- `11^(a(floor(n/10))+n+1)` -/
def P12847650854230210771.Spec : Prop :=
  ∀ n, (P12847650854230210771.a n : ℤ) = A066444 (n + 1)

end A066444

/-! ## A066444.P2667058261748999631

`(a(n-∑{digits}[n, #])+11)^(n+1)` with `a(0)=0`
-/

namespace A066444.P2667058261748999631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (a (n - ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum) + 11) ^ (n + 1)

end

end A066444.P2667058261748999631

namespace A066444

/-- `(a(n-∑{digits}[n, #])+11)^(n+1)` -/
def P2667058261748999631.Spec : Prop :=
  ∀ n, (P2667058261748999631.a n : ℤ) = A066444 (n + 1)

end A066444

/-! ## A066444.P5649451827188423778

`11^A111705(n+1)*ceil(n/63)`
-/

namespace A066444.P5649451827188423778
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (11 : ℚ) ^ (A111705 (n + 1) : ℤ) * (⌈(n : ℚ) / 63⌉ : ℚ)

end

end A066444.P5649451827188423778

namespace A066444

/-- `11^A111705(n+1)*ceil(n/63)` -/
def P5649451827188423778.Spec : Prop :=
  ∀ n, P5649451827188423778.a n = (A066444 (n + 1) : ℚ)

end A066444

/-! ## A066444.P15383241869607761511

`11^(A323522(n)^a(n-1)+n)` with `a(0)=0`
-/

namespace A066444.P15383241869607761511
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0] fun n a =>
  (11 : ℝ) ^ ((A323522 n : ℝ) ^ (a (n - 1)) + (n : ℝ))

end

end A066444.P15383241869607761511

namespace A066444

/-- `11^(A323522(n)^a(n-1)+n)` -/
def P15383241869607761511.Spec : Prop :=
  ∀ n, P15383241869607761511.a n = (A066444 (n + 1) : ℝ)

end A066444

/-!
# A066445: a(n) = 12^n mod n^12.

The programs for A066445, the canonical program `A066445.P14926757954162944365` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066445 has offset 1).

The definition of A066445 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(12^(n+1))%((n+1)^12)` (program `A066445.P14926757954162944365`, by `A066445.P14926757954162944365.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A066445.P14926757954162944365

`(12^(n+1))%((n+1)^12)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066445

/-- `(12^(n+1))%((n+1)^12)` -/
def P14926757954162944365.Spec : Prop :=
  ∀ n, (P14926757954162944365.a n : ℤ) = A066445 (n + 1)

theorem P14926757954162944365.correct : P14926757954162944365.Spec := by
  intro n
  simp only [A066445, Nat.add_sub_cancel]

end A066445

/-! ## A066445.P14569284080474455483

`and(12^(A062399(n)+1), or(2, -n))`
-/

namespace A066445.P14569284080474455483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.roundAway ((12 : ℚ) ^ (A062399 n + 1 : ℤ))) (Int.lor 2 (-(n : ℤ)))

end

end A066445.P14569284080474455483

namespace A066445

/-- `and(12^(A062399(n)+1), or(2, -n))` -/
def P14569284080474455483.Spec : Prop :=
  ∀ n, P14569284080474455483.a n = A066445 (n + 1)

end A066445

/-! ## A066445.P7969384179260633928

`and(-n, A001021(A061497(n+1)))`
-/

namespace A066445.P7969384179260633928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-(n : ℤ)) (A001021 (A061497 (n + 1)).toNat)

end

end A066445.P7969384179260633928

namespace A066445

/-- `and(-n, A001021(A061497(n+1)))` -/
def P7969384179260633928.Spec : Prop :=
  ∀ n, P7969384179260633928.a n = A066445 (n + 1)

end A066445

/-! ## A066445.P7308267506609003998

`A135453(A318405(∑[n]))^(n+1)`
-/

namespace A066445.P7308267506609003998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135453 (A318405 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat ^ (n + 1)

end

end A066445.P7308267506609003998

namespace A066445

/-- `A135453(A318405(∑[n]))^(n+1)` -/
def P7308267506609003998.Spec : Prop :=
  ∀ n, P7308267506609003998.a n = A066445 (n + 1)

end A066445

/-! ## A066445.P11525182932357463438

`A061395(3^n)*A067419(n+1)`
-/

namespace A066445.P11525182932357463438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (3 ^ n) * A067419 (n + 1)

end

end A066445.P11525182932357463438

namespace A066445

/-- `A061395(3^n)*A067419(n+1)` -/
def P11525182932357463438.Spec : Prop :=
  ∀ n, P11525182932357463438.a n = A066445 (n + 1)

end A066445

/-!
# A066446: Number of unordered divisor pairs of n.

The programs for A066446, the canonical program `A066446.P5739828571146208619` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066446 has offset 1).

The definition of A066446 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A066446.P8762638996667439588

`C(A000005(n+1), 2)`
-/

namespace A066446.P8762638996667439588
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000005 (n + 1)).toNat 2

end

end A066446.P8762638996667439588

namespace A066446

/-- `C(A000005(n+1), 2)` -/
def P8762638996667439588.Spec : Prop :=
  ∀ n, (P8762638996667439588.a n : ℤ) = A066446 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P8762638996667439588.correct : P8762638996667439588.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A066446] [A066446.P8762638996667439588.a, A066446.P5739828571146208619.a] [A000005, A000005.P16091521709108585461.a, A000217, A000217.P10269402890581615239.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A066446

/-! ## A066446.P17439922736126120250

`∑{d}[n+1, A063647(#)]`
-/

namespace A066446.P17439922736126120250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A063647 d

end

end A066446.P17439922736126120250

namespace A066446

/-- `∑{d}[n+1, A063647(#)]` -/
def P17439922736126120250.Spec : Prop :=
  ∀ n, P17439922736126120250.a n = A066446 (n + 1)

end A066446

/-! ## A066446.P5739828571146208619

`A000217(A000005(n+1)-1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A066446

/-- `A000217(A000005(n+1)-1)` -/
def P5739828571146208619.Spec : Prop :=
  ∀ n, P5739828571146208619.a n = A066446 (n + 1)

theorem P5739828571146208619.correct : P5739828571146208619.Spec := by
  intro n
  simp only [A066446, Nat.add_sub_cancel]

end A066446

/-! ## A066446.P6668623098676147078

`A184389(n+1)-A000005(n+1)`
-/

namespace A066446.P6668623098676147078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184389 (n + 1) - A000005 (n + 1)

end

end A066446.P6668623098676147078

namespace A066446

/-- `A184389(n+1)-A000005(n+1)` -/
def P6668623098676147078.Spec : Prop :=
  ∀ n, P6668623098676147078.a n = A066446 (n + 1)

end A066446

/-! ## A066446.P13259793063326454559

`A035116(n+1)-A184389(n+1)`
-/

namespace A066446.P13259793063326454559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035116 (n + 1) - A184389 (n + 1)

end

end A066446.P13259793063326454559

namespace A066446

/-- `A035116(n+1)-A184389(n+1)` -/
def P13259793063326454559.Spec : Prop :=
  ∀ n, P13259793063326454559.a n = A066446 (n + 1)

end A066446

/-! ## A066446.P9625465378061668550

`A000005(n+1)*(A000005(n+1)-1)/2`
-/

namespace A066446.P9625465378061668550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) * (A000005 (n + 1) - 1) : ℚ) / 2

end

end A066446.P9625465378061668550

namespace A066446

/-- `A000005(n+1)*(A000005(n+1)-1)/2` -/
def P9625465378061668550.Spec : Prop :=
  ∀ n, P9625465378061668550.a n = (A066446 (n + 1) : ℚ)

end A066446

/-! ## A066446.P8454860972801944199

`C(∏{e}[n+1, #+1], 2)`
-/

namespace A066446.P8454860972801944199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) 2

end

end A066446.P8454860972801944199

namespace A066446

/-- `C(∏{e}[n+1, #+1], 2)` -/
def P8454860972801944199.Spec : Prop :=
  ∀ n, (P8454860972801944199.a n : ℤ) = A066446 (n + 1)

end A066446

/-! ## A066446.P3306233317356098396

`C(∑{d}[n+1, gcd(n, #)], 2)`
-/

namespace A066446.P3306233317356098396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ d ∈ Nat.divisors (f1 n), Nat.gcd n d) 2

end

end A066446.P3306233317356098396

namespace A066446

/-- `C(∑{d}[n+1, gcd(n, #)], 2)` -/
def P3306233317356098396.Spec : Prop :=
  ∀ n, (P3306233317356098396.a n : ℤ) = A066446 (n + 1)

end A066446

/-! ## A066446.P7704035819232332748

`C(Δ[A006218(n)], 2)`
-/

namespace A066446.P7704035819232332748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (n + 1) - f1 n).toNat 2

end

end A066446.P7704035819232332748

namespace A066446

/-- `C(Δ[A006218(n)], 2)` -/
def P7704035819232332748.Spec : Prop :=
  ∀ n, (P7704035819232332748.a n : ℤ) = A066446 (n + 1)

end A066446

/-! ## A066446.P9892268926378380442

`C(Δ[A054519(n)], 2)`
-/

namespace A066446.P9892268926378380442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (n + 1) - f1 n).toNat 2

end

end A066446.P9892268926378380442

namespace A066446

/-- `C(Δ[A054519(n)], 2)` -/
def P9892268926378380442.Spec : Prop :=
  ∀ n, (P9892268926378380442.a n : ℤ) = A066446 (n + 1)

end A066446

/-! ## A066446.P873543673654374102

`A337524(n+1)/2`
-/

namespace A066446.P873543673654374102
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A337524 (n + 1) : ℚ) / 2

end

end A066446.P873543673654374102

namespace A066446

/-- `A337524(n+1)/2` -/
def P873543673654374102.Spec : Prop :=
  ∀ n, P873543673654374102.a n = (A066446 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P873543673654374102.correct : P873543673654374102.Spec := by
  sequence_tactic Tactics.unfold_references [A066446] [A066446.P873543673654374102.a, A066446.P5739828571146208619.a] [A000005, A000005.P16091521709108585461.a, A000217, A000217.P10269402890581615239.a, A337524, A337524.P14779419194891698321.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a] {features := ["choose"]}

end A066446

/-! ## A066446.P2024104220664680761

`C(A032741(n+1)+1, 2)`
-/

namespace A066446.P2024104220664680761
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A032741 (n + 1) + 1).toNat 2

end

end A066446.P2024104220664680761

namespace A066446

/-- `C(A032741(n+1)+1, 2)` -/
def P2024104220664680761.Spec : Prop :=
  ∀ n, (P2024104220664680761.a n : ℤ) = A066446 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P2024104220664680761.correct : P2024104220664680761.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A066446] [A066446.P2024104220664680761.a, A066446.P5739828571146208619.a] [A000005, A000005.P16091521709108585461.a, A000217, A000217.P10269402890581615239.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A066446

/-! ## A066446.P9168935698581500826

`C(A334954(n+1)-1, 2)`
-/

namespace A066446.P9168935698581500826
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A334954 (n + 1) - 1).toNat 2

end

end A066446.P9168935698581500826

namespace A066446

/-- `C(A334954(n+1)-1, 2)` -/
def P9168935698581500826.Spec : Prop :=
  ∀ n, (P9168935698581500826.a n : ℤ) = A066446 (n + 1)

end A066446

/-! ## A066446.P6538011542472327731

`C(A320111(2*(n+1)), 2)`
-/

namespace A066446.P6538011542472327731
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A320111 (2 * (n + 1))).toNat 2

end

end A066446.P6538011542472327731

namespace A066446

/-- `C(A320111(2*(n+1)), 2)` -/
def P6538011542472327731.Spec : Prop :=
  ∀ n, (P6538011542472327731.a n : ℤ) = A066446 (n + 1)

end A066446

/-! ## A066446.P17005124013177958650

`C(A062011(n+1)/2, 2)`
-/

namespace A066446.P17005124013177958650
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway ((A062011 (n + 1) : ℚ) / 2)).toNat 2

end

end A066446.P17005124013177958650

namespace A066446

/-- `C(A062011(n+1)/2, 2)` -/
def P17005124013177958650.Spec : Prop :=
  ∀ n, (P17005124013177958650.a n : ℤ) = A066446 (n + 1)

end A066446

/-! ## A066446.P6628962579961929113

`C(A158907(n+1)-n, 2)`
-/

namespace A066446.P6628962579961929113
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A158907 (n + 1) - (n : ℤ)).toNat 2

end

end A066446.P6628962579961929113

namespace A066446

/-- `C(A158907(n+1)-n, 2)` -/
def P6628962579961929113.Spec : Prop :=
  ∀ n, (P6628962579961929113.a n : ℤ) = A066446 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P6628962579961929113.correct : P6628962579961929113.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A066446] [A066446.P6628962579961929113.a, A066446.P5739828571146208619.a] [A000005, A000005.P16091521709108585461.a, A000217, A000217.P10269402890581615239.a, A158907, A158907.P7286143353781437512.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A066446

/-! ## A066446.P17185482948481928699

`A000217(A032741(n+1))`
-/

namespace A066446.P17185482948481928699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A032741 (n + 1)).toNat

end

end A066446.P17185482948481928699

namespace A066446

/-- `A000217(A032741(n+1))` -/
def P17185482948481928699.Spec : Prop :=
  ∀ n, P17185482948481928699.a n = A066446 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17185482948481928699.correct : P17185482948481928699.Spec := by
  sequence_tactic Tactics.unfold_references [A066446] [A066446.P17185482948481928699.a, A066446.P5739828571146208619.a] [A000005, A000005.P16091521709108585461.a, A000217, A000217.P10269402890581615239.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a] {features := ["choose"]}

end A066446

/-! ## A066446.P7444852593504726493

`A080344(A035116(n+1))`
-/

namespace A066446.P7444852593504726493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080344 (A035116 (n + 1)).toNat

end

end A066446.P7444852593504726493

namespace A066446

/-- `A080344(A035116(n+1))` -/
def P7444852593504726493.Spec : Prop :=
  ∀ n, P7444852593504726493.a n = A066446 (n + 1)

end A066446

/-! ## A066446.P15607288759314992982

`A001971(A114003(n+1))`
-/

namespace A066446.P15607288759314992982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001971 (A114003 (n + 1)).toNat

end

end A066446.P15607288759314992982

namespace A066446

/-- `A001971(A114003(n+1))` -/
def P15607288759314992982.Spec : Prop :=
  ∀ n, P15607288759314992982.a n = A066446 (n + 1)

end A066446

/-! ## A066446.P4713683958163906252

`A161680(A000005(n+1))`
-/

namespace A066446.P4713683958163906252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (A000005 (n + 1)).toNat

end

end A066446.P4713683958163906252

namespace A066446

/-- `A161680(A000005(n+1))` -/
def P4713683958163906252.Spec : Prop :=
  ∀ n, P4713683958163906252.a n = A066446 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P4713683958163906252.correct : P4713683958163906252.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A066446] [A066446.P4713683958163906252.a, A066446.P5739828571146208619.a] [A000005, A000005.P16091521709108585461.a, A000217, A000217.P10269402890581615239.a, A161680, A161680.P17206074215489759881.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A066446

/-!
# A066447: Number of basis partitions (or basic partitions) of n.

The programs for A066447, there is no canonical definition to state claims against.
-/

/-! ## A066447.P4943325260402207144

`A000726(n)-A350636(n)`
-/

namespace A066447.P4943325260402207144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000726 n - A350636 n

end

end A066447.P4943325260402207144

/-! ## A066447.P6152559855663390095

`A339404(n)+A339405(n)-A350636(n)`
-/

namespace A066447.P6152559855663390095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339404 n + (A339405 n - A350636 n)

end

end A066447.P6152559855663390095

/-! ## A066447.P11192271360567848326

`A116634(n+3)-A116634(n)-A350636(n)`
-/

namespace A066447.P11192271360567848326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116634 (n + 3) - A116634 n - A350636 n

end

end A066447.P11192271360567848326

/-! ## A066447.P486790704563405092

`A000041(n)-(A350636(n)+A295341(n))`
-/

namespace A066447.P486790704563405092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - (A350636 n + A295341 n)

end

end A066447.P486790704563405092

/-! ## A066447.P14458769745175567194

`A035385(2*n)-A350636(n)`
-/

namespace A066447.P14458769745175567194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035385 (2 * n) - A350636 n

end

end A066447.P14458769745175567194

/-! ## A066447.P17888854551909240175

`A116633(A001840(n))-A350636(n)`
-/

namespace A066447.P17888854551909240175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116633 (A001840 n).toNat - A350636 n

end

end A066447.P17888854551909240175

/-! ## A066447.P405867334780262204

`A116633(A002264(∑[n+1]))-A350636(n)`
-/

namespace A066447.P405867334780262204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116633 (A002264 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat - A350636 n

end

end A066447.P405867334780262204

/-! ## A066447.P868904588109467914

`A124094(∑[n+3])-A350636(n)`
-/

namespace A066447.P868904588109467914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124094 (∑ j ∈ Finset.range (n + 1), f1 j) - A350636 n

end

end A066447.P868904588109467914

/-! ## A066447.P12353745094214729477

`A286653(Δ[A006503(n)])-A350636(n)`
-/

namespace A066447.P12353745094214729477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006503 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286653 (f1 (n + 1) - f1 n).toNat - A350636 n

end

end A066447.P12353745094214729477

/-!
# A066448: Triangle T(n,k) giving number of basis partitions of n with a Durfee square of order k (n >= 0, 0 <= k <= n).

The programs for A066448, there is no canonical definition to state claims against.
-/

/-! ## A066448.P17329759817659742462

`A037135(A351870(2*(n+2)))*A187081(n)`
-/

namespace A066448.P17329759817659742462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037135 (A351870 (2 * (n + 2))).toNat * A187081 n

end

end A066448.P17329759817659742462

/-! ## A066448.P5121508175686702429

`(2-A320606(n+1))*A187081(n)`
-/

namespace A066448.P5121508175686702429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A320606 (n + 1)) * A187081 n

end

end A066448.P5121508175686702429

/-! ## A066448.P35487178459280280

`gcd(A004070(n), A320606(n+1))*A187081(n)`
-/

namespace A066448.P35487178459280280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A004070 n) (A320606 (n + 1)) : ℤ) * A187081 n

end

end A066448.P35487178459280280

/-! ## A066448.P5104545458590927894

`A187081(n)+A187081(A334548(n))`
-/

namespace A066448.P5104545458590927894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187081 n + A187081 (A334548 n).toNat

end

end A066448.P5104545458590927894

/-! ## A066448.P7749435559832034465

`A080843(A108960(n+1))`
-/

namespace A066448.P7749435559832034465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080843 (A108960 (n + 1)).toNat

end

end A066448.P7749435559832034465

/-!
# A066449: a(n) = binomial(n, phi(n)), where phi(n) is the Euler totient function.

The programs for A066449, the canonical program `A066449.P9654026996421711576` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066449 has offset 1).

The definition of A066449 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n+1, A000010(n+1))` (program `A066449.P9654026996421711576`, by `A066449.P9654026996421711576.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A066449.P9654026996421711576

`C(n+1, A000010(n+1))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A066449

/-- `C(n+1, A000010(n+1))` -/
def P9654026996421711576.Spec : Prop :=
  ∀ n, (P9654026996421711576.a n : ℤ) = A066449 (n + 1)

theorem P9654026996421711576.correct : P9654026996421711576.Spec := by
  intro n
  simp only [A066449, Nat.add_sub_cancel]

end A066449

/-! ## A066449.P11481325164284208350

`C(1+n, Δ[A002088(n)])`
-/

namespace A066449.P11481325164284208350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + n) (f1 (n + 1) - f1 n).toNat

end

end A066449.P11481325164284208350

namespace A066449

/-- `C(1+n, Δ[A002088(n)])` -/
def P11481325164284208350.Spec : Prop :=
  ∀ n, (P11481325164284208350.a n : ℤ) = A066449 (n + 1)

end A066449

/-! ## A066449.P5889146436101704644

`C(1+n, Δ[A005728(n)])`
-/

namespace A066449.P5889146436101704644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + n) (f1 (n + 1) - f1 n).toNat

end

end A066449.P5889146436101704644

namespace A066449

/-- `C(1+n, Δ[A005728(n)])` -/
def P5889146436101704644.Spec : Prop :=
  ∀ n, (P5889146436101704644.a n : ℤ) = A066449 (n + 1)

end A066449

/-! ## A066449.P60493202680403914

`C(n+1, A051953(n+1))`
-/

namespace A066449.P60493202680403914
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (A051953 (n + 1)).toNat

end

end A066449.P60493202680403914

namespace A066449

/-- `C(n+1, A051953(n+1))` -/
def P60493202680403914.Spec : Prop :=
  ∀ n, (P60493202680403914.a n : ℤ) = A066449 (n + 1)

end A066449

/-! ## A066449.P12091710202513986599

`C(n+1, A109606(n+1)+1)`
-/

namespace A066449.P12091710202513986599
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (A109606 (n + 1) + 1).toNat

end

end A066449.P12091710202513986599

namespace A066449

/-- `C(n+1, A109606(n+1)+1)` -/
def P12091710202513986599.Spec : Prop :=
  ∀ n, (P12091710202513986599.a n : ℤ) = A066449 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12091710202513986599.correct : P12091710202513986599.Spec := by
  sequence_tactic Tactics.unfold_references [A066449] [A066449.P12091710202513986599.a, A066449.P9654026996421711576.a] [A000010, A000010.P4673923239450215316.a, A109606, A109606.P2415810041766612210.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a] {features := ["choose"]}

end A066449

/-! ## A066449.P4507091963200190252

`C(n+1, A039649(n+1)-1)`
-/

namespace A066449.P4507091963200190252
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (A039649 (n + 1) - 1).toNat

end

end A066449.P4507091963200190252

namespace A066449

/-- `C(n+1, A039649(n+1)-1)` -/
def P4507091963200190252.Spec : Prop :=
  ∀ n, (P4507091963200190252.a n : ℤ) = A066449 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4507091963200190252.correct : P4507091963200190252.Spec := by
  sequence_tactic Tactics.unfold_references [A066449] [A066449.P4507091963200190252.a, A066449.P9654026996421711576.a] [A000010, A000010.P4673923239450215316.a, A039649, A039649.P16717312505280968063.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a] {features := ["choose"]}

end A066449

/-! ## A066449.P16372886307925150423

`C(n+1, A067541(2*n+1))`
-/

namespace A066449.P16372886307925150423
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (A067541 (2 * n + 1)).toNat

end

end A066449.P16372886307925150423

namespace A066449

/-- `C(n+1, A067541(2*n+1))` -/
def P16372886307925150423.Spec : Prop :=
  ∀ n, (P16372886307925150423.a n : ℤ) = A066449 (n + 1)

end A066449

/-! ## A066449.P8482402725896442215

`C(n+1, A089929(2*(n+1)))`
-/

namespace A066449.P8482402725896442215
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (A089929 (2 * (n + 1))).toNat

end

end A066449.P8482402725896442215

namespace A066449

/-- `C(n+1, A089929(2*(n+1)))` -/
def P8482402725896442215.Spec : Prop :=
  ∀ n, (P8482402725896442215.a n : ℤ) = A066449 (n + 1)

end A066449

/-! ## A066449.P6659855494932150909

`C(n+1, A309563(2*n+1))`
-/

namespace A066449.P6659855494932150909
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (A309563 (2 * n + 1)).toNat

end

end A066449.P6659855494932150909

namespace A066449

/-- `C(n+1, A309563(2*n+1))` -/
def P6659855494932150909.Spec : Prop :=
  ∀ n, (P6659855494932150909.a n : ℤ) = A066449 (n + 1)

end A066449

/-! ## A066449.P7731168754822060295

`C(n+1, A319700(2*(n+1)))`
-/

namespace A066449.P7731168754822060295
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (A319700 (2 * (n + 1))).toNat

end

end A066449.P7731168754822060295

namespace A066449

/-- `C(n+1, A319700(2*(n+1)))` -/
def P7731168754822060295.Spec : Prop :=
  ∀ n, (P7731168754822060295.a n : ℤ) = A066449 (n + 1)

end A066449

/-! ## A066449.P9798169686585559111

`C(n+1, A349137(2*n+1))`
-/

namespace A066449.P9798169686585559111
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (A349137 (2 * n + 1)).toNat

end

end A066449.P9798169686585559111

namespace A066449

/-- `C(n+1, A349137(2*n+1))` -/
def P9798169686585559111.Spec : Prop :=
  ∀ n, (P9798169686585559111.a n : ℤ) = A066449 (n + 1)

end A066449

/-! ## A066449.P14470179114271940381

`C(n+1, A282634(∑[n]+1))`
-/

namespace A066449.P14470179114271940381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (A282634 (∑ j ∈ Finset.range (n + 1), f1 j + 1)).toNat

end

end A066449.P14470179114271940381

namespace A066449

/-- `C(n+1, A282634(∑[n]+1))` -/
def P14470179114271940381.Spec : Prop :=
  ∀ n, (P14470179114271940381.a n : ℤ) = A066449 (n + 1)

end A066449

/-! ## A066449.P5637550185401692822

`A007318(∑[n+1]+A000010(n+1))`
-/

namespace A066449.P5637550185401692822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + A000010 (n + 1)).toNat

end

end A066449.P5637550185401692822

namespace A066449

/-- `A007318(∑[n+1]+A000010(n+1))` -/
def P5637550185401692822.Spec : Prop :=
  ∀ n, P5637550185401692822.a n = A066449 (n + 1)

end A066449

/-!
# A066450: a(n) is the conjectured value of the minimal number to which repeated application of the "reverse and add!" algorithm in base n does not terminate in a palindrome. If there is no such number in base n, then a(n) := -1.

The programs for A066450, there is no canonical definition to state claims against.
-/

/-! ## A066450.P16292354948519017631

`A060396(A016957(3*n+2))+A060382(n+2)`
-/

namespace A066450.P16292354948519017631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060396 (A016957 (3 * n + 2)).toNat + A060382 (n + 2)

end

end A066450.P16292354948519017631

/-! ## A066450.P17524460967183470981

`A060382(n+2)%A077408(n)`
-/

namespace A066450.P17524460967183470981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060382 (n + 2)) (A077408 n)

end

end A066450.P17524460967183470981

/-! ## A066450.P16663081804548285267

`gcd(A164141(n), A297355(n+1))*A060382(n+2)`
-/

namespace A066450.P16663081804548285267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A164141 n) (A297355 (n + 1)) : ℤ) * A060382 (n + 2)

end

end A066450.P16663081804548285267

/-! ## A066450.P5200147376255360918

`gcd(A164142(n), A297355(n+5))*A060382(n+2)`
-/

namespace A066450.P5200147376255360918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A164142 n) (A297355 (n + 5)) : ℤ) * A060382 (n + 2)

end

end A066450.P5200147376255360918

/-! ## A066450.P8004435220524746358

`A060382(n+2)+and(A002264(n), A164143(n))`
-/

namespace A066450.P8004435220524746358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060382 (n + 2) + Int.land (A002264 n) (A164143 n)

end

end A066450.P8004435220524746358

/-! ## A066450.P5314766107616578199

`gcd(A060382(n+2)*A164142(n), A060382(n+2))`
-/

namespace A066450.P5314766107616578199
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A060382 (n + 2) * A164142 n) (A060382 (n + 2))

end

end A066450.P5314766107616578199

/-! ## A066450.P17444108416399170060

`gcd(A000225(n)*A060382(n+2), A060382(n+2))`
-/

namespace A066450.P17444108416399170060
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000225 n * A060382 (n + 2)) (A060382 (n + 2))

end

end A066450.P17444108416399170060

/-! ## A066450.P1397137974983044633

`A060382(n+2)%A033673(n)`
-/

namespace A066450.P1397137974983044633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060382 (n + 2)) (A033673 n)

end

end A066450.P1397137974983044633

/-! ## A066450.P14066973050480852523

`A060382(n+2)%A006960(n)`
-/

namespace A066450.P14066973050480852523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060382 (n + 2)) (A006960 n)

end

end A066450.P14066973050480852523

/-! ## A066450.P12770546618859006736

`A060382(n+2)%A003539(n)`
-/

namespace A066450.P12770546618859006736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060382 (n + 2)) (A003539 n)

end

end A066450.P12770546618859006736

/-! ## A066450.P11982950775734856999

`A060396(A060378(2*n+5))+A060382(n+2)`
-/

namespace A066450.P11982950775734856999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060396 (A060378 (2 * n + 5)).toNat + A060382 (n + 2)

end

end A066450.P11982950775734856999

/-! ## A066450.P16631088185300796710

`gcd(and(1, A164142(2*n+3)), A060382(n+2))`
-/

namespace A066450.P16631088185300796710
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Int.land 1 (A164142 (2 * n + 3))) (A060382 (n + 2))

end

end A066450.P16631088185300796710

/-!
# A066451: a(n) is the number of integers k > 0 such that (n*k+1)/(k^2+1) is an integer.

The programs for A066451, there is no canonical definition to state claims against.
-/

/-! ## A066451.P10545918139045180758

`gcd(A144253(n+1), A193330(A066729(n+1)))`
-/

namespace A066451.P10545918139045180758
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A144253 (n + 1)) (A193330 (A066729 (n + 1)).toNat)

end

end A066451.P10545918139045180758

/-! ## A066451.P16256511265094014444

`gcd(A053347(n+1), A257089(n*(n+2)+2))`
-/

namespace A066451.P16256511265094014444
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A053347 (n + 1)) (A257089 (n * (n + 2) + 2))

end

end A066451.P16256511265094014444

/-! ## A066451.P12014461028375787008

`gcd(A001222((n+1)²+1), A042948(A097331(n)))`
-/

namespace A066451.P12014461028375787008
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001222 ((n + 1) ^ 2 + 1)) (A042948 (A097331 n).toNat)

end

end A066451.P12014461028375787008

/-! ## A066451.P2937531994884061776

`A306312(A077610(A228593(A222084(A077610(n+1)))))`
-/

namespace A066451.P2937531994884061776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306312 (A077610 (A228593 (A222084 (A077610 (n + 1)).toNat).toNat).toNat).toNat

end

end A066451.P2937531994884061776

/-! ## A066451.P4652304417153441323

`A355435(A080079(A062050(A372166(A372166(n+1)))))`
-/

namespace A066451.P4652304417153441323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355435 (A080079 (A062050 (A372166 (A372166 (n + 1)).toNat).toNat).toNat).toNat

end

end A066451.P4652304417153441323

/-!
# A066452: Anti-phi(n).

The programs for A066452, there is no canonical definition to state claims against.
-/

/-! ## A066452.P15608177361251621561

`A034968(A027907(n)*A037019(n+1))`
-/

namespace A066452.P15608177361251621561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034968 (A027907 n * A037019 (n + 1)).toNat

end

end A066452.P15608177361251621561

/-!
# A066453: Number of 3-dimensional polyominoes (or polycubes) with n cells and trivial rotational symmetry group.

The programs for A066453, there is no canonical definition to state claims against.
-/

/-! ## A066453.P12781960175871365168

`A165640(C(4*n, n)/(3*n+1))-A000009(n)`
-/

namespace A066453.P12781960175871365168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165640 (SequenceMachineLib.roundAway ((Nat.choose (4 * n) n : ℚ) / (3 * n + 1 : ℚ))).toNat - A000009 n

end

end A066453.P12781960175871365168

/-! ## A066453.P8765011814653944229

`A165640(A369082(2*n))-A000009(n)`
-/

namespace A066453.P8765011814653944229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165640 (A369082 (2 * n)).toNat - A000009 n

end

end A066453.P8765011814653944229

/-! ## A066453.P17185309238359712280

`A165640(A124753(3*n))-A000009(n)`
-/

namespace A066453.P17185309238359712280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165640 (A124753 (3 * n)).toNat - A000009 n

end

end A066453.P17185309238359712280

/-!
# A066455: a(n) = 6*binomial(n,4) + 5*binomial(n,2) - 4*n + 5.

The programs for A066455, the canonical program `A066455.P8479762657970922833` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066455 has offset 1).

The definition of A066455 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*C(n+1, 4)+5*C(n+1, 2)-4*(n+1)+5` (program `A066455.P8479762657970922833`, by `A066455.P8479762657970922833.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A066455.P5208303029007900268

`ogf((1-3x+8x^2-5x^3+5x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A066455.P5208303029007900268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 8, -5, 5] [1, -5, 10, -10, 5, -1] n

end

end A066455.P5208303029007900268

namespace A066455

/-- `ogf((1-3x+8x^2-5x^3+5x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P5208303029007900268.Spec : Prop :=
  ∀ n, P5208303029007900268.a n = A066455 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5208303029007900268.correct : P5208303029007900268.Spec := by
  sequence_tactic Tactics.generating_function [A066455] [A066455.P5208303029007900268.a, A066455.P8479762657970922833.a] [] {numerator := [1, -3, 8, -5, 5], denominator := [1, -5, 10, -10, 5, -1], expansion := "program", features := ["choose"]}

end A066455

/-! ## A066455.P8479762657970922833

`6*C(n+1, 4)+5*C(n+1, 2)-4*(n+1)+5`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066455

/-- `6*C(n+1, 4)+5*C(n+1, 2)-4*(n+1)+5` -/
def P8479762657970922833.Spec : Prop :=
  ∀ n, P8479762657970922833.a n = A066455 (n + 1)

theorem P8479762657970922833.correct : P8479762657970922833.Spec := by
  intro n
  simp only [A066455, Nat.add_sub_cancel]

end A066455

/-! ## A066455.P7477137333892948677

`(1+C(n, 2))²+n²`
-/

namespace A066455.P7477137333892948677
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + Nat.choose n 2) ^ 2 + n ^ 2

end

end A066455.P7477137333892948677

namespace A066455

/-- `(1+C(n, 2))²+n²` -/
def P7477137333892948677.Spec : Prop :=
  ∀ n, (P7477137333892948677.a n : ℤ) = A066455 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7477137333892948677.correct : P7477137333892948677.Spec := by
  sequence_tactic Tactics.unfold_references [A066455] [A066455.P7477137333892948677.a, A066455.P8479762657970922833.a] [] {features := ["choose"]}

end A066455

/-! ## A066455.P12076227640979350825

`∑[abs(1-n)]²+n²`
-/

namespace A066455.P12076227640979350825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + (n ^ 2 : ℤ)

end

end A066455.P12076227640979350825

namespace A066455

/-- `∑[abs(1-n)]²+n²` -/
def P12076227640979350825.Spec : Prop :=
  ∀ n, P12076227640979350825.a n = A066455 (n + 1)

end A066455

/-! ## A066455.P7232127929769408714

`∑[A061989(n+2)+gcd(n, A008458(n))]`
-/

namespace A066455.P7232127929769408714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061989 (n + 2) + (Int.gcd (n : ℤ) (A008458 n) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066455.P7232127929769408714

namespace A066455

/-- `∑[A061989(n+2)+gcd(n, A008458(n))]` -/
def P7232127929769408714.Spec : Prop :=
  ∀ n, P7232127929769408714.a n = A066455 (n + 1)

end A066455

/-! ## A066455.P4681622771330229044

`A066456(Δ[n²])`
-/

namespace A066455.P4681622771330229044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066456 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A066455.P4681622771330229044

namespace A066455

/-- `A066456(Δ[n²])` -/
def P4681622771330229044.Spec : Prop :=
  ∀ n, P4681622771330229044.a n = A066455 (n + 1)

end A066455

/-! ## A066455.P5002357356998259428

`record[A066456(n+1)^((n+1)%2)]`
-/

namespace A066455.P5002357356998259428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066456 (n + 1) ^ ((n + 1) % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066455.P5002357356998259428

namespace A066455

/-- `record[A066456(n+1)^((n+1)%2)]` -/
def P5002357356998259428.Spec : Prop :=
  ∀ n, P5002357356998259428.a n = A066455 (n + 1)

end A066455

/-! ## A066455.P13671413164963035376

`record[A066456(A014681(n)+1)]`
-/

namespace A066455.P13671413164963035376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066456 (A014681 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066455.P13671413164963035376

namespace A066455

/-- `record[A066456(A014681(n)+1)]` -/
def P13671413164963035376.Spec : Prop :=
  ∀ n, P13671413164963035376.a n = A066455 (n + 1)

end A066455

/-! ## A066455.P15488371130885104402

`record[A066456(A026741(n+1))]`
-/

namespace A066455.P15488371130885104402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066456 (A026741 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066455.P15488371130885104402

namespace A066455

/-- `record[A066456(A026741(n+1))]` -/
def P15488371130885104402.Spec : Prop :=
  ∀ n, P15488371130885104402.a n = A066455 (n + 1)

end A066455

/-! ## A066455.P13712052383498806736

`record[A066456(n+1)/A000034(n)]`
-/

namespace A066455.P13712052383498806736
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066456 (n + 1) : ℚ) / (A000034 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066455.P13712052383498806736

namespace A066455

/-- `record[A066456(n+1)/A000034(n)]` -/
def P13712052383498806736.Spec : Prop :=
  ∀ n, P13712052383498806736.a n = (A066455 (n + 1) : ℚ)

end A066455

/-! ## A066455.P7898626536267579595

`record[A066456(n+1)/A010684(n)]`
-/

namespace A066455.P7898626536267579595
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066456 (n + 1) : ℚ) / (A010684 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066455.P7898626536267579595

namespace A066455

/-- `record[A066456(n+1)/A010684(n)]` -/
def P7898626536267579595.Spec : Prop :=
  ∀ n, P7898626536267579595.a n = (A066455 (n + 1) : ℚ)

end A066455

/-! ## A066455.P14026386689177479218

`record[A066456(n+1)/A033999(n)]`
-/

namespace A066455.P14026386689177479218
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066456 (n + 1) : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066455.P14026386689177479218

namespace A066455

/-- `record[A066456(n+1)/A033999(n)]` -/
def P14026386689177479218.Spec : Prop :=
  ∀ n, P14026386689177479218.a n = (A066455 (n + 1) : ℚ)

end A066455

/-! ## A066455.P10869496609295737340

`record[A066456(n+1)/A053381(n)]`
-/

namespace A066455.P10869496609295737340
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066456 (n + 1) : ℚ) / (A053381 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066455.P10869496609295737340

namespace A066455

/-- `record[A066456(n+1)/A053381(n)]` -/
def P10869496609295737340.Spec : Prop :=
  ∀ n, P10869496609295737340.a n = (A066455 (n + 1) : ℚ)

end A066455

/-! ## A066455.P18118490335176850666

`record[A066456(n+1)/A001511(n+1)]`
-/

namespace A066455.P18118490335176850666
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066456 (n + 1) : ℚ) / (A001511 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066455.P18118490335176850666

namespace A066455

/-- `record[A066456(n+1)/A001511(n+1)]` -/
def P18118490335176850666.Spec : Prop :=
  ∀ n, P18118490335176850666.a n = (A066455 (n + 1) : ℚ)

end A066455

/-! ## A066455.P17467913666254865069

`record[A066456(n+2)/A278538(n+1)]`
-/

namespace A066455.P17467913666254865069
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066456 (n + 2) : ℚ) / (A278538 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066455.P17467913666254865069

namespace A066455

/-- `record[A066456(n+2)/A278538(n+1)]` -/
def P17467913666254865069.Spec : Prop :=
  ∀ n, P17467913666254865069.a n = (A066455 (n + 1) : ℚ)

end A066455

/-! ## A066455.P8036206408790234287

`record[gcd(A007814(n+1), A066456(n+1))]`
-/

namespace A066455.P8036206408790234287
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007814 (n + 1)) (A066456 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066455.P8036206408790234287

namespace A066455

/-- `record[gcd(A007814(n+1), A066456(n+1))]` -/
def P8036206408790234287.Spec : Prop :=
  ∀ n, (P8036206408790234287.a n : ℤ) = A066455 (n + 1)

end A066455

/-!
# A066456: Upper bound on number of regular triangulations of cyclic polytope C(n, n-4).

The programs for A066456, the canonical program `A066456.P13271786117313565376` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066456 has offset 1).

The definition of A066456 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A066456.P13271786117313565376

`ogf((1-x-2x^2+4x^3+2x^4-4x^5+x^6+2x^7)/(1-2x-2x^2+6x^3-6x^5+2x^6+2x^7-x^8))`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066456

/-- `ogf((1-x-2x^2+4x^3+2x^4-4x^5+x^6+2x^7)/(1-2x-2x^2+6x^3-6x^5+2x^6+2x^7-x^8))` -/
def P13271786117313565376.Spec : Prop :=
  ∀ n, P13271786117313565376.a n = A066456 (n + 1)

theorem P13271786117313565376.correct : P13271786117313565376.Spec := by
  intro n
  simp only [A066456, Nat.add_sub_cancel]

end A066456

/-! ## A066456.P652400186508695752

`1/2*floor(n/2)*floor((n-1)/2)*floor((n-2)/2)+a(n-1)+n-1` with `a(0)=1`
-/

namespace A066456.P652400186508695752
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (1 : ℚ) / 2 * (⌊(n : ℚ) / 2⌋ : ℚ) * (⌊((n : ℤ) - 1 : ℚ) / 2⌋ : ℚ) * (⌊((n : ℤ) - 2 : ℚ) / 2⌋ : ℚ) + (a (n - 1) + ((n : ℤ) - 1 : ℚ))

end

end A066456.P652400186508695752

namespace A066456

/-- `1/2*floor(n/2)*floor((n-1)/2)*floor((n-2)/2)+a(n-1)+n-1` -/
def P652400186508695752.Spec : Prop :=
  ∀ n, P652400186508695752.a n = (A066456 (n + 1) : ℚ)

end A066456

/-! ## A066456.P3390771521476843617

`∑[n]+1+∑[A028724(n)]-n`
-/

namespace A066456.P3390771521476843617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028724 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ) + (∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ))

end

end A066456.P3390771521476843617

namespace A066456

/-- `∑[n]+1+∑[A028724(n)]-n` -/
def P3390771521476843617.Spec : Prop :=
  ∀ n, P3390771521476843617.a n = A066456 (n + 1)

end A066456

/-! ## A066456.P8503935270320772123

`A152947(n+1)+A000241(n+1)`
-/

namespace A066456.P8503935270320772123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152947 (n + 1) + A000241 (n + 1)

end

end A066456.P8503935270320772123

namespace A066456

/-- `A152947(n+1)+A000241(n+1)` -/
def P8503935270320772123.Spec : Prop :=
  ∀ n, P8503935270320772123.a n = A066456 (n + 1)

end A066456

/-! ## A066456.P7588171597714701360

`A359536(A085583(n+1))`
-/

namespace A066456.P7588171597714701360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359536 (A085583 (n + 1)).toNat

end

end A066456.P7588171597714701360

namespace A066456

/-- `A359536(A085583(n+1))` -/
def P7588171597714701360.Spec : Prop :=
  ∀ n, P7588171597714701360.a n = A066456 (n + 1)

end A066456

/-!
# A066459: Product of factorials of the digits of n.

The programs for A066459, the canonical program `A066459.P9552131526569894282` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066459 has offset 0).

The definition of A066459 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A066459.P9552131526569894282

`∏{digits}[n, #!]`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066459

/-- `∏{digits}[n, #!]` -/
def P9552131526569894282.Spec : Prop :=
  ∀ n, (P9552131526569894282.a n : ℤ) = A066459 n

theorem P9552131526569894282.correct : P9552131526569894282.Spec := by
  intro n
  simp only [A066459]

end A066459

/-! ## A066459.P9488615719237513436

`exp(∑{digits}[n, log(#!)])`
-/

namespace A066459.P9488615719237513436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Real.log (Nat.factorial x : ℝ)).sum

end

end A066459.P9488615719237513436

namespace A066459

/-- `exp(∑{digits}[n, log(#!)])` -/
def P9488615719237513436.Spec : Prop :=
  ∀ n, P9488615719237513436.a n = (A066459 n : ℝ)

end A066459

/-! ## A066459.P3349556958537101465

`∏{digits}[n, A000142(#)]`
-/

namespace A066459.P3349556958537101465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A000142 x).prod

end

end A066459.P3349556958537101465

namespace A066459

/-- `∏{digits}[n, A000142(#)]` -/
def P3349556958537101465.Spec : Prop :=
  ∀ n, P3349556958537101465.a n = A066459 n

end A066459

/-! ## A066459.P11006135123481800070

`∏{digits}[n, A033647(#)]`
-/

namespace A066459.P11006135123481800070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A033647 x).prod

end

end A066459.P11006135123481800070

namespace A066459

/-- `∏{digits}[n, A033647(#)]` -/
def P11006135123481800070.Spec : Prop :=
  ∀ n, P11006135123481800070.a n = A066459 n

end A066459

/-! ## A066459.P13306004628579124204

`∏{digits}[n, A061602(#)]`
-/

namespace A066459.P13306004628579124204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A061602 x).prod

end

end A066459.P13306004628579124204

namespace A066459

/-- `∏{digits}[n, A061602(#)]` -/
def P13306004628579124204.Spec : Prop :=
  ∀ n, P13306004628579124204.a n = A066459 n

end A066459

/-! ## A066459.P16806633779469831914

`∏{digits}[n, A062919(#)]`
-/

namespace A066459.P16806633779469831914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A062919 x).prod

end

end A066459.P16806633779469831914

namespace A066459

/-- `∏{digits}[n, A062919(#)]` -/
def P16806633779469831914.Spec : Prop :=
  ∀ n, P16806633779469831914.a n = A066459 n

end A066459

/-! ## A066459.P2529063041780018853

`∏{digits}[n, A072133(#)]`
-/

namespace A066459.P2529063041780018853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A072133 x).prod

end

end A066459.P2529063041780018853

namespace A066459

/-- `∏{digits}[n, A072133(#)]` -/
def P2529063041780018853.Spec : Prop :=
  ∀ n, P2529063041780018853.a n = A066459 n

end A066459

/-! ## A066459.P1048836189201679064

`∏{digits}[n, A154657(#)]`
-/

namespace A066459.P1048836189201679064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A154657 x).prod

end

end A066459.P1048836189201679064

namespace A066459

/-- `∏{digits}[n, A154657(#)]` -/
def P1048836189201679064.Spec : Prop :=
  ∀ n, P1048836189201679064.a n = A066459 n

end A066459

/-! ## A066459.P2857636792929206684

`∏{digits}[n, A154658(#)]`
-/

namespace A066459.P2857636792929206684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A154658 x).prod

end

end A066459.P2857636792929206684

namespace A066459

/-- `∏{digits}[n, A154658(#)]` -/
def P2857636792929206684.Spec : Prop :=
  ∀ n, P2857636792929206684.a n = A066459 n

end A066459

/-! ## A066459.P7778591287667698857

`∏{digits}[n, A154659(#)]`
-/

namespace A066459.P7778591287667698857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A154659 x).prod

end

end A066459.P7778591287667698857

namespace A066459

/-- `∏{digits}[n, A154659(#)]` -/
def P7778591287667698857.Spec : Prop :=
  ∀ n, P7778591287667698857.a n = A066459 n

end A066459

/-! ## A066459.P15862591121005910560

`∏{digits}[n, A173849(#)]`
-/

namespace A066459.P15862591121005910560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A173849 x).prod

end

end A066459.P15862591121005910560

namespace A066459

/-- `∏{digits}[n, A173849(#)]` -/
def P15862591121005910560.Spec : Prop :=
  ∀ n, P15862591121005910560.a n = A066459 n

end A066459

/-! ## A066459.P14607620825927492305

`∏{digits}[n, A173850(#)]`
-/

namespace A066459.P14607620825927492305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A173850 x).prod

end

end A066459.P14607620825927492305

namespace A066459

/-- `∏{digits}[n, A173850(#)]` -/
def P14607620825927492305.Spec : Prop :=
  ∀ n, P14607620825927492305.a n = A066459 n

end A066459

/-! ## A066459.P4600924397022238014

`∏{digits}[n, A177280(#)]`
-/

namespace A066459.P4600924397022238014
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A177280 x).prod

end

end A066459.P4600924397022238014

namespace A066459

/-- `∏{digits}[n, A177280(#)]` -/
def P4600924397022238014.Spec : Prop :=
  ∀ n, P4600924397022238014.a n = A066459 n

end A066459

/-! ## A066459.P12405997543741694366

`∏{digits}[n, A177281(#)]`
-/

namespace A066459.P12405997543741694366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A177281 x).prod

end

end A066459.P12405997543741694366

namespace A066459

/-- `∏{digits}[n, A177281(#)]` -/
def P12405997543741694366.Spec : Prop :=
  ∀ n, P12405997543741694366.a n = A066459 n

end A066459

/-! ## A066459.P10069103323141215984

`∏{digits}[n, A182287(#)]`
-/

namespace A066459.P10069103323141215984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A182287 x).prod

end

end A066459.P10069103323141215984

namespace A066459

/-- `∏{digits}[n, A182287(#)]` -/
def P10069103323141215984.Spec : Prop :=
  ∀ n, P10069103323141215984.a n = A066459 n

end A066459

/-! ## A066459.P3942083930599175618

`∏{digits}[n, A230232(#)]`
-/

namespace A066459.P3942083930599175618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A230232 x).prod

end

end A066459.P3942083930599175618

namespace A066459

/-- `∏{digits}[n, A230232(#)]` -/
def P3942083930599175618.Spec : Prop :=
  ∀ n, P3942083930599175618.a n = A066459 n

end A066459

/-! ## A066459.P5070720671044264036

`∏{digits}[n, A230233(#)]`
-/

namespace A066459.P5070720671044264036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A230233 x).prod

end

end A066459.P5070720671044264036

namespace A066459

/-- `∏{digits}[n, A230233(#)]` -/
def P5070720671044264036.Spec : Prop :=
  ∀ n, P5070720671044264036.a n = A066459 n

end A066459

/-! ## A066459.P10012828423922943768

`∏{digits}[n, A232985(#)]`
-/

namespace A066459.P10012828423922943768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A232985 x).prod

end

end A066459.P10012828423922943768

namespace A066459

/-- `∏{digits}[n, A232985(#)]` -/
def P10012828423922943768.Spec : Prop :=
  ∀ n, P10012828423922943768.a n = A066459 n

end A066459

/-! ## A066459.P9453782991747580646

`∏{digits}[n, A254523(#)]`
-/

namespace A066459.P9453782991747580646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A254523 x).prod

end

end A066459.P9453782991747580646

namespace A066459

/-- `∏{digits}[n, A254523(#)]` -/
def P9453782991747580646.Spec : Prop :=
  ∀ n, P9453782991747580646.a n = A066459 n

end A066459

/-!
# A066463: Numbers k such that phi(sigma(phi(k))) = phi(k).

The programs for A066463, the canonical program `A066463.P11838001426021441979` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066463 has offset 1).

The definition of A066463 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 224 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A066463.P11838001426021441979

`eq[0, A295301(A000010(n+1))]+1`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A066463

/-- `eq[0, A295301(A000010(n+1))]+1` -/
def P11838001426021441979.Spec : Prop :=
  ∀ n, (P11838001426021441979.a n : ℤ) = A066463 (n + 1)

theorem P11838001426021441979.correct : P11838001426021441979.Spec := by
  intro n
  simp only [A066463, Nat.add_sub_cancel]

end A066463

/-! ## A066463.P8878250074873756651

`eq[A000010(n+1), A163370(n+1)]+1`
-/

namespace A066463.P8878250074873756651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163370 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A066463.P8878250074873756651

namespace A066463

/-- `eq[A000010(n+1), A163370(n+1)]+1` -/
def P8878250074873756651.Spec : Prop :=
  ∀ n, (P8878250074873756651.a n : ℤ) = A066463 (n + 1)

end A066463

/-! ## A066463.P13674562492005703663

`eq[A054977(n), A096859(A225530(n))]`
-/

namespace A066463.P13674562492005703663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096859 (A225530 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A066463.P13674562492005703663

namespace A066463

/-- `eq[A054977(n), A096859(A225530(n))]` -/
def P13674562492005703663.Spec : Prop :=
  ∀ n, (P13674562492005703663.a n : ℤ) = A066463 (n + 1)

end A066463

/-! ## A066463.P12028292884679023799

`eq[A057427(n), A096859(A225530(n))]`
-/

namespace A066463.P12028292884679023799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096859 (A225530 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A066463.P12028292884679023799

namespace A066463

/-- `eq[A057427(n), A096859(A225530(n))]` -/
def P12028292884679023799.Spec : Prop :=
  ∀ n, (P12028292884679023799.a n : ℤ) = A066463 (n + 1)

end A066463

/-! ## A066463.P1906198372562685241

`eq[A096859(A225530(n)), A208645(2*n)]`
-/

namespace A066463.P1906198372562685241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096859 (A225530 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208645 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A066463.P1906198372562685241

namespace A066463

/-- `eq[A096859(A225530(n)), A208645(2*n)]` -/
def P1906198372562685241.Spec : Prop :=
  ∀ n, (P1906198372562685241.a n : ℤ) = A066463 (n + 1)

end A066463

/-!
# A066464: Least number k such that k has n anti-divisors.

The programs for A066464, there is no canonical definition to state claims against.
-/

/-! ## A066464.P7215288643876063721

`fo[A066272(n+1)]+1`
-/

namespace A066464.P7215288643876063721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A066464.P7215288643876063721

/-! ## A066464.P3638416351596559208

`fo[A066241(n+1)-1]+1`
-/

namespace A066464.P3638416351596559208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066241 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A066464.P3638416351596559208

/-!
# A066465: Numbers k such that sigma(phi(sigma(k))) = phi(k).

The programs for A066465, there is no canonical definition to state claims against.
-/

/-! ## A066465.P13318478713029614878

`eq[A000010(n+1), A163372(n+1)]+1`
-/

namespace A066465.P13318478713029614878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163372 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A066465.P13318478713029614878

/-! ## A066465.P9047027541789381836

`A004482(eq[A000010(n+1), A163372(n+1)])`
-/

namespace A066465.P9047027541789381836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163372 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004482 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A066465.P9047027541789381836

/-! ## A066465.P2301443302186401337

`eq[A000203(A062401(n+1)), A000010(n+1)]+1`
-/

namespace A066465.P2301443302186401337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A062401 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A066465.P2301443302186401337

/-! ## A066465.P7431417346111424699

`eq[A062401(n+1), A291503(n+1)]+1`
-/

namespace A066465.P7431417346111424699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291503 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A066465.P7431417346111424699

/-!
# A066466: Numbers having just one anti-divisor.

The programs for A066466, there is no canonical definition to state claims against.
-/

/-! ## A066466.P18319148507039201189

`A242028(A071899(n))`
-/

namespace A066466.P18319148507039201189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242028 (A071899 n).toNat

end

end A066466.P18319148507039201189

/-!
# A066467: Numbers having just two anti-divisors.

The programs for A066467, there is no canonical definition to state claims against.
-/

/-! ## A066467.P16213393580889263081

`eq[2, A066272(A028310(n))]`
-/

namespace A066467.P16213393580889263081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066467.P16213393580889263081

/-! ## A066467.P8708391003976472026

`A020725(eq[2, A066272(n+1)])`
-/

namespace A066467.P8708391003976472026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066467.P8708391003976472026

/-! ## A066467.P18349376055606095696

`eq[2, A066272(A233583(n+1))]`
-/

namespace A066467.P18349376055606095696
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066467.P18349376055606095696

/-!
# A066468: Numbers having just three anti-divisors.

The programs for A066468, the canonical program `A066468.P2666078623981099802` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066468 has offset 1).

The definition of A066468 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 251 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A066468.P2666078623981099802

`eq[3, A066272(n+1)]+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A066468

/-- `eq[3, A066272(n+1)]+1` -/
def P2666078623981099802.Spec : Prop :=
  ∀ n, (P2666078623981099802.a n : ℤ) = A066468 (n + 1)

theorem P2666078623981099802.correct : P2666078623981099802.Spec := by
  intro n
  simp only [A066468, Nat.add_sub_cancel]

end A066468

/-! ## A066468.P14126573896754208671

`eq[3, A066272(A028310(n))]`
-/

namespace A066468.P14126573896754208671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066468.P14126573896754208671

namespace A066468

/-- `eq[3, A066272(A028310(n))]` -/
def P14126573896754208671.Spec : Prop :=
  ∀ n, (P14126573896754208671.a n : ℤ) = A066468 (n + 1)

end A066468

/-! ## A066468.P15094685385578929457

`A020725(eq[3, A066272(n+1)])`
-/

namespace A066468.P15094685385578929457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066468.P15094685385578929457

namespace A066468

/-- `A020725(eq[3, A066272(n+1)])` -/
def P15094685385578929457.Spec : Prop :=
  ∀ n, P15094685385578929457.a n = A066468 (n + 1)

end A066468

/-! ## A066468.P12041723978908331290

`A153152(eq[3, A066272(n+1)])`
-/

namespace A066468.P12041723978908331290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066468.P12041723978908331290

namespace A066468

/-- `A153152(eq[3, A066272(n+1)])` -/
def P12041723978908331290.Spec : Prop :=
  ∀ n, P12041723978908331290.a n = A066468 (n + 1)

end A066468

/-! ## A066468.P13666928404371791965

`eq[3, A066272(A000007(n)+n)]`
-/

namespace A066468.P13666928404371791965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066468.P13666928404371791965

namespace A066468

/-- `eq[3, A066272(A000007(n)+n)]` -/
def P13666928404371791965.Spec : Prop :=
  ∀ n, (P13666928404371791965.a n : ℤ) = A066468 (n + 1)

end A066468

/-! ## A066468.P7703218596625365520

`eq[3, A066272(A123108(2*n))]`
-/

namespace A066468.P7703218596625365520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066468.P7703218596625365520

namespace A066468

/-- `eq[3, A066272(A123108(2*n))]` -/
def P7703218596625365520.Spec : Prop :=
  ∀ n, (P7703218596625365520.a n : ℤ) = A066468 (n + 1)

end A066468

/-! ## A066468.P2850536914726922458

`eq[3, A066272(A233583(n+1))]`
-/

namespace A066468.P2850536914726922458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066468.P2850536914726922458

namespace A066468

/-- `eq[3, A066272(A233583(n+1))]` -/
def P2850536914726922458.Spec : Prop :=
  ∀ n, (P2850536914726922458.a n : ℤ) = A066468 (n + 1)

end A066468

/-!
# A066469: Numbers having exactly four anti-divisors.

The programs for A066469, there is no canonical definition to state claims against.
-/

/-! ## A066469.P16595775564467461788

`eq[4, A066272(n+1)]+1`
-/

namespace A066469.P16595775564467461788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066469.P16595775564467461788

/-! ## A066469.P3220519629160791518

`eq[4, A066272(A028310(n))]`
-/

namespace A066469.P3220519629160791518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066469.P3220519629160791518

/-! ## A066469.P8078176454235565906

`A020725(eq[4, A066272(n+1)])`
-/

namespace A066469.P8078176454235565906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066469.P8078176454235565906

/-! ## A066469.P13275715199514316128

`A326178(eq[4, A066272(n+1)])`
-/

namespace A066469.P13275715199514316128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066469.P13275715199514316128

/-! ## A066469.P16379583574724054790

`eq[4, A066272(A000038(n)+n)]`
-/

namespace A066469.P16379583574724054790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066469.P16379583574724054790

/-!
# A066470: Numbers having exactly five anti-divisors.

The programs for A066470, the canonical program `A066470.P877558584139047952` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066470 has offset 1).

The definition of A066470 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 935 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A066470.P877558584139047952

`eq[5, A066272(n+1)]+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A066470

/-- `eq[5, A066272(n+1)]+1` -/
def P877558584139047952.Spec : Prop :=
  ∀ n, (P877558584139047952.a n : ℤ) = A066470 (n + 1)

theorem P877558584139047952.correct : P877558584139047952.Spec := by
  intro n
  simp only [A066470, Nat.add_sub_cancel]

end A066470

/-! ## A066470.P1220645966692958431

`eq[5, A066272(A028310(n))]`
-/

namespace A066470.P1220645966692958431
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066470.P1220645966692958431

namespace A066470

/-- `eq[5, A066272(A028310(n))]` -/
def P1220645966692958431.Spec : Prop :=
  ∀ n, (P1220645966692958431.a n : ℤ) = A066470 (n + 1)

end A066470

/-! ## A066470.P1804882097563548065

`A020725(eq[5, A066272(n+1)])`
-/

namespace A066470.P1804882097563548065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066470.P1804882097563548065

namespace A066470

/-- `A020725(eq[5, A066272(n+1)])` -/
def P1804882097563548065.Spec : Prop :=
  ∀ n, P1804882097563548065.a n = A066470 (n + 1)

end A066470

/-! ## A066470.P5688879649106693046

`A065475(eq[5, A066272(n+1)])`
-/

namespace A066470.P5688879649106693046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066470.P5688879649106693046

namespace A066470

/-- `A065475(eq[5, A066272(n+1)])` -/
def P5688879649106693046.Spec : Prop :=
  ∀ n, P5688879649106693046.a n = A066470 (n + 1)

end A066470

/-! ## A066470.P8065192028131105781

`A114637(eq[5, A066272(n+1)])`
-/

namespace A066470.P8065192028131105781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114637 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066470.P8065192028131105781

namespace A066470

/-- `A114637(eq[5, A066272(n+1)])` -/
def P8065192028131105781.Spec : Prop :=
  ∀ n, P8065192028131105781.a n = A066470 (n + 1)

end A066470

/-! ## A066470.P7980042921074639443

`A153152(eq[5, A066272(n+1)])`
-/

namespace A066470.P7980042921074639443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066470.P7980042921074639443

namespace A066470

/-- `A153152(eq[5, A066272(n+1)])` -/
def P7980042921074639443.Spec : Prop :=
  ∀ n, P7980042921074639443.a n = A066470 (n + 1)

end A066470

/-! ## A066470.P3021350027389875702

`eq[5, A066272(A000007(n)+n)]`
-/

namespace A066470.P3021350027389875702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066470.P3021350027389875702

namespace A066470

/-- `eq[5, A066272(A000007(n)+n)]` -/
def P3021350027389875702.Spec : Prop :=
  ∀ n, (P3021350027389875702.a n : ℤ) = A066470 (n + 1)

end A066470

/-! ## A066470.P2402070828445203045

`eq[5, A066272(A000038(n)+n)]`
-/

namespace A066470.P2402070828445203045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066470.P2402070828445203045

namespace A066470

/-- `eq[5, A066272(A000038(n)+n)]` -/
def P2402070828445203045.Spec : Prop :=
  ∀ n, (P2402070828445203045.a n : ℤ) = A066470 (n + 1)

end A066470

/-! ## A066470.P12530541752725364037

`eq[5, A066272(A065033(2*n))]`
-/

namespace A066470.P12530541752725364037
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066470.P12530541752725364037

namespace A066470

/-- `eq[5, A066272(A065033(2*n))]` -/
def P12530541752725364037.Spec : Prop :=
  ∀ n, (P12530541752725364037.a n : ℤ) = A066470 (n + 1)

end A066470

/-! ## A066470.P17951020644531602204

`eq[5, A066272(A123108(2*n))]`
-/

namespace A066470.P17951020644531602204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066470.P17951020644531602204

namespace A066470

/-- `eq[5, A066272(A123108(2*n))]` -/
def P17951020644531602204.Spec : Prop :=
  ∀ n, (P17951020644531602204.a n : ℤ) = A066470 (n + 1)

end A066470

/-!
# A066471: Numbers k such that sigma(phi(sigma(k))) = sigma(k).

The programs for A066471, there is no canonical definition to state claims against.
-/

/-! ## A066471.P16621769360749369391

`record[A052126(Δ[A260022(n)])]`
-/

namespace A066471.P16621769360749369391
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260022 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066471.P16621769360749369391

/-! ## A066471.P17040080071250671809

`A001229(n+1)%A358848(A333169(2*n+1))`
-/

namespace A066471.P17040080071250671809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001229 (n + 1)) (A358848 (A333169 (2 * n + 1)).toNat)

end

end A066471.P17040080071250671809

/-!
# A066472: Numbers having exactly six anti-divisors.

The programs for A066472, there is no canonical definition to state claims against.
-/

/-! ## A066472.P6061542397575877236

`eq[6, A066272(n+1)]+1`
-/

namespace A066472.P6061542397575877236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066472.P6061542397575877236

/-! ## A066472.P9591259957337945734

`eq[6, A066272(A028310(n))]`
-/

namespace A066472.P9591259957337945734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066472.P9591259957337945734

/-! ## A066472.P8672227415199616252

`A020725(eq[6, A066272(n+1)])`
-/

namespace A066472.P8672227415199616252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066472.P8672227415199616252

/-! ## A066472.P17401552643911604148

`A326178(eq[6, A066272(n+1)])`
-/

namespace A066472.P17401552643911604148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066472.P17401552643911604148

/-! ## A066472.P16704079874049899291

`eq[6, A066272(A000038(n)+n)]`
-/

namespace A066472.P16704079874049899291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066472.P16704079874049899291

/-!
# A066473: Numbers having exactly seven anti-divisors.

The programs for A066473, the canonical program `A066473.P7065637607178340861` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066473 has offset 1).

The definition of A066473 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1317 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A066473.P7065637607178340861

`eq[7, A066272(1+n)]+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A066473

/-- `eq[7, A066272(1+n)]+1` -/
def P7065637607178340861.Spec : Prop :=
  ∀ n, (P7065637607178340861.a n : ℤ) = A066473 (n + 1)

theorem P7065637607178340861.correct : P7065637607178340861.Spec := by
  intro n
  simp only [A066473, Nat.add_sub_cancel]

end A066473

/-! ## A066473.P1186579432710949011

`eq[8, A066241(n+1)]+1`
-/

namespace A066473.P1186579432710949011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066241 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066473.P1186579432710949011

namespace A066473

/-- `eq[8, A066241(n+1)]+1` -/
def P1186579432710949011.Spec : Prop :=
  ∀ n, (P1186579432710949011.a n : ℤ) = A066473 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P1186579432710949011.correct : P1186579432710949011.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A066473] [A066473.P1186579432710949011.f1, A066473.P1186579432710949011.f2, A066473.P1186579432710949011.a, A066473.P7065637607178340861.f1, A066473.P7065637607178340861.f2, A066473.P7065637607178340861.a] [A066241, A066241.P5330669192735100097.a, A066272, A066272.P13053442616354185688.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A307118, A307118.P15017918123568074962.a, A051731, A051731.P11318043630102858095.a, A092405, A092405.P13454232516479669845.a, A000005, A000005.P16091521709108585461.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A066473

/-! ## A066473.P17013273466269847177

`eq[8, A066241(abs(C(3, n²)-n))]`
-/

namespace A066473.P17013273466269847177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066241 |(Nat.choose 3 (n ^ 2) : ℤ) - (n : ℤ)|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066473.P17013273466269847177

namespace A066473

/-- `eq[8, A066241(abs(C(3, n²)-n))]` -/
def P17013273466269847177.Spec : Prop :=
  ∀ n, (P17013273466269847177.a n : ℤ) = A066473 (n + 1)

end A066473

/-! ## A066473.P1069711433840680162

`eq[7, A066272(n*ceil(1/a(n-2)))]` with `a(0)=1, a(1)=8, a(2)=58`
-/

namespace A066473.P1069711433840680162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 8, 58] fun n f2 =>
  A066272 ((n : ℤ) * ⌈1 / (f2 (n - 2) : ℚ)⌉).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066473.P1069711433840680162

namespace A066473

/-- `eq[7, A066272(n*ceil(1/a(n-2)))]` -/
def P1069711433840680162.Spec : Prop :=
  ∀ n, (P1069711433840680162.a n : ℤ) = A066473 (n + 1)

end A066473

/-! ## A066473.P13266766153692988128

`eq[7, A066272(A028310(n))]`
-/

namespace A066473.P13266766153692988128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066473.P13266766153692988128

namespace A066473

/-- `eq[7, A066272(A028310(n))]` -/
def P13266766153692988128.Spec : Prop :=
  ∀ n, (P13266766153692988128.a n : ℤ) = A066473 (n + 1)

end A066473

/-! ## A066473.P725181187734829717

`A020725(eq[7, A066272(n+1)])`
-/

namespace A066473.P725181187734829717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066473.P725181187734829717

namespace A066473

/-- `A020725(eq[7, A066272(n+1)])` -/
def P725181187734829717.Spec : Prop :=
  ∀ n, P725181187734829717.a n = A066473 (n + 1)

end A066473

/-! ## A066473.P7070998160537067770

`eq[7, A066272(A000007(n)+n)]`
-/

namespace A066473.P7070998160537067770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066473.P7070998160537067770

namespace A066473

/-- `eq[7, A066272(A000007(n)+n)]` -/
def P7070998160537067770.Spec : Prop :=
  ∀ n, (P7070998160537067770.a n : ℤ) = A066473 (n + 1)

end A066473

/-! ## A066473.P3960147423860335480

`eq[7, A066272(A000038(n)+n)]`
-/

namespace A066473.P3960147423860335480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066473.P3960147423860335480

namespace A066473

/-- `eq[7, A066272(A000038(n)+n)]` -/
def P3960147423860335480.Spec : Prop :=
  ∀ n, (P3960147423860335480.a n : ℤ) = A066473 (n + 1)

end A066473

/-! ## A066473.P9135365375283677218

`eq[7, A066272(A060000(n+1))]`
-/

namespace A066473.P9135365375283677218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A060000 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066473.P9135365375283677218

namespace A066473

/-- `eq[7, A066272(A060000(n+1))]` -/
def P9135365375283677218.Spec : Prop :=
  ∀ n, (P9135365375283677218.a n : ℤ) = A066473 (n + 1)

end A066473

/-! ## A066473.P17650574749572759288

`eq[7, A066272(A065033(2*n))]`
-/

namespace A066473.P17650574749572759288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066473.P17650574749572759288

namespace A066473

/-- `eq[7, A066272(A065033(2*n))]` -/
def P17650574749572759288.Spec : Prop :=
  ∀ n, (P17650574749572759288.a n : ℤ) = A066473 (n + 1)

end A066473

/-! ## A066473.P10042708172042599104

`eq[7, A066272(A123108(2*n))]`
-/

namespace A066473.P10042708172042599104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066473.P10042708172042599104

namespace A066473

/-- `eq[7, A066272(A123108(2*n))]` -/
def P10042708172042599104.Spec : Prop :=
  ∀ n, (P10042708172042599104.a n : ℤ) = A066473 (n + 1)

end A066473

/-!
# A066474: Numbers having exactly eight anti-divisors.

The programs for A066474, there is no canonical definition to state claims against.
-/

/-! ## A066474.P12794338040082367681

`eq[8, A066272(n+1)]+1`
-/

namespace A066474.P12794338040082367681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066474.P12794338040082367681

/-! ## A066474.P9323661147896777820

`eq[8, A066272(A028310(n))]`
-/

namespace A066474.P9323661147896777820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066474.P9323661147896777820

/-! ## A066474.P12975394859860097336

`A326178(eq[8, A066272(n+1)])`
-/

namespace A066474.P12975394859860097336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066474.P12975394859860097336

/-! ## A066474.P15512186988107471148

`eq[8, A066272(A000038(n)+n)]`
-/

namespace A066474.P15512186988107471148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066474.P15512186988107471148

/-! ## A066474.P6072968011837258336

`eq[8, A066272(A060000(n+1))]`
-/

namespace A066474.P6072968011837258336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A060000 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066474.P6072968011837258336

/-!
# A066475: Numbers having exactly nine anti-divisors.

The programs for A066475, the canonical program `A066475.P2243850490163117991` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066475 has offset 1).

The definition of A066475 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1773 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A066475.P2243850490163117991

`eq[9, A066272(n+1)]+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A066475

/-- `eq[9, A066272(n+1)]+1` -/
def P2243850490163117991.Spec : Prop :=
  ∀ n, (P2243850490163117991.a n : ℤ) = A066475 (n + 1)

theorem P2243850490163117991.correct : P2243850490163117991.Spec := by
  intro n
  simp only [A066475, Nat.add_sub_cancel]

end A066475

/-! ## A066475.P5337227296100407519

`eq[9, A066272(A028310(n))]`
-/

namespace A066475.P5337227296100407519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066475.P5337227296100407519

namespace A066475

/-- `eq[9, A066272(A028310(n))]` -/
def P5337227296100407519.Spec : Prop :=
  ∀ n, (P5337227296100407519.a n : ℤ) = A066475 (n + 1)

end A066475

/-! ## A066475.P11769070359333206918

`A020725(eq[9, A066272(n+1)])`
-/

namespace A066475.P11769070359333206918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066475.P11769070359333206918

namespace A066475

/-- `A020725(eq[9, A066272(n+1)])` -/
def P11769070359333206918.Spec : Prop :=
  ∀ n, P11769070359333206918.a n = A066475 (n + 1)

end A066475

/-! ## A066475.P9785867835514987134

`A153152(eq[9, A066272(n+1)])`
-/

namespace A066475.P9785867835514987134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066475.P9785867835514987134

namespace A066475

/-- `A153152(eq[9, A066272(n+1)])` -/
def P9785867835514987134.Spec : Prop :=
  ∀ n, P9785867835514987134.a n = A066475 (n + 1)

end A066475

/-! ## A066475.P14193352895277922110

`eq[9, A066272(A123108(2*n))]`
-/

namespace A066475.P14193352895277922110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066475.P14193352895277922110

namespace A066475

/-- `eq[9, A066272(A123108(2*n))]` -/
def P14193352895277922110.Spec : Prop :=
  ∀ n, (P14193352895277922110.a n : ℤ) = A066475 (n + 1)

end A066475

/-! ## A066475.P13656285967470890968

`eq[9, A066272(A233583(n+1))]`
-/

namespace A066475.P13656285967470890968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066475.P13656285967470890968

namespace A066475

/-- `eq[9, A066272(A233583(n+1))]` -/
def P13656285967470890968.Spec : Prop :=
  ∀ n, (P13656285967470890968.a n : ℤ) = A066475 (n + 1)

end A066475

/-!
# A066476: Numbers having exactly ten anti-divisors.

The programs for A066476, there is no canonical definition to state claims against.
-/

/-! ## A066476.P12906432050735299722

`eq[10, A066272(n+1)]+1`
-/

namespace A066476.P12906432050735299722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066476.P12906432050735299722

/-! ## A066476.P14041842780119102891

`eq[10, A066272(A028310(n))]`
-/

namespace A066476.P14041842780119102891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066476.P14041842780119102891

/-! ## A066476.P11344327810083244007

`A020725(eq[10, A066272(n+1)])`
-/

namespace A066476.P11344327810083244007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066476.P11344327810083244007

/-! ## A066476.P12565240370927688217

`A326178(eq[10, A066272(n+1)])`
-/

namespace A066476.P12565240370927688217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066476.P12565240370927688217

/-! ## A066476.P2319890239227945551

`eq[10, A066272(A000038(n)+n)]`
-/

namespace A066476.P2319890239227945551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066476.P2319890239227945551

/-!
# A066477: Numbers having exactly eleven anti-divisors.

The programs for A066477, the canonical program `A066477.P4742554683500655234` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066477 has offset 1).

The definition of A066477 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1586 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A066477.P4742554683500655234

`eq[11, A066272(n+1)]+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A066477

/-- `eq[11, A066272(n+1)]+1` -/
def P4742554683500655234.Spec : Prop :=
  ∀ n, (P4742554683500655234.a n : ℤ) = A066477 (n + 1)

theorem P4742554683500655234.correct : P4742554683500655234.Spec := by
  intro n
  simp only [A066477, Nat.add_sub_cancel]

end A066477

/-! ## A066477.P8277434823272974290

`eq[11, A066272(A028310(n))]`
-/

namespace A066477.P8277434823272974290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066477.P8277434823272974290

namespace A066477

/-- `eq[11, A066272(A028310(n))]` -/
def P8277434823272974290.Spec : Prop :=
  ∀ n, (P8277434823272974290.a n : ℤ) = A066477 (n + 1)

end A066477

/-! ## A066477.P11254781425115013688

`A326178(eq[11, A066272(n+1)])`
-/

namespace A066477.P11254781425115013688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066477.P11254781425115013688

namespace A066477

/-- `A326178(eq[11, A066272(n+1)])` -/
def P11254781425115013688.Spec : Prop :=
  ∀ n, P11254781425115013688.a n = A066477 (n + 1)

end A066477

/-! ## A066477.P8404562922848803127

`eq[11, A066272(A000038(n)+n)]`
-/

namespace A066477.P8404562922848803127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066477.P8404562922848803127

namespace A066477

/-- `eq[11, A066272(A000038(n)+n)]` -/
def P8404562922848803127.Spec : Prop :=
  ∀ n, (P8404562922848803127.a n : ℤ) = A066477 (n + 1)

end A066477

/-! ## A066477.P18022299942047477398

`eq[11, A066272(A233583(n+1))]`
-/

namespace A066477.P18022299942047477398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066477.P18022299942047477398

namespace A066477

/-- `eq[11, A066272(A233583(n+1))]` -/
def P18022299942047477398.Spec : Prop :=
  ∀ n, (P18022299942047477398.a n : ℤ) = A066477 (n + 1)

end A066477

/-!
# A066478: Numbers having exactly twelve anti-divisors.

The programs for A066478, there is no canonical definition to state claims against.
-/

/-! ## A066478.P11264297514059848675

`eq[12, A066272(A028310(n))]`
-/

namespace A066478.P11264297514059848675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066478.P11264297514059848675

/-! ## A066478.P14106138702451199655

`A020725(eq[12, A066272(n+1)])`
-/

namespace A066478.P14106138702451199655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A066478.P14106138702451199655

/-!
# A066479: a(n) = min( x : x^3+n^3+x^2+n^2+x+n=1 mod(x+n)).

The programs for A066479, there is no canonical definition to state claims against.
-/

/-! ## A066479.P7348385978115689707

`A260300((n+1)*(n+3))-(n+1)`
-/

namespace A066479.P7348385978115689707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260300 ((n + 1) * (n + 3)) - (n + 1 : ℤ)

end

end A066479.P7348385978115689707

/-! ## A066479.P16695639657420294240

`A000096(2*(n+1))%Δ[A128068(n+1)]`
-/

namespace A066479.P16695639657420294240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128068 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000096 (2 * (n + 1))) (f1 (n + 1) - f1 n)

end

end A066479.P16695639657420294240

/-! ## A066479.P13883546128206772015

`gcd(A005872(A000272(n)), A014106(n+1))`
-/

namespace A066479.P13883546128206772015
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005872 (A000272 n).toNat) (A014106 (n + 1))

end

end A066479.P13883546128206772015

/-!
# A066481: Largest anti-divisor of n.

The programs for A066481, the canonical program `A066481.P8338626489574477588` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066481 has offset 3).

The definition of A066481 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A066481.P8338626489574477588

`round((1+n/3)*2)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066481

/-- `round((1+n/3)*2)` -/
def P8338626489574477588.Spec : Prop :=
  ∀ n, P8338626489574477588.a n = A066481 (n + 3)

theorem P8338626489574477588.correct : P8338626489574477588.Spec := by
  intro n
  simp only [A066481, Nat.add_sub_cancel]

end A066481

/-! ## A066481.P7697582279072537188

`1+∑[char[∑[n%3]]]`
-/

namespace A066481.P7697582279072537188
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066481.P7697582279072537188

namespace A066481

/-- `1+∑[char[∑[n%3]]]` -/
def P7697582279072537188.Spec : Prop :=
  ∀ n, (P7697582279072537188.a n : ℤ) = A066481 (n + 3)

end A066481

/-! ## A066481.P8072812799340325569

`2+a(n-3)` with `a(0)=2, a(1)=3, a(2)=3`
-/

namespace A066481.P8072812799340325569
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 3, 3] fun n a =>
  2 + a (n - 3)

end

end A066481.P8072812799340325569

namespace A066481

/-- `2+a(n-3)` -/
def P8072812799340325569.Spec : Prop :=
  ∀ n, (P8072812799340325569.a n : ℤ) = A066481 (n + 3)

end A066481

/-! ## A066481.P17828443062479147805

`∑[abs((1-n)%3+1)]`
-/

namespace A066481.P17828443062479147805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (1 - (n : ℤ)) 3 + 1|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066481.P17828443062479147805

namespace A066481

/-- `∑[abs((1-n)%3+1)]` -/
def P17828443062479147805.Spec : Prop :=
  ∀ n, P17828443062479147805.a n = A066481 (n + 3)

end A066481

/-! ## A066481.P3073196770990771061

`1+∑[(1+n)²%3]`
-/

namespace A066481.P3073196770990771061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) ^ 2 % 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066481.P3073196770990771061

namespace A066481

/-- `1+∑[(1+n)²%3]` -/
def P3073196770990771061.Spec : Prop :=
  ∀ n, (P3073196770990771061.a n : ℤ) = A066481 (n + 3)

end A066481

/-! ## A066481.P13913851057964342828

`∑[abs(1-(n-1)%3)]`
-/

namespace A066481.P13913851057964342828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - Int.tmod ((n : ℤ) - 1) 3|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066481.P13913851057964342828

namespace A066481

/-- `∑[abs(1-(n-1)%3)]` -/
def P13913851057964342828.Spec : Prop :=
  ∀ n, P13913851057964342828.a n = A066481 (n + 3)

end A066481

/-! ## A066481.P14538863178594851337

`ceil(acos(0)+2*n/3)`
-/

namespace A066481.P14538863178594851337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arccos (0 : ℝ) + ((2 * n : ℚ) / 3 : ℝ)⌉

end

end A066481.P14538863178594851337

namespace A066481

/-- `ceil(acos(0)+2*n/3)` -/
def P14538863178594851337.Spec : Prop :=
  ∀ n, P14538863178594851337.a n = A066481 (n + 3)

end A066481

/-! ## A066481.P12118344039978757176

`ceil(tan(1)+2*n/3)`
-/

namespace A066481.P12118344039978757176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tan (1 : ℝ) + ((2 * n : ℚ) / 3 : ℝ)⌉

end

end A066481.P12118344039978757176

namespace A066481

/-- `ceil(tan(1)+2*n/3)` -/
def P12118344039978757176.Spec : Prop :=
  ∀ n, P12118344039978757176.a n = A066481 (n + 3)

end A066481

/-! ## A066481.P14486101090083756487

`ceil(asin(1)+2*n/3)`
-/

namespace A066481.P14486101090083756487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arcsin (1 : ℝ) + ((2 * n : ℚ) / 3 : ℝ)⌉

end

end A066481.P14486101090083756487

namespace A066481

/-- `ceil(asin(1)+2*n/3)` -/
def P14486101090083756487.Spec : Prop :=
  ∀ n, P14486101090083756487.a n = A066481 (n + 3)

end A066481

/-! ## A066481.P2160749452626697196

`ceil(cosh(1)+2*n/3)`
-/

namespace A066481.P2160749452626697196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (1 : ℝ) + ((2 * n : ℚ) / 3 : ℝ)⌉

end

end A066481.P2160749452626697196

namespace A066481

/-- `ceil(cosh(1)+2*n/3)` -/
def P2160749452626697196.Spec : Prop :=
  ∀ n, P2160749452626697196.a n = A066481 (n + 3)

end A066481

/-! ## A066481.P2757643227427656812

`ceil(2/(3*acot(n+2)))`
-/

namespace A066481.P2757643227427656812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / (3 * SequenceMachineLib.acot (n + 2 : ℝ))⌉

end

end A066481.P2757643227427656812

namespace A066481

/-- `ceil(2/(3*acot(n+2)))` -/
def P2757643227427656812.Spec : Prop :=
  ∀ n, P2757643227427656812.a n = A066481 (n + 3)

end A066481

/-! ## A066481.P4898261847717969660

`floor((2*n-cot(3))/3)`
-/

namespace A066481.P4898261847717969660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n : ℝ) - Real.cot (3 : ℝ)) / 3⌋

end

end A066481.P4898261847717969660

namespace A066481

/-- `floor((2*n-cot(3))/3)` -/
def P4898261847717969660.Spec : Prop :=
  ∀ n, P4898261847717969660.a n = A066481 (n + 3)

end A066481

/-! ## A066481.P18190276004932017828

`ceil(cot(3/(2*n+5)))`
-/

namespace A066481.P18190276004932017828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cot (3 / (2 * n + 5 : ℚ) : ℝ)⌉

end

end A066481.P18190276004932017828

namespace A066481

/-- `ceil(cot(3/(2*n+5)))` -/
def P18190276004932017828.Spec : Prop :=
  ∀ n, P18190276004932017828.a n = A066481 (n + 3)

end A066481

/-! ## A066481.P769273193318821511

`fp[comp[3*(n+1)]-1]`
-/

namespace A066481.P769273193318821511
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A066481.P769273193318821511

namespace A066481

/-- `fp[comp[3*(n+1)]-1]` -/
def P769273193318821511.Spec : Prop :=
  ∀ n, (P769273193318821511.a n : ℤ) = A066481 (n + 3)

end A066481

/-! ## A066481.P6972446529532338910

`∑[abs(a(n-3))]` with `a(0)=2, a(1)=1, a(2)=0, a(3)=1`
-/

namespace A066481.P6972446529532338910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 0, 1] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066481.P6972446529532338910

namespace A066481

/-- `∑[abs(a(n-3))]` -/
def P6972446529532338910.Spec : Prop :=
  ∀ n, (P6972446529532338910.a n : ℤ) = A066481 (n + 3)

end A066481

/-! ## A066481.P1218159568638932738

`∑[a(n-3)²]` with `a(0)=2, a(1)=1, a(2)=0, a(3)=1`
-/

namespace A066481.P1218159568638932738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 0, 1] fun n f1 =>
  f1 (n - 3) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066481.P1218159568638932738

namespace A066481

/-- `∑[a(n-3)²]` -/
def P1218159568638932738.Spec : Prop :=
  ∀ n, (P1218159568638932738.a n : ℤ) = A066481 (n + 3)

end A066481

/-! ## A066481.P6055398741910905646

`∑[sqrt(a(n-3))]` with `a(0)=2, a(1)=1, a(2)=0, a(3)=1`
-/

namespace A066481.P6055398741910905646
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [2, 1, 0, 1] fun n f1 =>
  Real.sqrt (f1 (n - 3))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066481.P6055398741910905646

namespace A066481

/-- `∑[sqrt(a(n-3))]` -/
def P6055398741910905646.Spec : Prop :=
  ∀ n, P6055398741910905646.a n = (A066481 (n + 3) : ℝ)

end A066481

/-! ## A066481.P79571398183881494

`∑[dr(a(n-3))]` with `a(0)=2, a(1)=1, a(2)=0, a(3)=1`
-/

namespace A066481.P79571398183881494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 0, 1] fun n f1 =>
  SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066481.P79571398183881494

namespace A066481

/-- `∑[dr(a(n-3))]` -/
def P79571398183881494.Spec : Prop :=
  ∀ n, (P79571398183881494.a n : ℤ) = A066481 (n + 3)

end A066481

/-! ## A066481.P18370831703832607194

`∑[floor(a(n-3))]` with `a(0)=2, a(1)=1, a(2)=0, a(3)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A066481.P18370831703832607194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 0, 1] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066481.P18370831703832607194

namespace A066481

/-- `∑[floor(a(n-3))]` -/
def P18370831703832607194.Spec : Prop :=
  ∀ n, (P18370831703832607194.a n : ℤ) = A066481 (n + 3)

end A066481

/-! ## A066481.P12497367830149012849

`∑[ceil(a(n-3))]` with `a(0)=2, a(1)=1, a(2)=0, a(3)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A066481.P12497367830149012849
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 0, 1] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066481.P12497367830149012849

namespace A066481

/-- `∑[ceil(a(n-3))]` -/
def P12497367830149012849.Spec : Prop :=
  ∀ n, (P12497367830149012849.a n : ℤ) = A066481 (n + 3)

end A066481

/-!
# A066482: The smallest anti-divisor of n.

The programs for A066482, there is no canonical definition to state claims against.
-/

/-! ## A066482.P13230583014140266800

`A130799(∑[A066272(n+2)]+3)`
-/

namespace A066482.P13230583014140266800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130799 (∑ j ∈ Finset.range (n + 1), f1 j + 3).toNat

end

end A066482.P13230583014140266800

/-! ## A066482.P13221213315160835391

`A007978(A000265(n+9)*A016777(n))`
-/

namespace A066482.P13221213315160835391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007978 (A000265 (n + 9) * A016777 n).toNat

end

end A066482.P13221213315160835391

/-! ## A066482.P18330159141437239087

`A007978(A288639(n+1)+n+3)`
-/

namespace A066482.P18330159141437239087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007978 (A288639 (n + 1) + (n + 3 : ℤ)).toNat

end

end A066482.P18330159141437239087

/-! ## A066482.P17721593441812479986

`A402124(A361134(n+1))`
-/

namespace A066482.P17721593441812479986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402124 (A361134 (n + 1)).toNat

end

end A066482.P17721593441812479986

/-! ## A066482.P16770287771946207223

`A402124(A329774(n))`
-/

namespace A066482.P16770287771946207223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402124 (A329774 n).toNat

end

end A066482.P16770287771946207223

/-!
# A066484: Numbers with at least 2 distinct digits and whose "rotations" (including the number itself) are multiples of these digits; repeated digits allowed but digit 0 not allowed.

The programs for A066484, there is no canonical definition to state claims against.
-/

/-! ## A066484.P7165915130786460846

`∩[A257054(n+1), A291346(n+1)]`
-/

namespace A066484.P7165915130786460846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257054 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291346 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066484.P7165915130786460846

/-!
# A066485: Numbers n such that f(n) is a strict local extremum for the prime gaps function f(n) = prime(n+1)-prime(n), where prime(n) denotes the n-th prime; i.e., either f(n)>f(n-1) and f(n)>f(n+1) or f(n)<f(n-1) and f(n)<f(n+1).

The programs for A066485, there is no canonical definition to state claims against.
-/

/-! ## A066485.P18442668517482595266

`∪[A196175(n+1), A198696(n+1)]`
-/

namespace A066485.P18442668517482595266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196175 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A066485.P18442668517482595266

/-!
# A066486: a(n) = min( x : x^3 + n^3 == 0 mod (x+n-1) ).

The programs for A066486, there is no canonical definition to state claims against.
-/

/-! ## A066486.P5822591606017010727

`gcd(Δ[n^3]-n, A290038(n)^n)`
-/

namespace A066486.P5822591606017010727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)) (A290038 (n + 18) ^ n)

end

end A066486.P5822591606017010727

/-! ## A066486.P5701599391257004839

`gcd(∏[A011916(3*(n+1))], A056109(n))`
-/

namespace A066486.P5701599391257004839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011916 (3 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∏ j ∈ Finset.range (n + 1), f1 j) (A056109 n)

end

end A066486.P5701599391257004839

/-! ## A066486.P9635836603340963760

`gcd(3*n²+2*n+1, A345060(A127088(n)))`
-/

namespace A066486.P9635836603340963760
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (3 * n ^ 2 + 2 * n + 1 : ℤ) (A345060 (A127088 n).toNat)

end

end A066486.P9635836603340963760

/-!
# A066487: a(n) = min( x : x^4 + n^4 = 0 mod (x+n-1) ).

The programs for A066487, there is no canonical definition to state claims against.
-/

/-! ## A066487.P13775694139244161758

`A020639((n+1)^4+n^4)-n`
-/

namespace A066487.P13775694139244161758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 ((n + 1) ^ 4 + n ^ 4) - (n : ℤ)

end

end A066487.P13775694139244161758

/-! ## A066487.P10266170096286612342

`abs(n-A020639(A008514(n)))`
-/

namespace A066487.P10266170096286612342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - A020639 (A008514 n).toNat|

end

end A066487.P10266170096286612342

/-! ## A066487.P5042535619352336774

`A001489(n)+A020639((n+1)^4+n^4)`
-/

namespace A066487.P5042535619352336774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 n + A020639 ((n + 1) ^ 4 + n ^ 4)

end

end A066487.P5042535619352336774

/-! ## A066487.P7536052581383681986

`A001057(2*n)+A020639(A008514(n))`
-/

namespace A066487.P7536052581383681986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (2 * n) + A020639 (A008514 n).toNat

end

end A066487.P7536052581383681986

/-! ## A066487.P13097410241284937901

`A090368((n²+n+1)²)-n`
-/

namespace A066487.P13097410241284937901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090368 ((n ^ 2 + n + 1) ^ 2) - (n : ℤ)

end

end A066487.P13097410241284937901

/-!
# A066488: Composite numbers k which divide A001045(k-1).

The programs for A066488, there is no canonical definition to state claims against.
-/

/-! ## A066488.P17984984410847495400

`filter[A001567(n+1), gcd(3, #)]`
-/

namespace A066488.P17984984410847495400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.gcd 3 (f1 j) = 1) n)

end

end A066488.P17984984410847495400

/-! ## A066488.P2899942564307356615

`A001567(eq[0, val(A001567(n+1), 3)]+1)`
-/

namespace A066488.P2899942564307356615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A001567 (n + 1)).toNat 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A066488.P2899942564307356615

/-! ## A066488.P15933268982706831437

`∩[A001567(n+1), A384438(n+1)]`
-/

namespace A066488.P15933268982706831437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384438 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066488.P15933268982706831437

/-! ## A066488.P16788304711194300672

`∩[A020136(n+1), A384438(n+1)]`
-/

namespace A066488.P16788304711194300672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384438 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066488.P16788304711194300672

/-! ## A066488.P13920261753337860725

`∩[A020144(n+1), A384438(n+1)]`
-/

namespace A066488.P13920261753337860725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384438 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066488.P13920261753337860725

/-! ## A066488.P9729802263175208867

`∩[A020137(n+1), A384438(n+1)]`
-/

namespace A066488.P9729802263175208867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020137 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384438 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066488.P9729802263175208867

/-! ## A066488.P5539292511758722566

`record[A001567(n+1)*A106799(A177415(n+1))]`
-/

namespace A066488.P5539292511758722566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1) * A106799 (A177415 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066488.P5539292511758722566

/-! ## A066488.P12325164119490040916

`∩[A020192(n+1), A384438(n+1)]`
-/

namespace A066488.P12325164119490040916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020192 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384438 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066488.P12325164119490040916

/-! ## A066488.P3860365980349660839

`∩[A122785(n+1), A384438(n+1)]`
-/

namespace A066488.P3860365980349660839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122785 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384438 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066488.P3860365980349660839

/-! ## A066488.P3257315919039731057

`∩[A122781(n+1), A384438(n+1)]`
-/

namespace A066488.P3257315919039731057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122781 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384438 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066488.P3257315919039731057

/-! ## A066488.P2329026629177824056

`∩[A127643(n+1), A384438(n+1)]`
-/

namespace A066488.P2329026629177824056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127643 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384438 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066488.P2329026629177824056

/-! ## A066488.P2521550729661759158

`record[∏{p}[A001567(n+1), A051724(#)]]`
-/

namespace A066488.P2521550729661759158
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, A051724 p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066488.P2521550729661759158

/-! ## A066488.P1612325894196885616

`record[∏{p}[A001567(n+1), A106610(#)]]`
-/

namespace A066488.P1612325894196885616
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001567 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, A106610 p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066488.P1612325894196885616

/-!
# A066489: Binary expansion of n followed by its reverse complement.

The programs for A066489, the canonical program `A066489.P814442318448619215` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066489 has offset 1).

The definition of A066489 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 127 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A066489.P814442318448619215

`A007088(A035928(1+n))`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A066489

/-- `A007088(A035928(1+n))` -/
def P814442318448619215.Spec : Prop :=
  ∀ n, P814442318448619215.a n = A066489 (n + 1)

theorem P814442318448619215.correct : P814442318448619215.Spec := by
  intro n
  simp only [A066489, Nat.add_sub_cancel]

end A066489

/-! ## A066489.P14491434472132422666

`A099820(A290254(2+n))`
-/

namespace A066489.P14491434472132422666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099820 (A290254 (2 + n)).toNat

end

end A066489.P14491434472132422666

namespace A066489

/-- `A099820(A290254(2+n))` -/
def P14491434472132422666.Spec : Prop :=
  ∀ n, P14491434472132422666.a n = A066489 (n + 1)

end A066489

/-!
# A066490: Number of primes of the form 4m+3 that are <= n.

The programs for A066490, the canonical program `A066490.P4637826063485355079` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066490 has offset 1).

The definition of A066490 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A066490.P5053717006691558612

`∑[char[p?[4*n-1]-1]]`
-/

namespace A066490.P5053717006691558612
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066490.P5053717006691558612

namespace A066490

/-- `∑[char[p?[4*n-1]-1]]` -/
def P5053717006691558612.Spec : Prop :=
  ∀ n, (P5053717006691558612.a n : ℤ) = A066490 (n + 1)

end A066490

/-! ## A066490.P4637826063485355079

`∑[C(and(2, n), ∏{e}[n+1, #+1])]`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A066490

/-- `∑[C(and(2, n), ∏{e}[n+1, #+1])]` -/
def P4637826063485355079.Spec : Prop :=
  ∀ n, (P4637826063485355079.a n : ℤ) = A066490 (n + 1)

theorem P4637826063485355079.correct : P4637826063485355079.Spec := by
  intro n
  simp only [A066490, Nat.add_sub_cancel]

end A066490

/-! ## A066490.P9662460620829614932

`∑[C(n%4, 2^∑{e}[1+n, #])]`
-/

namespace A066490.P9662460620829614932
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n % 4) (2 ^ (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066490.P9662460620829614932

namespace A066490

/-- `∑[C(n%4, 2^∑{e}[1+n, #])]` -/
def P9662460620829614932.Spec : Prop :=
  ∀ n, (P9662460620829614932.a n : ℤ) = A066490 (n + 1)

end A066490

/-! ## A066490.P5929940051044756275

`∑[col((n*∑{e}[1+n, #]!%2)%4)]`
-/

namespace A066490.P5929940051044756275
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (n * (Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p) % 2) % 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066490.P5929940051044756275

namespace A066490

/-- `∑[col((n*∑{e}[1+n, #]!%2)%4)]` -/
def P5929940051044756275.Spec : Prop :=
  ∀ n, (P5929940051044756275.a n : ℤ) = A066490 (n + 1)

end A066490

/-! ## A066490.P16771231090213717859

`∑[(n/2*∏{p}[n+1, C(#, n)%2])%2]`
-/

namespace A066490.P16771231090213717859
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((n : ℚ) / 2 * ((∏ p ∈ Nat.primeFactors (f2 n), Nat.choose p n % 2 : ℕ) : ℚ))) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066490.P16771231090213717859

namespace A066490

/-- `∑[(n/2*∏{p}[n+1, C(#, n)%2])%2]` -/
def P16771231090213717859.Spec : Prop :=
  ∀ n, P16771231090213717859.a n = A066490 (n + 1)

end A066490

/-! ## A066490.P11511980726579061207

`∑[and(n*(n+3)/2, floor(∑{e}[n+1, #]^(4-n)))]`
-/

namespace A066490.P11511980726579061207
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.roundAway ((n * (n + 3) : ℚ) / 2)) ⌊((∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℚ) ^ (4 - (n : ℤ) : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066490.P11511980726579061207

namespace A066490

/-- `∑[and(n*(n+3)/2, floor(∑{e}[n+1, #]^(4-n)))]` -/
def P11511980726579061207.Spec : Prop :=
  ∀ n, P11511980726579061207.a n = A066490 (n + 1)

end A066490

/-! ## A066490.P4549062656606523168

`∑[A079261(1+n)]`
-/

namespace A066490.P4549062656606523168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079261 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066490.P4549062656606523168

namespace A066490

/-- `∑[A079261(1+n)]` -/
def P4549062656606523168.Spec : Prop :=
  ∀ n, P4549062656606523168.a n = A066490 (n + 1)

end A066490

/-! ## A066490.P9544964909278903423

`fp[A281664(n+2)]`
-/

namespace A066490.P9544964909278903423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281664 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A066490.P9544964909278903423

namespace A066490

/-- `fp[A281664(n+2)]` -/
def P9544964909278903423.Spec : Prop :=
  ∀ n, (P9544964909278903423.a n : ℤ) = A066490 (n + 1)

end A066490

/-! ## A066490.P18249635558596819231

`fp[record[A211173(n+1)]]`
-/

namespace A066490.P18249635558596819231
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211173 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A066490.P18249635558596819231

namespace A066490

/-- `fp[record[A211173(n+1)]]` -/
def P18249635558596819231.Spec : Prop :=
  ∀ n, (P18249635558596819231.a n : ℤ) = A066490 (n + 1)

end A066490

/-! ## A066490.P1749938538921696070

`fp[record[A177863(n+2)]]`
-/

namespace A066490.P1749938538921696070
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177863 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A066490.P1749938538921696070

namespace A066490

/-- `fp[record[A177863(n+2)]]` -/
def P1749938538921696070.Spec : Prop :=
  ∀ n, (P1749938538921696070.a n : ℤ) = A066490 (n + 1)

end A066490

/-! ## A066490.P12244830367554589504

`fp[record[A326047(n+3)]]`
-/

namespace A066490.P12244830367554589504
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326047 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A066490.P12244830367554589504

namespace A066490

/-- `fp[record[A326047(n+3)]]` -/
def P12244830367554589504.Spec : Prop :=
  ∀ n, (P12244830367554589504.a n : ℤ) = A066490 (n + 1)

end A066490

/-! ## A066490.P399447896232998380

`fp[fp[A292376(n+1)]]`
-/

namespace A066490.P399447896232998380
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292376 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A066490.P399447896232998380

namespace A066490

/-- `fp[fp[A292376(n+1)]]` -/
def P399447896232998380.Spec : Prop :=
  ∀ n, (P399447896232998380.a n : ℤ) = A066490 (n + 1)

end A066490

/-! ## A066490.P369352289847279044

`fp[fp[A292377(n+1)]]`
-/

namespace A066490.P369352289847279044
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292377 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A066490.P369352289847279044

namespace A066490

/-- `fp[fp[A292377(n+1)]]` -/
def P369352289847279044.Spec : Prop :=
  ∀ n, (P369352289847279044.a n : ℤ) = A066490 (n + 1)

end A066490

/-! ## A066490.P11951942672643439754

`fp[fp[A332898(n+1)]]`
-/

namespace A066490.P11951942672643439754
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332898 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A066490.P11951942672643439754

namespace A066490

/-- `fp[fp[A332898(n+1)]]` -/
def P11951942672643439754.Spec : Prop :=
  ∀ n, (P11951942672643439754.a n : ℤ) = A066490 (n + 1)

end A066490

/-! ## A066490.P3941021706297308765

`∑[A353477(3*(n+1))]`
-/

namespace A066490.P3941021706297308765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353477 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066490.P3941021706297308765

namespace A066490

/-- `∑[A353477(3*(n+1))]` -/
def P3941021706297308765.Spec : Prop :=
  ∀ n, P3941021706297308765.a n = A066490 (n + 1)

end A066490

/-! ## A066490.P10927634606067291974

`∑[A353479(5*(n+1))]`
-/

namespace A066490.P10927634606067291974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353479 (5 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066490.P10927634606067291974

namespace A066490

/-- `∑[A353479(5*(n+1))]` -/
def P10927634606067291974.Spec : Prop :=
  ∀ n, P10927634606067291974.a n = A066490 (n + 1)

end A066490

/-! ## A066490.P11693845545170390983

`fp[A002145(n+1)-1]`
-/

namespace A066490.P11693845545170390983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A066490.P11693845545170390983

namespace A066490

/-- `fp[A002145(n+1)-1]` -/
def P11693845545170390983.Spec : Prop :=
  ∀ n, (P11693845545170390983.a n : ℤ) = A066490 (n + 1)

end A066490

/-! ## A066490.P11471402490990367868

`∑[char[record[A000010(or(3, n))]]]`
-/

namespace A066490.P11471402490990367868
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (Nat.lor 3 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A066490.P11471402490990367868

namespace A066490

/-- `∑[char[record[A000010(or(3, n))]]]` -/
def P11471402490990367868.Spec : Prop :=
  ∀ n, (P11471402490990367868.a n : ℤ) = A066490 (n + 1)

end A066490

/-! ## A066490.P18277863533765568298

`fp[record[A037225(2*n+1)]]`
-/

namespace A066490.P18277863533765568298
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037225 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A066490.P18277863533765568298

namespace A066490

/-- `fp[record[A037225(2*n+1)]]` -/
def P18277863533765568298.Spec : Prop :=
  ∀ n, (P18277863533765568298.a n : ℤ) = A066490 (n + 1)

end A066490

/-! ## A066490.P16726564334836237338

`fp[record[A060684(2*n+1)]]`
-/

namespace A066490.P16726564334836237338
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060684 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A066490.P16726564334836237338

namespace A066490

/-- `fp[record[A060684(2*n+1)]]` -/
def P16726564334836237338.Spec : Prop :=
  ∀ n, (P16726564334836237338.a n : ℤ) = A066490 (n + 1)

end A066490

/-!
# A066491: Twin prime gaps: Pairs k, k+1 such that f(k) = f(k+1), where f is the prime gaps function given by f(m) = prime(m+1)-prime(m) and prime(m) denotes the m-th prime.

The programs for A066491, there is no canonical definition to state claims against.
-/

/-! ## A066491.P13480371897323934321

`A064113(∑[log2(gcd(2, n))])+n%2`
-/

namespace A066491.P13480371897323934321
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064113 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat + ((n % 2 : ℕ) : ℤ)

end

end A066491.P13480371897323934321

/-! ## A066491.P6719082948489744004

`A064113(∑[char[2*n]])+and(1, n)`
-/

namespace A066491.P6719082948489744004
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064113 (∑ j ∈ Finset.range (n + 1), f1 j) + (Nat.land 1 n : ℤ)

end

end A066491.P6719082948489744004

/-! ## A066491.P6132471212968586984

`A064113(A008619(n))+n%2`
-/

namespace A066491.P6132471212968586984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064113 (A008619 n).toNat + ((n % 2 : ℕ) : ℤ)

end

end A066491.P6132471212968586984

/-! ## A066491.P626534620408134137

`A064113(∑[char[2*n]])+A000035(n)`
-/

namespace A066491.P626534620408134137
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064113 (∑ j ∈ Finset.range (n + 1), f1 j) + A000035 n

end

end A066491.P626534620408134137

/-! ## A066491.P4959770054136740548

`A064113(floor(n/2)+1)+Δ[A008619(n)]`
-/

namespace A066491.P4959770054136740548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064113 (⌊(n : ℚ) / 2⌋ + 1).toNat + (f1 (n + 1) - f1 n)

end

end A066491.P4959770054136740548

/-! ## A066491.P336567059107641141

`A000035(n)+A066875(A008619(n))-1`
-/

namespace A066491.P336567059107641141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n + (A066875 (A008619 n).toNat - 1)

end

end A066491.P336567059107641141

/-! ## A066491.P15742883384049986461

`A064113(A008619(n))+val(A020639(n+1), 2)`
-/

namespace A066491.P15742883384049986461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064113 (A008619 n).toNat + (SequenceMachineLib.valuation (A020639 (n + 1)).toNat 2 : ℤ)

end

end A066491.P15742883384049986461

/-! ## A066491.P15856539701967882333

`A064113(A008619(n))+Δ[A004526(n)]`
-/

namespace A066491.P15856539701967882333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064113 (A008619 n).toNat + (f1 (n + 1) - f1 n)

end

end A066491.P15856539701967882333

/-! ## A066491.P9206184266190215451

`A064113(A008619(n))+char[A003961(n+1)]`
-/

namespace A066491.P9206184266190215451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064113 (A008619 n).toNat + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A066491.P9206184266190215451

/-! ## A066491.P6560857795692210478

`A048865(A117646(∑[gcd(2, n)]))`
-/

namespace A066491.P6560857795692210478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048865 (A117646 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A066491.P6560857795692210478

/-!
# A066492: a(n) = A056524(n)/11.

The programs for A066492, there is no canonical definition to state claims against.
-/

/-! ## A066492.P5348124319325922232

`A056524(n+1)/11`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A066492.P5348124319325922232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056524 (n + 1) : ℚ) / 11

end

end A066492.P5348124319325922232

/-! ## A066492.P11885283588410552980

`(A020338(n+1)-A056965(n+1))/11`
-/

namespace A066492.P11885283588410552980
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020338 (n + 1) - A056965 (n + 1) : ℚ) / 11

end

end A066492.P11885283588410552980

/-! ## A066492.P15691011876924186606

`(A020338(n+1)-n-(1-A004086(n+1)))/11`
-/

namespace A066492.P15691011876924186606
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020338 (n + 1) - (n : ℤ) - (1 - A004086 (n + 1)) : ℚ) / 11

end

end A066492.P15691011876924186606

/-! ## A066492.P8485531174410764984

`(A105814(n+1)-(n+1)²-A056965(n+1))/11`
-/

namespace A066492.P8485531174410764984
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105814 (n + 1) - ((n + 1) ^ 2 : ℤ) - A056965 (n + 1) : ℚ) / 11

end

end A066492.P8485531174410764984

/-! ## A066492.P9150194795104869214

`((A061601(n+1)+3+n)*(n+1)-A056965(n+1))/11`
-/

namespace A066492.P9150194795104869214
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A061601 (n + 1) + 3 + (n : ℤ)) * (n + 1 : ℤ) - A056965 (n + 1) : ℚ) / 11

end

end A066492.P9150194795104869214

/-! ## A066492.P16124750145496541011

`record[A056524(A152271(n))/11]`
-/

namespace A066492.P16124750145496541011
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056524 (A152271 n).toNat : ℚ) / 11

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A066492.P16124750145496541011

/-! ## A066492.P16010160711359531070

`A106612(A056524(n+1))`
-/

namespace A066492.P16010160711359531070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106612 (A056524 (n + 1)).toNat

end

end A066492.P16010160711359531070

/-! ## A066492.P15733521249255051657

`A194520(A110745(n+1))`
-/

namespace A066492.P15733521249255051657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194520 (A110745 (n + 1)).toNat

end

end A066492.P15733521249255051657

/-!
# A066493: a(n) = least k such that f(k) = n, where f is the prime gaps function given by f(m) = prime(m+1)-prime(m) and prime(m) denotes the m-th prime, if k exists; 0 otherwise.

The programs for A066493, there is no canonical definition to state claims against.
-/

/-! ## A066493.P9074706144032933128

`and(A001304(n), A136209(A167499(n)))`
-/

namespace A066493.P9074706144032933128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001304 n) (A136209 (A167499 n).toNat)

end

end A066493.P9074706144032933128

/-!
# A066495: Numbers k such that f(k) = f(k-1) + f(k-2) where f denotes the prime gaps function given by f(m) = prime(m+1) - prime(m).

The programs for A066495, there is no canonical definition to state claims against.
-/

/-! ## A066495.P4942988748835342046

`A138042(n+1)+2`
-/

namespace A066495.P4942988748835342046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138042 (n + 1) + 2

end

end A066495.P4942988748835342046

/-! ## A066495.P14063505786106344156

`A009056(A138042(1+n))`
-/

namespace A066495.P14063505786106344156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (A138042 (1 + n)).toNat

end

end A066495.P14063505786106344156

/-! ## A066495.P18095344143535779695

`eq[A000007(n), A375087(n+1)]+2`
-/

namespace A066495.P18095344143535779695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375087 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A066495.P18095344143535779695

/-! ## A066495.P3417459999253240855

`eq[A000038(n), A375087(n+1)]+2`
-/

namespace A066495.P3417459999253240855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375087 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A066495.P3417459999253240855

/-! ## A066495.P13910509333449806887

`eq[A036263(n+1), A054541(n+1)]+2`
-/

namespace A066495.P13910509333449806887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036263 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A066495.P13910509333449806887

/-! ## A066495.P11314256643059661216

`eq[A036263(n+1), A125266(n+1)]+2`
-/

namespace A066495.P11314256643059661216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036263 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125266 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A066495.P11314256643059661216

/-! ## A066495.P5836314732996532000

`eq[A028334(n+2), A115061(n+1)]+2`
-/

namespace A066495.P5836314732996532000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028334 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115061 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A066495.P5836314732996532000

/-! ## A066495.P3903470010672803822

`eq[A028334(n+2), A162345(n+1)]+2`
-/

namespace A066495.P3903470010672803822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028334 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162345 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A066495.P3903470010672803822

/-! ## A066495.P9529773335071856498

`eq[A093667(n+1), A181428(A028310(n))]+2`
-/

namespace A066495.P9529773335071856498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093667 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181428 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A066495.P9529773335071856498

/-!
# A066496: a(n) = least solution k of f(k) = f(k-1) + ... + f(k-n), where f(m) = prime(m+1)-prime(m) and prime(m) denotes the m-th prime, if k exists; 0 otherwise.

The programs for A066496, there is no canonical definition to state claims against.
-/

/-! ## A066496.P4899367464119655323

`A000720(A089344(n+1))`
-/

namespace A066496.P4899367464119655323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A089344 (n + 1)).toNat

end

end A066496.P4899367464119655323

/-! ## A066496.P11547755798290841860

`A061395(record[A089344(n+1)])`
-/

namespace A066496.P11547755798290841860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089344 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A066496.P11547755798290841860

/-! ## A066496.P13702152039303760413

`A354871(record[A089344(n+1)])`
-/

namespace A066496.P13702152039303760413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089344 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354871 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A066496.P13702152039303760413

/-!
# A066497: Least number k such that phi(k) / Carmichael lambda(k) = 2n.

The programs for A066497, there is no canonical definition to state claims against.
-/

/-! ## A066497.P16829025741316262170

`A111440(n+1)-A007718(A249672(n))`
-/

namespace A066497.P16829025741316262170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111440 (n + 1) - A007718 (A249672 n).toNat

end

end A066497.P16829025741316262170

/-!
# A066498: Numbers k such that 3 divides phi(k).

The programs for A066498, the canonical program `A066498.P12103817307299836171` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A066498 has offset 1).

The definition of A066498 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A066498.P71038994363763623

`lt[0, A354099(n+1)]+1`
-/

namespace A066498.P71038994363763623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354099 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A066498.P71038994363763623

namespace A066498

/-- `lt[0, A354099(n+1)]+1` -/
def P71038994363763623.Spec : Prop :=
  ∀ n, (P71038994363763623.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P1282199639202234453

`lt[A000010(n+1)%3, 1]+1`
-/

namespace A066498.P1282199639202234453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000010 (n + 1)) 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A066498.P1282199639202234453

namespace A066498

/-- `lt[A000010(n+1)%3, 1]+1` -/
def P1282199639202234453.Spec : Prop :=
  ∀ n, (P1282199639202234453.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P15072594984571391166

`eq[6, gcd(6, A000010(n+2))]+2`
-/

namespace A066498.P15072594984571391166
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 6 (A000010 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A066498.P15072594984571391166

namespace A066498

/-- `eq[6, gcd(6, A000010(n+2))]+2` -/
def P15072594984571391166.Spec : Prop :=
  ∀ n, (P15072594984571391166.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P12103817307299836171

`lt[A283443(A046073(n+1)), A046073(n+1)]+1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A066498

/-- `lt[A283443(A046073(n+1)), A046073(n+1)]+1` -/
def P12103817307299836171.Spec : Prop :=
  ∀ n, (P12103817307299836171.a n : ℤ) = A066498 (n + 1)

theorem P12103817307299836171.correct : P12103817307299836171.Spec := by
  intro n
  simp only [A066498, Nat.add_sub_cancel]

end A066498

/-! ## A066498.P17869167376538631910

`eq[1, A049347(A000010(n+1))]+1`
-/

namespace A066498.P17869167376538631910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A000010 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066498.P17869167376538631910

namespace A066498

/-- `eq[1, A049347(A000010(n+1))]+1` -/
def P17869167376538631910.Spec : Prop :=
  ∀ n, (P17869167376538631910.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P3276085305438521486

`lt[n*A128834(A000010(n+1)+4)+3, 2]+1`
-/

namespace A066498.P3276085305438521486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A128834 (A000010 (n + 1) + 4).toNat + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A066498.P3276085305438521486

namespace A066498

/-- `lt[n*A128834(A000010(n+1)+4)+3, 2]+1` -/
def P3276085305438521486.Spec : Prop :=
  ∀ n, (P3276085305438521486.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P18431325047413750985

`eq[0, A084300(n+1)]+1`
-/

namespace A066498.P18431325047413750985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084300 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066498.P18431325047413750985

namespace A066498

/-- `eq[0, A084300(n+1)]+1` -/
def P18431325047413750985.Spec : Prop :=
  ∀ n, (P18431325047413750985.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P14024178910380752422

`lt[1, A060839(n+1)]+1`
-/

namespace A066498.P14024178910380752422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060839 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A066498.P14024178910380752422

namespace A066498

/-- `lt[1, A060839(n+1)]+1` -/
def P14024178910380752422.Spec : Prop :=
  ∀ n, (P14024178910380752422.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P3940381101965289950

`lt[A074942(n+1), 1]+1`
-/

namespace A066498.P3940381101965289950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074942 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A066498.P3940381101965289950

namespace A066498

/-- `lt[A074942(n+1), 1]+1` -/
def P3940381101965289950.Spec : Prop :=
  ∀ n, (P3940381101965289950.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P8136399199799626726

`lt[2, A343783(n+1)]+1`
-/

namespace A066498.P8136399199799626726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343783 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A066498.P8136399199799626726

namespace A066498

/-- `lt[2, A343783(n+1)]+1` -/
def P8136399199799626726.Spec : Prop :=
  ∀ n, (P8136399199799626726.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P14735909732906430466

`lt[A091733(n+1), n]+1`
-/

namespace A066498.P14735909732906430466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091733 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A066498.P14735909732906430466

namespace A066498

/-- `lt[A091733(n+1), n]+1` -/
def P14735909732906430466.Spec : Prop :=
  ∀ n, (P14735909732906430466.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P11095795021860338782

`eq[2, (7*A039649(n+1))%3+1]+1`
-/

namespace A066498.P11095795021860338782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (7 * A039649 (n + 1)) 3 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066498.P11095795021860338782

namespace A066498

/-- `eq[2, (7*A039649(n+1))%3+1]+1` -/
def P11095795021860338782.Spec : Prop :=
  ∀ n, (P11095795021860338782.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P11306543631082523680

`lt[A014963(A319100(n+3)), 2]+3`
-/

namespace A066498.P11306543631082523680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A319100 (n + 3)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 3

end

end A066498.P11306543631082523680

namespace A066498

/-- `lt[A014963(A319100(n+3)), 2]+3` -/
def P11306543631082523680.Spec : Prop :=
  ∀ n, (P11306543631082523680.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P12663402983357797572

`lt[1, val(A000010(A004277(n)), 3)²+1]`
-/

namespace A066498.P12663402983357797572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A000010 (A004277 n).toNat).toNat 3 ^ 2 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A066498.P12663402983357797572

namespace A066498

/-- `lt[1, val(A000010(A004277(n)), 3)²+1]` -/
def P12663402983357797572.Spec : Prop :=
  ∀ n, (P12663402983357797572.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P13658392985019336693

`lt[A130724(A000010(n+1)), A060819(n+1)]+1`
-/

namespace A066498.P13658392985019336693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130724 (A000010 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060819 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A066498.P13658392985019336693

namespace A066498

/-- `lt[A130724(A000010(n+1)), A060819(n+1)]+1` -/
def P13658392985019336693.Spec : Prop :=
  ∀ n, (P13658392985019336693.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P11869863419615012

`lt[A039649(n+1), A347633(A039649(n+1))]+1`
-/

namespace A066498.P11869863419615012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347633 (A039649 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A066498.P11869863419615012

namespace A066498

/-- `lt[A039649(n+1), A347633(A039649(n+1))]+1` -/
def P11869863419615012.Spec : Prop :=
  ∀ n, (P11869863419615012.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P12324979057844609693

`lt[A130724(A109606(n+1)+1), A060819(n+1)]+1`
-/

namespace A066498.P12324979057844609693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130724 (A109606 (n + 1) + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060819 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A066498.P12324979057844609693

namespace A066498

/-- `lt[A130724(A109606(n+1)+1), A060819(n+1)]+1` -/
def P12324979057844609693.Spec : Prop :=
  ∀ n, (P12324979057844609693.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P14863984090373962415

`eq[1, A049347(A000010(A008574(n)))]`
-/

namespace A066498.P14863984090373962415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A000010 (A008574 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A066498.P14863984090373962415

namespace A066498

/-- `eq[1, A049347(A000010(A008574(n)))]` -/
def P14863984090373962415.Spec : Prop :=
  ∀ n, (P14863984090373962415.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P2369415000350514650

`∪[A050931(n+1), A102306(n+1)]`
-/

namespace A066498.P2369415000350514650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050931 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A066498.P2369415000350514650

namespace A066498

/-- `∪[A050931(n+1), A102306(n+1)]` -/
def P2369415000350514650.Spec : Prop :=
  ∀ n, (P2369415000350514650.a n : ℤ) = A066498 (n + 1)

end A066498

/-! ## A066498.P15754282632151589295

`∪[A072864(n+1), A102306(n+1)]`
-/

namespace A066498.P15754282632151589295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072864 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A066498.P15754282632151589295

namespace A066498

/-- `∪[A072864(n+1), A102306(n+1)]` -/
def P15754282632151589295.Spec : Prop :=
  ∀ n, (P15754282632151589295.a n : ℤ) = A066498 (n + 1)

end A066498

/-!
# A066499: Numbers k such that phi(k) == 2 (mod 4).

The programs for A066499, there is no canonical definition to state claims against.
-/

/-! ## A066499.P16104042203637886816

`∪[A015713(n+1), A292762(n+1)]`
-/

namespace A066499.P16104042203637886816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015713 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292762 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A066499.P16104042203637886816

/-! ## A066499.P14089026028455447098

`A097987(3+n)`
-/

namespace A066499.P14089026028455447098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097987 (3 + n)

end

end A066499.P14089026028455447098

/-! ## A066499.P18443237735282734119

`filter[A004144(n+3), A211487(#)]`
-/

namespace A066499.P18443237735282734119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004144 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A211487 (f1 j).toNat = 1) n)

end

end A066499.P18443237735282734119

/-! ## A066499.P8153463172306337955

`eq[2, A353768(n+1)]+1`
-/

namespace A066499.P8153463172306337955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353768 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066499.P8153463172306337955

/-! ## A066499.P980254961817277517

`eq[2, A000010(n+1)%4]+1`
-/

namespace A066499.P980254961817277517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000010 (n + 1)) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066499.P980254961817277517

/-! ## A066499.P18017707736158509181

`eq[2, gcd(2*a(n-1), A000010(n))]` with `a(0)=0`
-/

namespace A066499.P18017707736158509181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  Int.gcd (2 * f2 (n - 1) : ℤ) (A000010 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A066499.P18017707736158509181

/-! ## A066499.P11590878026088529251

`filter[A081754(n+3), A211487(#)]`
-/

namespace A066499.P11590878026088529251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081754 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A211487 (f1 j).toNat = 1) n)

end

end A066499.P11590878026088529251

/-! ## A066499.P10549860895058401166

`filter[A400588(n+1), A211487(#)]`
-/

namespace A066499.P10549860895058401166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400588 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A211487 (f1 j).toNat = 1) n)

end

end A066499.P10549860895058401166

/-! ## A066499.P11332312767208639579

`∩[A033948(n+1), A400588(n+1)]`
-/

namespace A066499.P11332312767208639579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066499.P11332312767208639579

/-! ## A066499.P13788289678242523608

`filter[A004439(n+3), A211487(#)]`
-/

namespace A066499.P13788289678242523608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004439 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A211487 (f1 j).toNat = 1) n)

end

end A066499.P13788289678242523608

/-! ## A066499.P14970748091920794259

`filter[A192450(n+1), A211487(#)]`
-/

namespace A066499.P14970748091920794259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192450 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A211487 (f1 j).toNat = 1) n)

end

end A066499.P14970748091920794259

/-! ## A066499.P16369802889542470233

`∩[A033948(n+1), A192450(n+1)]`
-/

namespace A066499.P16369802889542470233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A066499.P16369802889542470233

/-! ## A066499.P8572782853039772255

`eq[1, A007814(A000010(n+1))]+1`
-/

namespace A066499.P8572782853039772255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A000010 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066499.P8572782853039772255

/-! ## A066499.P12205605112846078289

`lt[2, A255051(A000010(n+3))]+3`
-/

namespace A066499.P12205605112846078289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255051 (A000010 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 3

end

end A066499.P12205605112846078289

/-! ## A066499.P16853491205644004895

`eq[1, A053574(n+1)]+1`
-/

namespace A066499.P16853491205644004895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053574 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066499.P16853491205644004895

/-! ## A066499.P13593133980726638333

`eq[2, A069177(n+1)]+1`
-/

namespace A066499.P13593133980726638333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069177 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066499.P13593133980726638333

/-! ## A066499.P13800859050779830850

`eq[2, A073103(n+1)]+1`
-/

namespace A066499.P13800859050779830850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073103 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066499.P13800859050779830850

/-! ## A066499.P9443481213058109924

`eq[2, A247257(n+1)]+1`
-/

namespace A066499.P9443481213058109924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247257 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A066499.P9443481213058109924

/-! ## A066499.P11047716559870046327

`lt[2, A001511(A039649(n+1)+1)]+1`
-/

namespace A066499.P11047716559870046327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A039649 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A066499.P11047716559870046327

/-! ## A066499.P5568542348232371156

`lt[4, A347634(A039649(n+1)-1)]+1`
-/

namespace A066499.P5568542348232371156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347634 (A039649 (n + 1) - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A066499.P5568542348232371156

