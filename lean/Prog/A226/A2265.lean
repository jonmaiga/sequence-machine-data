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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A226500: Triangular numbers representable as 3 * x^2.

The programs for A226500, the canonical program `A226500.P8718805761054186493` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226500 has offset 1).

The definition of A226500 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226500.P14993323126110015025

`ogf((3x+3x^2)/(1-99x+99x^2-x^3))`
-/

namespace A226500.P14993323126110015025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 3] [1, -99, 99, -1] n

end

end A226500.P14993323126110015025

namespace A226500

/-- `ogf((3x+3x^2)/(1-99x+99x^2-x^3))` -/
def P14993323126110015025.Spec : Prop :=
  ∀ n, P14993323126110015025.a n = A226500 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14993323126110015025.correct : P14993323126110015025.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A226500, Nat.add_sub_cancel, A226500.P14993323126110015025.a, A226500.P8718805761054186493.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A226500

/-! ## A226500.P12584514751068346831

`floor((49+20*sqrt(6))^n/32)`
-/

namespace A226500.P12584514751068346831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(49 + 20 * Real.sqrt (6 : ℝ)) ^ n / 32⌋

end

end A226500.P12584514751068346831

namespace A226500

/-- `floor((49+20*sqrt(6))^n/32)` -/
def P12584514751068346831.Spec : Prop :=
  ∀ n, P12584514751068346831.a n = A226500 (n + 1)

end A226500

/-! ## A226500.P8718805761054186493

`99*(a(n-1)-a(n-2))+a(n-3)` with `a(0)=0, a(1)=3, a(2)=300`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226500

/-- `99*(a(n-1)-a(n-2))+a(n-3)` -/
def P8718805761054186493.Spec : Prop :=
  ∀ n, P8718805761054186493.a n = A226500 (n + 1)

theorem P8718805761054186493.correct : P8718805761054186493.Spec := by
  intro n
  simp only [A226500, Nat.add_sub_cancel]

end A226500

/-! ## A226500.P2917376942228610896

`3*A108741(n)`
-/

namespace A226500.P2917376942228610896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A108741 n

end

end A226500.P2917376942228610896

namespace A226500

/-- `3*A108741(n)` -/
def P2917376942228610896.Spec : Prop :=
  ∀ n, P2917376942228610896.a n = A226500 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2917376942228610896.correct : P2917376942228610896.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226500] [A226500.P2917376942228610896.a, A226500.P8718805761054186493.a] [A108741, A108741.P11066247329875612269.a]

end A226500

/-! ## A226500.P14635261788205615949

`C(∑[10*a(n-1)-a(n-2)], 2)` with `a(0)=1, a(1)=2, a(2)=22`
-/

namespace A226500.P14635261788205615949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 22] fun n f1 =>
  10 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j).toNat 2

end

end A226500.P14635261788205615949

namespace A226500

/-- `C(∑[10*a(n-1)-a(n-2)], 2)` -/
def P14635261788205615949.Spec : Prop :=
  ∀ n, (P14635261788205615949.a n : ℤ) = A226500 (n + 1)

end A226500

/-! ## A226500.P1511506999263906639

`A173115(n)/8`
-/

namespace A226500.P1511506999263906639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173115 n : ℚ) / 8

end

end A226500.P1511506999263906639

namespace A226500

/-- `A173115(n)/8` -/
def P1511506999263906639.Spec : Prop :=
  ∀ n, P1511506999263906639.a n = (A226500 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1511506999263906639.correct : P1511506999263906639.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226500] [A226500.P1511506999263906639.a, A226500.P8718805761054186493.a] [A173115, A173115.P15177088250404863837.a, A132596, A132596.P16382786537045356623.a]

end A226500

/-! ## A226500.P3093909954045876721

`3*A004189(n)²`
-/

namespace A226500.P3093909954045876721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A004189 n ^ 2

end

end A226500.P3093909954045876721

namespace A226500

/-- `3*A004189(n)²` -/
def P3093909954045876721.Spec : Prop :=
  ∀ n, P3093909954045876721.a n = A226500 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3093909954045876721.correct : P3093909954045876721.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226500] [A226500.P3093909954045876721.a, A226500.P8718805761054186493.a] [A004189, A004189.P15540389601031025057.a]

end A226500

/-! ## A226500.P14918263717567667406

`A122653(n)²/12`
-/

namespace A226500.P14918263717567667406
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122653 n ^ 2 : ℚ) / 12

end

end A226500.P14918263717567667406

namespace A226500

/-- `A122653(n)²/12` -/
def P14918263717567667406.Spec : Prop :=
  ∀ n, P14918263717567667406.a n = (A226500 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14918263717567667406.correct : P14918263717567667406.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226500] [A226500.P14918263717567667406.a, A226500.P8718805761054186493.a] [A122653, A122653.P2879239991648145167.a]

end A226500

/-! ## A226500.P4006132363820407957

`A098297(2*n)/4`
-/

namespace A226500.P4006132363820407957
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098297 (2 * n) : ℚ) / 4

end

end A226500.P4006132363820407957

namespace A226500

/-- `A098297(2*n)/4` -/
def P4006132363820407957.Spec : Prop :=
  ∀ n, P4006132363820407957.a n = (A226500 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4006132363820407957.correct : P4006132363820407957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226500] [A226500.P4006132363820407957.a, A226500.P8718805761054186493.a] [A098297, A098297.P14684059027801318015.a]

end A226500

/-! ## A226500.P236429467588306440

`A132596(2*n)/8`
-/

namespace A226500.P236429467588306440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132596 (2 * n) : ℚ) / 8

end

end A226500.P236429467588306440

namespace A226500

/-- `A132596(2*n)/8` -/
def P236429467588306440.Spec : Prop :=
  ∀ n, P236429467588306440.a n = (A226500 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P236429467588306440.correct : P236429467588306440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226500] [A226500.P236429467588306440.a, A226500.P8718805761054186493.a] [A132596, A132596.P16382786537045356623.a]

end A226500

/-!
# A226502: Let P(k) denote the k-th prime (P(1)=2, P(2)=3 ...); a(n) = P(n+1)P(n+3) - P(n)P(n+2).

The programs for A226502, the canonical program `A226502.P5184286944715152525` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226502 has offset 1).

The definition of A226502 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+2)*A000040(n+4)-A000040(n+1)*A000040(n+3)` (program `A226502.P5184286944715152525`, by `A226502.P5184286944715152525.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A226502.P5184286944715152525

`A000040(n+2)*A000040(n+4)-A000040(n+1)*A000040(n+3)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A226502

/-- `A000040(n+2)*A000040(n+4)-A000040(n+1)*A000040(n+3)` -/
def P5184286944715152525.Spec : Prop :=
  ∀ n, P5184286944715152525.a n = A226502 (n + 1)

theorem P5184286944715152525.correct : P5184286944715152525.Spec := by
  intro n
  simp only [A226502, Nat.add_sub_cancel]

end A226502

/-! ## A226502.P12856387748478537041

`Δ[A090076(1+n)]`
-/

namespace A226502.P12856387748478537041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090076 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P12856387748478537041

namespace A226502

/-- `Δ[A090076(1+n)]` -/
def P12856387748478537041.Spec : Prop :=
  ∀ n, P12856387748478537041.a n = A226502 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12856387748478537041.correct : P12856387748478537041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226502] [A226502.P12856387748478537041.f1, A226502.P12856387748478537041.a, A226502.P5184286944715152525.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A090076, A090076.P13758090141823920472.a]

end A226502

/-! ## A226502.P16526373677403880411

`Δ[record[A090076(A328764(n))]]`
-/

namespace A226502.P16526373677403880411
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090076 (A328764 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P16526373677403880411

namespace A226502

/-- `Δ[record[A090076(A328764(n))]]` -/
def P16526373677403880411.Spec : Prop :=
  ∀ n, P16526373677403880411.a n = A226502 (n + 1)

end A226502

/-! ## A226502.P5587224542078936045

`A090076(n+2)-A090076(n+1)`
-/

namespace A226502.P5587224542078936045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090076 (n + 2) - A090076 (n + 1)

end

end A226502.P5587224542078936045

namespace A226502

/-- `A090076(n+2)-A090076(n+1)` -/
def P5587224542078936045.Spec : Prop :=
  ∀ n, P5587224542078936045.a n = A226502 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5587224542078936045.correct : P5587224542078936045.Spec := by
  intro n
  simp only [A226502, Nat.add_sub_cancel, A226502.P5587224542078936045.a, A226502.P5184286944715152525.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A090076, A090076.P13758090141823920472.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A226502

/-! ## A226502.P14939404746322543655

`Δ[Δ[A007504(n)]*A215848(n+1)]`
-/

namespace A226502.P14939404746322543655
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * A215848 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P14939404746322543655

namespace A226502

/-- `Δ[Δ[A007504(n)]*A215848(n+1)]` -/
def P14939404746322543655.Spec : Prop :=
  ∀ n, P14939404746322543655.a n = A226502 (n + 1)

end A226502

/-! ## A226502.P16735220966508621268

`Δ[A000040(n+1)*A215848(n+1)]`
-/

namespace A226502.P16735220966508621268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A215848 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P16735220966508621268

namespace A226502

/-- `Δ[A000040(n+1)*A215848(n+1)]` -/
def P16735220966508621268.Spec : Prop :=
  ∀ n, P16735220966508621268.a n = A226502 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16735220966508621268.correct : P16735220966508621268.Spec := by
  intro n
  simp only [A226502, Nat.add_sub_cancel, A226502.P16735220966508621268.f1, A226502.P16735220966508621268.a, A226502.P5184286944715152525.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A226502

/-! ## A226502.P15041608554224878215

`Δ[A046301(n+1)/A065091(n+1)]`
-/

namespace A226502.P15041608554224878215
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046301 (n + 1) : ℚ) / (A065091 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P15041608554224878215

namespace A226502

/-- `Δ[A046301(n+1)/A065091(n+1)]` -/
def P15041608554224878215.Spec : Prop :=
  ∀ n, P15041608554224878215.a n = (A226502 (n + 1) : ℚ)

end A226502

/-! ## A226502.P3628561641820164492

`Δ[A000040(n+1)*A045344(n+2)]`
-/

namespace A226502.P3628561641820164492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A045344 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P3628561641820164492

namespace A226502

/-- `Δ[A000040(n+1)*A045344(n+2)]` -/
def P3628561641820164492.Spec : Prop :=
  ∀ n, P3628561641820164492.a n = A226502 (n + 1)

end A226502

/-! ## A226502.P14783935365110460713

`Δ[A000040(n+1)*A065091(n+2)]`
-/

namespace A226502.P14783935365110460713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A065091 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P14783935365110460713

namespace A226502

/-- `Δ[A000040(n+1)*A065091(n+2)]` -/
def P14783935365110460713.Spec : Prop :=
  ∀ n, P14783935365110460713.a n = A226502 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14783935365110460713.correct : P14783935365110460713.Spec := by
  intro n
  simp only [A226502, Nat.add_sub_cancel, A226502.P14783935365110460713.f1, A226502.P14783935365110460713.a, A226502.P5184286944715152525.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A226502

/-! ## A226502.P14299937128151872613

`Δ[A046301(n+1)/A000040(n+2)]`
-/

namespace A226502.P14299937128151872613
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046301 (n + 1) : ℚ) / (A000040 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P14299937128151872613

namespace A226502

/-- `Δ[A046301(n+1)/A000040(n+2)]` -/
def P14299937128151872613.Spec : Prop :=
  ∀ n, P14299937128151872613.a n = (A226502 (n + 1) : ℚ)

end A226502

/-! ## A226502.P11155715708374978118

`Δ[A008578(n+2)*A065091(n+2)]`
-/

namespace A226502.P11155715708374978118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2) * A065091 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P11155715708374978118

namespace A226502

/-- `Δ[A008578(n+2)*A065091(n+2)]` -/
def P11155715708374978118.Spec : Prop :=
  ∀ n, P11155715708374978118.a n = A226502 (n + 1)

end A226502

/-! ## A226502.P7012155501493260877

`Δ[A176098(3+n)]`
-/

namespace A226502.P7012155501493260877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176098 (3 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P7012155501493260877

namespace A226502

/-- `Δ[A176098(3+n)]` -/
def P7012155501493260877.Spec : Prop :=
  ∀ n, P7012155501493260877.a n = A226502 (n + 1)

end A226502

/-! ## A226502.P17357728687586100180

`A176098(n+4)-A176098(n+3)`
-/

namespace A226502.P17357728687586100180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176098 (n + 4) - A176098 (n + 3)

end

end A226502.P17357728687586100180

namespace A226502

/-- `A176098(n+4)-A176098(n+3)` -/
def P17357728687586100180.Spec : Prop :=
  ∀ n, P17357728687586100180.a n = A226502 (n + 1)

end A226502

/-! ## A226502.P14317978464937914258

`Δ[A000040(n+1)*A000040(n+3)]`
-/

namespace A226502.P14317978464937914258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A000040 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P14317978464937914258

namespace A226502

/-- `Δ[A000040(n+1)*A000040(n+3)]` -/
def P14317978464937914258.Spec : Prop :=
  ∀ n, P14317978464937914258.a n = A226502 (n + 1)

/-- Found by the tactic `unfold`. -/
theorem P14317978464937914258.correct : P14317978464937914258.Spec := by
  intro n
  simp only [A226502, Nat.add_sub_cancel, A226502.P14317978464937914258.f1, A226502.P14317978464937914258.a, A226502.P5184286944715152525.a, SequenceMachineLib.memo_apply]

end A226502

/-! ## A226502.P13911379664431317516

`Δ[lcm(A014692(n+1)+n, A000040(n+3))]`
-/

namespace A226502.P13911379664431317516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A014692 (n + 1) + (n : ℤ)) (A000040 (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A226502.P13911379664431317516

namespace A226502

/-- `Δ[lcm(A014692(n+1)+n, A000040(n+3))]` -/
def P13911379664431317516.Spec : Prop :=
  ∀ n, P13911379664431317516.a n = A226502 (n + 1)

end A226502

/-! ## A226502.P8359594142887520589

`Δ[(A040976(n+1)+2)*A182986(n+4)]`
-/

namespace A226502.P8359594142887520589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A040976 (n + 1) + 2) * A182986 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P8359594142887520589

namespace A226502

/-- `Δ[(A040976(n+1)+2)*A182986(n+4)]` -/
def P8359594142887520589.Spec : Prop :=
  ∀ n, P8359594142887520589.a n = A226502 (n + 1)

end A226502

/-! ## A226502.P11746785325188576408

`Δ[record[A006530(n+2)]*A182986(n+4)]`
-/

namespace A226502.P11746785325188576408
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) * A182986 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P11746785325188576408

namespace A226502

/-- `Δ[record[A006530(n+2)]*A182986(n+4)]` -/
def P11746785325188576408.Spec : Prop :=
  ∀ n, P11746785325188576408.a n = A226502 (n + 1)

end A226502

/-! ## A226502.P1904555737825769670

`Δ[A333747(2*(n+1))]`
-/

namespace A226502.P1904555737825769670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333747 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P1904555737825769670

namespace A226502

/-- `Δ[A333747(2*(n+1))]` -/
def P1904555737825769670.Spec : Prop :=
  ∀ n, P1904555737825769670.a n = A226502 (n + 1)

end A226502

/-! ## A226502.P7263686430942160810

`Δ[A065091(n+2)*A134735(2*n+1)]`
-/

namespace A226502.P7263686430942160810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 2) * A134735 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P7263686430942160810

namespace A226502

/-- `Δ[A065091(n+2)*A134735(2*n+1)]` -/
def P7263686430942160810.Spec : Prop :=
  ∀ n, P7263686430942160810.a n = A226502 (n + 1)

end A226502

/-! ## A226502.P15273448138713813239

`Δ[A045344(n+2)*A219606(2*(n+1))]`
-/

namespace A226502.P15273448138713813239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 2) * A219606 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226502.P15273448138713813239

namespace A226502

/-- `Δ[A045344(n+2)*A219606(2*(n+1))]` -/
def P15273448138713813239.Spec : Prop :=
  ∀ n, P15273448138713813239.a n = A226502 (n + 1)

end A226502

/-!
# A226503: Expansion of g.f. x*(1+x+x^2)/(1-x^3-x^5).

The programs for A226503, the canonical program `A226503.P6802993546341272059` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226503 has offset 1).

The definition of A226503 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x+x^2)/(1-x^3-x^5))` (program `A226503.P6802993546341272059`, by `A226503.P6802993546341272059.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A226503.P4193333724567210838

`a(n-3)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A226503.P4193333724567210838
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n a =>
  a (n - 3) + a (n - 5)

end

end A226503.P4193333724567210838

namespace A226503

/-- `a(n-3)+a(n-5)` -/
def P4193333724567210838.Spec : Prop :=
  ∀ n, (P4193333724567210838.a n : ℤ) = A226503 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4193333724567210838.correct : P4193333724567210838.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A226503, Nat.add_sub_cancel, A226503.P4193333724567210838.a, A226503.P6802993546341272059.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A226503

/-! ## A226503.P6802993546341272059

`ogf((1+x+x^2)/(1-x^3-x^5))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226503

/-- `ogf((1+x+x^2)/(1-x^3-x^5))` -/
def P6802993546341272059.Spec : Prop :=
  ∀ n, P6802993546341272059.a n = A226503 (n + 1)

theorem P6802993546341272059.correct : P6802993546341272059.Spec := by
  intro n
  simp only [A226503, Nat.add_sub_cancel]

end A226503

/-! ## A226503.P5065893531641796101

`A052920(n+3)+A052920(n+4)-A052920(n+1)`
-/

namespace A226503.P5065893531641796101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (n + 3) + (A052920 (n + 4) - A052920 (n + 1))

end

end A226503.P5065893531641796101

namespace A226503

/-- `A052920(n+3)+A052920(n+4)-A052920(n+1)` -/
def P5065893531641796101.Spec : Prop :=
  ∀ n, P5065893531641796101.a n = A226503 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5065893531641796101.correct : P5065893531641796101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226503] [A226503.P5065893531641796101.a, A226503.P6802993546341272059.a] [A052920, A052920.P10176569915456252614.a]

end A226503

/-! ## A226503.P8957539964747677681

`A052920(n+9)-2*A052920(n+1)`
-/

namespace A226503.P8957539964747677681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (n + 9) - 2 * A052920 (n + 1)

end

end A226503.P8957539964747677681

namespace A226503

/-- `A052920(n+9)-2*A052920(n+1)` -/
def P8957539964747677681.Spec : Prop :=
  ∀ n, P8957539964747677681.a n = A226503 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8957539964747677681.correct : P8957539964747677681.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226503] [A226503.P8957539964747677681.a, A226503.P6802993546341272059.a] [A052920, A052920.P10176569915456252614.a]

end A226503

/-! ## A226503.P3911521380552626354

`A052920(n+9)-A005843(A052920(n+1))`
-/

namespace A226503.P3911521380552626354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (n + 9) - A005843 (A052920 (n + 1)).toNat

end

end A226503.P3911521380552626354

namespace A226503

/-- `A052920(n+9)-A005843(A052920(n+1))` -/
def P3911521380552626354.Spec : Prop :=
  ∀ n, P3911521380552626354.a n = A226503 (n + 1)

end A226503

/-!
# A226504: Irregular triangle read by rows: T(n,k) = number of set partitions of [1..n] with dimension k.

The programs for A226504, there is no canonical definition to state claims against.
-/

/-! ## A226504.P7373173030858967870

`xor(A033665(A125800(n)), A125810(n))`
-/

namespace A226504.P7373173030858967870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A033665 (A125800 n).toNat) (A125810 n)

end

end A226504.P7373173030858967870

/-! ## A226504.P3690392631097481446

`A125810(n)+Δ[A102683(A066827(n+1))]`
-/

namespace A226504.P3690392631097481446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102683 (A066827 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125810 n + (f1 (n + 1) - f1 n)

end

end A226504.P3690392631097481446

/-! ## A226504.P10112085775922498865

`xor(A125810(n), A185284(A016777(n)))`
-/

namespace A226504.P10112085775922498865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A125810 n) (A185284 (A016777 n).toNat)

end

end A226504.P10112085775922498865

/-! ## A226504.P6421516203897413933

`A125810(n)+A074290(A022176(n))`
-/

namespace A226504.P6421516203897413933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125810 n + A074290 (A022176 n).toNat

end

end A226504.P6421516203897413933

/-! ## A226504.P6243103316671616336

`A185238(A125811(n))+A125810(n)`
-/

namespace A226504.P6243103316671616336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185238 (A125811 n).toNat + A125810 n

end

end A226504.P6243103316671616336

/-!
# A226506: a(n) = B(n+2)-3*B(n+1)+B(n), where B(i) are the Bell numbers A000110.

The programs for A226506, the canonical program `A226506.P17368114396451298817` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226506 has offset 0).

The definition of A226506 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226506.P17368114396451298817

`A000110(n+2)-3*A000110(n+1)+A000110(n)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A226506

/-- `A000110(n+2)-3*A000110(n+1)+A000110(n)` -/
def P17368114396451298817.Spec : Prop :=
  ∀ n, P17368114396451298817.a n = A226506 n

theorem P17368114396451298817.correct : P17368114396451298817.Spec := by
  intro n
  simp only [A226506]

end A226506

/-! ## A226506.P15361349212262158264

`2*A003128(n)`
-/

namespace A226506.P15361349212262158264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003128 n

end

end A226506.P15361349212262158264

namespace A226506

/-- `2*A003128(n)` -/
def P15361349212262158264.Spec : Prop :=
  ∀ n, P15361349212262158264.a n = A226506 n

end A226506

/-! ## A226506.P9538532551090500186

`A011965(n)-A011972(∑[n])`
-/

namespace A226506.P9538532551090500186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011965 n - A011972 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A226506.P9538532551090500186

namespace A226506

/-- `A011965(n)-A011972(∑[n])` -/
def P9538532551090500186.Spec : Prop :=
  ∀ n, P9538532551090500186.a n = A226506 n

end A226506

/-! ## A226506.P6979660161291619119

`A011965(n)-A123346(∑[n])`
-/

namespace A226506.P6979660161291619119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011965 n - A123346 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A226506.P6979660161291619119

namespace A226506

/-- `A011965(n)-A123346(∑[n])` -/
def P6979660161291619119.Spec : Prop :=
  ∀ n, P6979660161291619119.a n = A226506 n

end A226506

/-! ## A226506.P5417351433753670996

`A033452(n)-Δ[A000110(n)]`
-/

namespace A226506.P5417351433753670996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033452 n - (f1 (n + 1) - f1 n)

end

end A226506.P5417351433753670996

namespace A226506

/-- `A033452(n)-Δ[A000110(n)]` -/
def P5417351433753670996.Spec : Prop :=
  ∀ n, P5417351433753670996.a n = A226506 n

/-- Found by the tactic `unfold_references`. -/
theorem P5417351433753670996.correct : P5417351433753670996.Spec := by
  intro n
  simp only [A226506, Nat.add_sub_cancel, A226506.P5417351433753670996.f1, A226506.P5417351433753670996.a, A226506.P17368114396451298817.a, A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A033452, A033452.P9141642302586145014.a, A005493, A005493.P6615084071079212933.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A226506

/-! ## A226506.P461744993558184760

`A011965(n)-A000110(n+1)`
-/

namespace A226506.P461744993558184760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011965 n - A000110 (n + 1)

end

end A226506.P461744993558184760

namespace A226506

/-- `A011965(n)-A000110(n+1)` -/
def P461744993558184760.Spec : Prop :=
  ∀ n, P461744993558184760.a n = A226506 n

/-- Found by the tactic `unfold_references`. -/
theorem P461744993558184760.correct : P461744993558184760.Spec := by
  intro n
  simp only [A226506, Nat.add_sub_cancel, A226506.P461744993558184760.a, A226506.P17368114396451298817.a, A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A011965, A011965.P8547025389972646122.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A226506

/-! ## A226506.P15890833907527406687

`2*(A033452(n)-A059606(n))`
-/

namespace A226506.P15890833907527406687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A033452 n - A059606 n)

end

end A226506.P15890833907527406687

namespace A226506

/-- `2*(A033452(n)-A059606(n))` -/
def P15890833907527406687.Spec : Prop :=
  ∀ n, P15890833907527406687.a n = A226506 n

end A226506

/-! ## A226506.P15691498587664266370

`2*(A005493(n)-A087648(n))`
-/

namespace A226506.P15691498587664266370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A005493 n - A087648 n)

end

end A226506.P15691498587664266370

namespace A226506

/-- `2*(A005493(n)-A087648(n))` -/
def P15691498587664266370.Spec : Prop :=
  ∀ n, P15691498587664266370.a n = A226506 n

end A226506

/-! ## A226506.P11444871102841212026

`2*(A011965(n)-A087649(n))`
-/

namespace A226506.P11444871102841212026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A011965 n - A087649 n)

end

end A226506.P11444871102841212026

namespace A226506

/-- `2*(A011965(n)-A087649(n))` -/
def P11444871102841212026.Spec : Prop :=
  ∀ n, P11444871102841212026.a n = A226506 n

end A226506

/-! ## A226506.P3409890135062361349

`A011965(n)-abs(A292935(n+1))`
-/

namespace A226506.P3409890135062361349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011965 n - |A292935 (n + 1)|

end

end A226506.P3409890135062361349

namespace A226506

/-- `A011965(n)-abs(A292935(n+1))` -/
def P3409890135062361349.Spec : Prop :=
  ∀ n, P3409890135062361349.a n = A226506 n

end A226506

/-!
# A226507: 4*B(n+4) - (4*n+15)*B(n+3) + (n^2+8*n+9)*B(n+2) - (4*n+3)*B(n+1) + n*B(n), where B(i) are the Bell numbers A000110.

The programs for A226507, there is no canonical definition to state claims against.
-/

/-! ## A226507.P17405776805300355157

`A384348(A284917(n+1))-A284917(n+1)`
-/

namespace A226507.P17405776805300355157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384348 (A284917 (n + 1)).toNat - A284917 (n + 1)

end

end A226507.P17405776805300355157

/-! ## A226507.P714638669865163142

`A344909(a(n-1))` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=16`
-/

namespace A226507.P714638669865163142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 1, 16] fun n a =>
  A344909 (a (n - 1)).toNat

end

end A226507.P714638669865163142

/-!
# A226508: a(n) = Sum_{i=3^n..3^(n+1)-1} i.

The programs for A226508, the canonical program `A226508.P2488306448155794579` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226508 has offset 0).

The definition of A226508 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[3^(n+1)-1-3^n, #+3^n]` (program `A226508.P2488306448155794579`, by `A226508.P2488306448155794579.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A226508.P1442907896871372154

`ogf((3-3x)/(1-12x+27x^2))`
-/

namespace A226508.P1442907896871372154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -3] [1, -12, 27] n

end

end A226508.P1442907896871372154

namespace A226508

/-- `ogf((3-3x)/(1-12x+27x^2))` -/
def P1442907896871372154.Spec : Prop :=
  ∀ n, P1442907896871372154.a n = A226508 n

end A226508

/-! ## A226508.P14049844174515591838

`3^(n-1)*(4*3^(n+1)-3)`
-/

namespace A226508.P14049844174515591838
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((4 * 3 ^ (n + 1) : ℤ) - 3 : ℚ)

end

end A226508.P14049844174515591838

namespace A226508

/-- `3^(n-1)*(4*3^(n+1)-3)` -/
def P14049844174515591838.Spec : Prop :=
  ∀ n, P14049844174515591838.a n = (A226508 n : ℚ)

end A226508

/-! ## A226508.P2921338441337654994

`12*a(n-1)-27*a(n-2)` with `a(0)=3, a(1)=33`
-/

namespace A226508.P2921338441337654994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 33] fun n a =>
  12 * a (n - 1) - 27 * a (n - 2)

end

end A226508.P2921338441337654994

namespace A226508

/-- `12*a(n-1)-27*a(n-2)` -/
def P2921338441337654994.Spec : Prop :=
  ∀ n, P2921338441337654994.a n = A226508 n

end A226508

/-! ## A226508.P2488306448155794579

`∑{#}[3^(n+1)-1-3^n, #+3^n]`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226508

/-- `∑{#}[3^(n+1)-1-3^n, #+3^n]` -/
def P2488306448155794579.Spec : Prop :=
  ∀ n, (P2488306448155794579.a n : ℤ) = A226508 n

theorem P2488306448155794579.correct : P2488306448155794579.Spec := by
  intro n
  simp only [A226508]

end A226508

/-! ## A226508.P16358088973065324939

`lcm(4*3^n-1, 3^n)`
-/

namespace A226508.P16358088973065324939
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((4 * 3 ^ n : ℤ) - 1) (3 ^ n : ℤ)

end

end A226508.P16358088973065324939

namespace A226508

/-- `lcm(4*3^n-1, 3^n)` -/
def P16358088973065324939.Spec : Prop :=
  ∀ n, (P16358088973065324939.a n : ℤ) = A226508 n

end A226508

/-! ## A226508.P14602442224607673257

`or(1, Δ[3^n*floor(3^n/2)])`
-/

namespace A226508.P14602442224607673257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * ⌊(3 ^ n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (n + 1) - f1 n)

end

end A226508.P14602442224607673257

namespace A226508

/-- `or(1, Δ[3^n*floor(3^n/2)])` -/
def P14602442224607673257.Spec : Prop :=
  ∀ n, P14602442224607673257.a n = A226508 n

end A226508

/-! ## A226508.P2487410918098239092

`Δ[A026121(n)]`
-/

namespace A226508.P2487410918098239092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026121 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226508.P2487410918098239092

namespace A226508

/-- `Δ[A026121(n)]` -/
def P2487410918098239092.Spec : Prop :=
  ∀ n, P2487410918098239092.a n = A226508 n

end A226508

/-! ## A226508.P5930388310060724709

`Δ[A167993(Δ[n²])]`
-/

namespace A226508.P5930388310060724709
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167993 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226508.P5930388310060724709

namespace A226508

/-- `Δ[A167993(Δ[n²])]` -/
def P5930388310060724709.Spec : Prop :=
  ∀ n, P5930388310060724709.a n = A226508 n

end A226508

/-! ## A226508.P4451066160998020135

`Δ[3^n*A003462(n)]`
-/

namespace A226508.P4451066160998020135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A003462 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226508.P4451066160998020135

namespace A226508

/-- `Δ[3^n*A003462(n)]` -/
def P4451066160998020135.Spec : Prop :=
  ∀ n, P4451066160998020135.a n = A226508 n

end A226508

/-! ## A226508.P12609950323729930174

`Δ[lcm(3^n, A029858(n+1))]`
-/

namespace A226508.P12609950323729930174
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (3 ^ n : ℤ) (A029858 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A226508.P12609950323729930174

namespace A226508

/-- `Δ[lcm(3^n, A029858(n+1))]` -/
def P12609950323729930174.Spec : Prop :=
  ∀ n, P12609950323729930174.a n = A226508 n

end A226508

/-! ## A226508.P5477634849373767381

`Δ[A000244(n)+9*a(n-1)]` with `a(0)=0`
-/

namespace A226508.P5477634849373767381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A000244 n + 9 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226508.P5477634849373767381

namespace A226508

/-- `Δ[A000244(n)+9*a(n-1)]` -/
def P5477634849373767381.Spec : Prop :=
  ∀ n, P5477634849373767381.a n = A226508 n

end A226508

/-! ## A226508.P5331592205457372041

`A008776(n)²-A000244(n)`
-/

namespace A226508.P5331592205457372041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008776 n ^ 2 - A000244 n

end

end A226508.P5331592205457372041

namespace A226508

/-- `A008776(n)²-A000244(n)` -/
def P5331592205457372041.Spec : Prop :=
  ∀ n, P5331592205457372041.a n = A226508 n

end A226508

/-! ## A226508.P9014399241458098261

`A026121(n+1)-A026121(n)`
-/

namespace A226508.P9014399241458098261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026121 (n + 1) - A026121 n

end

end A226508.P9014399241458098261

namespace A226508

/-- `A026121(n+1)-A026121(n)` -/
def P9014399241458098261.Spec : Prop :=
  ∀ n, P9014399241458098261.a n = A226508 n

end A226508

/-! ## A226508.P8118630826131806452

`A171498(2*n)-A024023(n)`
-/

namespace A226508.P8118630826131806452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171498 (2 * n) - A024023 n

end

end A226508.P8118630826131806452

namespace A226508

/-- `A171498(2*n)-A024023(n)` -/
def P8118630826131806452.Spec : Prop :=
  ∀ n, P8118630826131806452.a n = A226508 n

end A226508

/-! ## A226508.P7872006310494109600

`A199108(2*n)-A034472(n)`
-/

namespace A226508.P7872006310494109600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199108 (2 * n) - A034472 n

end

end A226508.P7872006310494109600

namespace A226508

/-- `A199108(2*n)-A034472(n)` -/
def P7872006310494109600.Spec : Prop :=
  ∀ n, P7872006310494109600.a n = A226508 n

end A226508

/-! ## A226508.P2694316756448557059

`Δ[Δ[A261547(n)]*A261547(n)]`
-/

namespace A226508.P2694316756448557059
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261547 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * A261547 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226508.P2694316756448557059

namespace A226508

/-- `Δ[Δ[A261547(n)]*A261547(n)]` -/
def P2694316756448557059.Spec : Prop :=
  ∀ n, P2694316756448557059.a n = A226508 n

end A226508

/-! ## A226508.P8138789008391132941

`Δ[(A007051(n)-1)*A000244(n)]`
-/

namespace A226508.P8138789008391132941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007051 n - 1) * A000244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226508.P8138789008391132941

namespace A226508

/-- `Δ[(A007051(n)-1)*A000244(n)]` -/
def P8138789008391132941.Spec : Prop :=
  ∀ n, P8138789008391132941.a n = A226508 n

end A226508

/-! ## A226508.P133269271658118986

`Δ[A007051(2*n)-A007051(n)]`
-/

namespace A226508.P133269271658118986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 (2 * n) - A007051 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226508.P133269271658118986

namespace A226508

/-- `Δ[A007051(2*n)-A007051(n)]` -/
def P133269271658118986.Spec : Prop :=
  ∀ n, P133269271658118986.a n = A226508 n

end A226508

/-! ## A226508.P4683046891782978132

`Δ[A115098(2*n)-A115098(n)]`
-/

namespace A226508.P4683046891782978132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115098 (2 * n) - A115098 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A226508.P4683046891782978132

namespace A226508

/-- `Δ[A115098(2*n)-A115098(n)]` -/
def P4683046891782978132.Spec : Prop :=
  ∀ n, P4683046891782978132.a n = A226508 n

end A226508

/-! ## A226508.P5453225804060743532

`A003946(2*n+1)-A000244(n)`
-/

namespace A226508.P5453225804060743532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003946 (2 * n + 1) - A000244 n

end

end A226508.P5453225804060743532

namespace A226508

/-- `A003946(2*n+1)-A000244(n)` -/
def P5453225804060743532.Spec : Prop :=
  ∀ n, P5453225804060743532.a n = A226508 n

end A226508

/-!
# A226509: Expansion of (3-2*x)/(1-x-x^3)+x/(1-x)^2+x/(1-x^2).

The programs for A226509, the canonical program `A226509.P15011569521375733557` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226509 has offset 0).

The definition of A226509 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((3-6x+8x^3-9x^4+4x^5)/(1-3x+2x^2+x^3-x^4+x^5-2x^6+x^7))` (program `A226509.P15011569521375733557`, by `A226509.P15011569521375733557.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A226509.P15011569521375733557

`ogf((3-6x+8x^3-9x^4+4x^5)/(1-3x+2x^2+x^3-x^4+x^5-2x^6+x^7))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226509

/-- `ogf((3-6x+8x^3-9x^4+4x^5)/(1-3x+2x^2+x^3-x^4+x^5-2x^6+x^7))` -/
def P15011569521375733557.Spec : Prop :=
  ∀ n, P15011569521375733557.a n = A226509 n

theorem P15011569521375733557.correct : P15011569521375733557.Spec := by
  intro n
  simp only [A226509]

end A226509

/-! ## A226509.P18062267083615520086

`or(A137726(abs(1-n)+1), A278105(n+1))`
-/

namespace A226509.P18062267083615520086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A137726 (|1 - (n : ℤ)| + 1).toNat) (A278105 (n + 1))

end

end A226509.P18062267083615520086

namespace A226509

/-- `or(A137726(abs(1-n)+1), A278105(n+1))` -/
def P18062267083615520086.Spec : Prop :=
  ∀ n, P18062267083615520086.a n = A226509 n

end A226509

/-! ## A226509.P5444790229536301618

`A001609(A028310(n))+2*A065033(n)`
-/

namespace A226509.P5444790229536301618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001609 (A028310 n).toNat + 2 * A065033 n

end

end A226509.P5444790229536301618

namespace A226509

/-- `A001609(A028310(n))+2*A065033(n)` -/
def P5444790229536301618.Spec : Prop :=
  ∀ n, P5444790229536301618.a n = A226509 n

end A226509

/-! ## A226509.P4613570356448926472

`or(A093709(n), A137726(A233583(n+1)))`
-/

namespace A226509.P4613570356448926472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A093709 n) (A137726 (A233583 (n + 1)).toNat)

end

end A226509.P4613570356448926472

namespace A226509

/-- `or(A093709(n), A137726(A233583(n+1)))` -/
def P4613570356448926472.Spec : Prop :=
  ∀ n, P4613570356448926472.a n = A226509 n

end A226509

/-! ## A226509.P555519745495505241

`A137726(or(n, A036987(n)))+A278105(n+1)^n`
-/

namespace A226509.P555519745495505241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137726 (Int.lor (n : ℤ) (A036987 n)).toNat + A278105 (n + 1) ^ n

end

end A226509.P555519745495505241

namespace A226509

/-- `A137726(or(n, A036987(n)))+A278105(n+1)^n` -/
def P555519745495505241.Spec : Prop :=
  ∀ n, P555519745495505241.a n = A226509 n

end A226509

/-! ## A226509.P17464682606404557523

`A005843(A065033(n))+A001609(A028310(n))`
-/

namespace A226509.P17464682606404557523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A065033 n).toNat + A001609 (A028310 n).toNat

end

end A226509.P17464682606404557523

namespace A226509

/-- `A005843(A065033(n))+A001609(A028310(n))` -/
def P17464682606404557523.Spec : Prop :=
  ∀ n, P17464682606404557523.a n = A226509 n

end A226509

/-! ## A226509.P5049768831058999491

`A199881(A057944(n))+A137726(A233583(n+1))`
-/

namespace A226509.P5049768831058999491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199881 (A057944 n).toNat + A137726 (A233583 (n + 1)).toNat

end

end A226509.P5049768831058999491

namespace A226509

/-- `A199881(A057944(n))+A137726(A233583(n+1))` -/
def P5049768831058999491.Spec : Prop :=
  ∀ n, P5049768831058999491.a n = A226509 n

end A226509

/-! ## A226509.P17159663242244505193

`A199881(C(n, 2))+A137726(A233583(n+1))`
-/

namespace A226509.P17159663242244505193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199881 (Nat.choose n 2) + A137726 (A233583 (n + 1)).toNat

end

end A226509.P17159663242244505193

namespace A226509

/-- `A199881(C(n, 2))+A137726(A233583(n+1))` -/
def P17159663242244505193.Spec : Prop :=
  ∀ n, P17159663242244505193.a n = A226509 n

end A226509

/-!
# A226510: Number of extended RNA secondary structures of size n according to the zu Siederdissen et al. (2011) model.

The programs for A226510, there is no canonical definition to state claims against.
-/

/-! ## A226510.P6179516981905973200

`A316964(A304787(n))`
-/

namespace A226510.P6179516981905973200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316964 (A304787 n).toNat

end

end A226510.P6179516981905973200

/-! ## A226510.P3619035789262102482

`A304787(n)-A014707(A071723(n))`
-/

namespace A226510.P3619035789262102482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304787 n - A014707 (A071723 n).toNat

end

end A226510.P3619035789262102482

/-! ## A226510.P3214171172784143917

`A304787(n)-A323170(A174687(n))`
-/

namespace A226510.P3214171172784143917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304787 n - A323170 (A174687 n).toNat

end

end A226510.P3214171172784143917

/-! ## A226510.P6316527720758505155

`A304787(n)-A014707(∑{d}[n+1, A191528(#²)])`
-/

namespace A226510.P6316527720758505155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304787 n - A014707 (∑ d ∈ Nat.divisors (f1 n), A191528 (d ^ 2)).toNat

end

end A226510.P6316527720758505155

/-!
# A226511: a(n) = 3*(5^n-3^n)/2.

The programs for A226511, the canonical program `A226511.P11154515553051184958` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226511 has offset 0).

The definition of A226511 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*(5^n-3^n)/2` (program `A226511.P17847952711189785253`, by `A226511.P17847952711189785253.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A226511.P4986536134695300253

`ogf(3x/(1-8x+15x^2))`
-/

namespace A226511.P4986536134695300253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3] [1, -8, 15] n

end

end A226511.P4986536134695300253

namespace A226511

/-- `ogf(3x/(1-8x+15x^2))` -/
def P4986536134695300253.Spec : Prop :=
  ∀ n, P4986536134695300253.a n = A226511 n

/-- Found by the tactic `generating_function`. -/
theorem P4986536134695300253.correct : P4986536134695300253.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A226511, Nat.add_sub_cancel, A226511.P4986536134695300253.a, A226511.P11154515553051184958.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A226511

/-! ## A226511.P3472848838477460391

`3/2*(5^n-3^n)`
-/

namespace A226511.P3472848838477460391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 2 * ((5 ^ n : ℤ) - (3 ^ n : ℤ) : ℚ)

end

end A226511.P3472848838477460391

namespace A226511

/-- `3/2*(5^n-3^n)` -/
def P3472848838477460391.Spec : Prop :=
  ∀ n, P3472848838477460391.a n = (A226511 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P3472848838477460391.correct : P3472848838477460391.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A226511, Nat.add_sub_cancel, A226511.P3472848838477460391.a, A226511.P11154515553051184958.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A226511, Nat.add_sub_cancel, A226511.P3472848838477460391.a, A226511.P11154515553051184958.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A226511

/-! ## A226511.P17847952711189785253

`3*(5^n-3^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A226511.P17847952711189785253
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * ((5 ^ n : ℤ) - (3 ^ n : ℤ)) : ℚ) / 2

end

end A226511.P17847952711189785253

namespace A226511

/-- `3*(5^n-3^n)/2` -/
def P17847952711189785253.Spec : Prop :=
  ∀ n, P17847952711189785253.a n = (A226511 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17847952711189785253.correct : P17847952711189785253.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A226511, Nat.add_sub_cancel, A226511.P17847952711189785253.a, A226511.P11154515553051184958.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A226511, Nat.add_sub_cancel, A226511.P17847952711189785253.a, A226511.P11154515553051184958.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A226511

/-! ## A226511.P11154515553051184958

`8*a(n-1)-15*a(n-2)` with `a(0)=0, a(1)=3`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226511

/-- `8*a(n-1)-15*a(n-2)` -/
def P11154515553051184958.Spec : Prop :=
  ∀ n, P11154515553051184958.a n = A226511 n

theorem P11154515553051184958.correct : P11154515553051184958.Spec := by
  intro n
  simp only [A226511]

end A226511

/-! ## A226511.P12754274160999863278

`3^n+5*a(n-1)` with `a(0)=0`
-/

namespace A226511.P12754274160999863278
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  3 ^ n + 5 * a (n - 1)

end

end A226511.P12754274160999863278

namespace A226511

/-- `3^n+5*a(n-1)` -/
def P12754274160999863278.Spec : Prop :=
  ∀ n, (P12754274160999863278.a n : ℤ) = A226511 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12754274160999863278.correct : P12754274160999863278.Spec := by
  sequence_tactic Tactics.keepers_merged [A226511] [A226511.P12754274160999863278.a, A226511.P11154515553051184958.a] []

end A226511

/-! ## A226511.P14779885527638536969

`lcm(3, (5^n-3^n)/2)`
-/

namespace A226511.P14779885527638536969
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (SequenceMachineLib.roundAway (((5 ^ n : ℤ) - (3 ^ n : ℤ) : ℚ) / 2))

end

end A226511.P14779885527638536969

namespace A226511

/-- `lcm(3, (5^n-3^n)/2)` -/
def P14779885527638536969.Spec : Prop :=
  ∀ n, (P14779885527638536969.a n : ℤ) = A226511 n

end A226511

/-! ## A226511.P17401142613648030189

`lcm(5, a(n-1))+3^n` with `a(0)=0`
-/

namespace A226511.P17401142613648030189
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lcm 5 (a (n - 1)) + 3 ^ n

end

end A226511.P17401142613648030189

namespace A226511

/-- `lcm(5, a(n-1))+3^n` -/
def P17401142613648030189.Spec : Prop :=
  ∀ n, (P17401142613648030189.a n : ℤ) = A226511 n

end A226511

/-! ## A226511.P8804479207265665053

`∑{#}[n-1, 3^(#+1)*2^(n-(#+1))*C(n, #)]`
-/

namespace A226511.P8804479207265665053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (3 ^ (k + 1) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (k + 1 : ℤ) : ℤ) * (Nat.choose n k : ℚ)

end

end A226511.P8804479207265665053

namespace A226511

/-- `∑{#}[n-1, 3^(#+1)*2^(n-(#+1))*C(n, #)]` -/
def P8804479207265665053.Spec : Prop :=
  ∀ n, P8804479207265665053.a n = (A226511 n : ℚ)

end A226511

/-! ## A226511.P10083568516622943126

`∑[A003948(n)-3^n]`
-/

namespace A226511.P10083568516622943126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003948 n - (3 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A226511.P10083568516622943126

namespace A226511

/-- `∑[A003948(n)-3^n]` -/
def P10083568516622943126.Spec : Prop :=
  ∀ n, P10083568516622943126.a n = A226511 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10083568516622943126.correct : P10083568516622943126.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226511] [A226511.P10083568516622943126.f1, A226511.P10083568516622943126.a, A226511.P11154515553051184958.a] [A003948, A003948.P15387316857930907099.a]

end A226511

/-! ## A226511.P347883277670673021

`A057651(n)-∑[3*a(n-1)]` with `a(0)=1`
-/

namespace A226511.P347883277670673021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057651 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A226511.P347883277670673021

namespace A226511

/-- `A057651(n)-∑[3*a(n-1)]` -/
def P347883277670673021.Spec : Prop :=
  ∀ n, P347883277670673021.a n = A226511 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P347883277670673021.correct : P347883277670673021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226511] [A226511.P347883277670673021.f1, A226511.P347883277670673021.a, A226511.P11154515553051184958.a] [A057651, A057651.P11740344156154487793.a]

end A226511

/-! ## A226511.P5277842391666801820

`A024023(n)+5*a(n-1)+1` with `a(0)=0`
-/

namespace A226511.P5277842391666801820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A024023 n + (5 * a (n - 1) + 1)

end

end A226511.P5277842391666801820

namespace A226511

/-- `A024023(n)+5*a(n-1)+1` -/
def P5277842391666801820.Spec : Prop :=
  ∀ n, P5277842391666801820.a n = A226511 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5277842391666801820.correct : P5277842391666801820.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226511] [A226511.P5277842391666801820.a, A226511.P11154515553051184958.a] [A024023, A024023.P3457506902639293536.a]

end A226511

/-! ## A226511.P6544353059630092725

`A005059(n)+A005058(n)`
-/

namespace A226511.P6544353059630092725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005059 n + A005058 n

end

end A226511.P6544353059630092725

namespace A226511

/-- `A005059(n)+A005058(n)` -/
def P6544353059630092725.Spec : Prop :=
  ∀ n, P6544353059630092725.a n = A226511 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6544353059630092725.correct : P6544353059630092725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226511] [A226511.P6544353059630092725.a, A226511.P11154515553051184958.a] [A005058, A005058.P12301898712341759211.a, A005059, A005059.P6285211703840618083.a]

end A226511

/-! ## A226511.P11293641706464032105

`A005059(n)+Δ[A007798(n)]`
-/

namespace A226511.P11293641706464032105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007798 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005059 n + (f1 (n + 1) - f1 n)

end

end A226511.P11293641706464032105

namespace A226511

/-- `A005059(n)+Δ[A007798(n)]` -/
def P11293641706464032105.Spec : Prop :=
  ∀ n, P11293641706464032105.a n = A226511 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11293641706464032105.correct : P11293641706464032105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226511] [A226511.P11293641706464032105.f1, A226511.P11293641706464032105.a, A226511.P11154515553051184958.a] [A005059, A005059.P6285211703840618083.a, A007798, A007798.P3646928430632063612.a]

end A226511

/-! ## A226511.P2566422657117042500

`A007798(n+1)+A003463(n)`
-/

namespace A226511.P2566422657117042500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007798 (n + 1) + A003463 n

end

end A226511.P2566422657117042500

namespace A226511

/-- `A007798(n+1)+A003463(n)` -/
def P2566422657117042500.Spec : Prop :=
  ∀ n, P2566422657117042500.a n = A226511 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2566422657117042500.correct : P2566422657117042500.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226511] [A226511.P2566422657117042500.a, A226511.P11154515553051184958.a] [A003463, A003463.P9179413395597355560.a, A007798, A007798.P3646928430632063612.a]

end A226511

/-! ## A226511.P9641441062801067116

`A199213(n)-A007051(n+1)`
-/

namespace A226511.P9641441062801067116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199213 n - A007051 (n + 1)

end

end A226511.P9641441062801067116

namespace A226511

/-- `A199213(n)-A007051(n+1)` -/
def P9641441062801067116.Spec : Prop :=
  ∀ n, P9641441062801067116.a n = A226511 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9641441062801067116.correct : P9641441062801067116.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226511] [A226511.P9641441062801067116.a, A226511.P11154515553051184958.a] [A007051, A007051.P7538091996316338365.a, A199213, A199213.P2741960896931320341.a]

end A226511

/-! ## A226511.P10446497928746216591

`Δ[A000351(n)]-A081186(n+1)`
-/

namespace A226511.P10446497928746216591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A081186 (n + 1)

end

end A226511.P10446497928746216591

namespace A226511

/-- `Δ[A000351(n)]-A081186(n+1)` -/
def P10446497928746216591.Spec : Prop :=
  ∀ n, P10446497928746216591.a n = A226511 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10446497928746216591.correct : P10446497928746216591.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226511] [A226511.P10446497928746216591.f1, A226511.P10446497928746216591.a, A226511.P11154515553051184958.a] [A000351, A000351.P3157381177678935815.a, A081186, A081186.P6048156065260451589.a]

end A226511

/-! ## A226511.P11748280481410593178

`Δ[A034474(n)]-A081186(n+1)`
-/

namespace A226511.P11748280481410593178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034474 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A081186 (n + 1)

end

end A226511.P11748280481410593178

namespace A226511

/-- `Δ[A034474(n)]-A081186(n+1)` -/
def P11748280481410593178.Spec : Prop :=
  ∀ n, P11748280481410593178.a n = A226511 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11748280481410593178.correct : P11748280481410593178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226511] [A226511.P11748280481410593178.f1, A226511.P11748280481410593178.a, A226511.P11154515553051184958.a] [A034474, A034474.P1568972853745923564.a, A081186, A081186.P6048156065260451589.a]

end A226511

/-! ## A226511.P9611255307425899185

`A097162(2*n)-A094025(2*n)`
-/

namespace A226511.P9611255307425899185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097162 (2 * n) - A094025 (2 * n)

end

end A226511.P9611255307425899185

namespace A226511

/-- `A097162(2*n)-A094025(2*n)` -/
def P9611255307425899185.Spec : Prop :=
  ∀ n, P9611255307425899185.a n = A226511 n

end A226511

/-! ## A226511.P5306581491898962147

`A294566(2*(n+1))-A007051(n+1)`
-/

namespace A226511.P5306581491898962147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294566 (2 * (n + 1)) - A007051 (n + 1)

end

end A226511.P5306581491898962147

namespace A226511

/-- `A294566(2*(n+1))-A007051(n+1)` -/
def P5306581491898962147.Spec : Prop :=
  ∀ n, P5306581491898962147.a n = A226511 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5306581491898962147.correct : P5306581491898962147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226511] [A226511.P5306581491898962147.a, A226511.P11154515553051184958.a] [A007051, A007051.P7538091996316338365.a, A294566, A294566.P5326316582338048329.a]

end A226511

/-! ## A226511.P4479442278415550911

`A007798(n+1)+A007798(n)+A003462(n)`
-/

namespace A226511.P4479442278415550911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007798 (n + 1) + (A007798 n + A003462 n)

end

end A226511.P4479442278415550911

namespace A226511

/-- `A007798(n+1)+A007798(n)+A003462(n)` -/
def P4479442278415550911.Spec : Prop :=
  ∀ n, P4479442278415550911.a n = A226511 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4479442278415550911.correct : P4479442278415550911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226511] [A226511.P4479442278415550911.a, A226511.P11154515553051184958.a] [A003462, A003462.P13985754852886705544.a, A007798, A007798.P3646928430632063612.a]

end A226511

/-!
# A226512: a(n) = minimum of sum of orders of all elements of G, where G is a group of order n.

The programs for A226512, there is no canonical definition to state claims against.
-/

/-! ## A226512.P6703142296233652321

`A328399(A074320(n+1)*A351870(n))`
-/

namespace A226512.P6703142296233652321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328399 (A074320 (n + 1) * A351870 n).toNat

end

end A226512.P6703142296233652321

/-!
# A226514: Column 3 of array in A226513.

The programs for A226514, the canonical program `A226514.P8316194481158658202` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226514 has offset 0).

The definition of A226514 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226514.P4747426853953457354

`ogf((13-8x+x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A226514.P4747426853953457354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [13, -8, 1] [1, -4, 6, -4, 1] n

end

end A226514.P4747426853953457354

namespace A226514

/-- `ogf((13-8x+x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P4747426853953457354.Spec : Prop :=
  ∀ n, P4747426853953457354.a n = A226514 n

/-- Found by the tactic `generating_function`. -/
theorem P4747426853953457354.correct : P4747426853953457354.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A226514, Nat.add_sub_cancel, A226514.P4747426853953457354.a, A226514.P8316194481158658202.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A226514

/-! ## A226514.P8316194481158658202

`(n+1)*(n²+8*n+13)`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226514

/-- `(n+1)*(n²+8*n+13)` -/
def P8316194481158658202.Spec : Prop :=
  ∀ n, (P8316194481158658202.a n : ℤ) = A226514 n

theorem P8316194481158658202.correct : P8316194481158658202.Spec := by
  intro n
  simp only [A226514]

end A226514

/-! ## A226514.P16070826867402094580

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=13, a(1)=44, a(2)=99, a(3)=184`
-/

namespace A226514.P16070826867402094580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [13, 44, 99, 184] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A226514.P16070826867402094580

namespace A226514

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P16070826867402094580.Spec : Prop :=
  ∀ n, P16070826867402094580.a n = A226514 n

/-- Found by the tactic `recursion_induction`. -/
theorem P16070826867402094580.correct : P16070826867402094580.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A226514, Nat.add_sub_cancel, A226514.P16070826867402094580.a, A226514.P8316194481158658202.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A226514, Nat.add_sub_cancel, A226514.P16070826867402094580.a, A226514.P8316194481158658202.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A226514

/-! ## A226514.P6435993992878828821

`∑[∑[a(n-1)+6]]` with `a(0)=13, a(1)=18`
-/

namespace A226514.P6435993992878828821
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [13, 18] fun n f2 =>
  f2 (n - 1) + 6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A226514.P6435993992878828821

namespace A226514

/-- `∑[∑[a(n-1)+6]]` -/
def P6435993992878828821.Spec : Prop :=
  ∀ n, (P6435993992878828821.a n : ℤ) = A226514 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6435993992878828821.correct : P6435993992878828821.Spec := by
  sequence_tactic Tactics.keepers_merged [A226514] [A226514.P6435993992878828821.f2, A226514.P6435993992878828821.f1, A226514.P6435993992878828821.a, A226514.P8316194481158658202.a] []

end A226514

/-! ## A226514.P17411409180299258290

`(n+1)*record[(4-n)²-3]`
-/

namespace A226514.P17411409180299258290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 - (n : ℤ)) ^ 2 - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A226514.P17411409180299258290

namespace A226514

/-- `(n+1)*record[(4-n)²-3]` -/
def P17411409180299258290.Spec : Prop :=
  ∀ n, P17411409180299258290.a n = A226514 n

end A226514

/-! ## A226514.P12101745253895716741

`∑[∑[or(n, n)+2]*6+1]`
-/

namespace A226514.P12101745253895716741
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * 6 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A226514.P12101745253895716741

namespace A226514

/-- `∑[∑[or(n, n)+2]*6+1]` -/
def P12101745253895716741.Spec : Prop :=
  ∀ n, (P12101745253895716741.a n : ℤ) = A226514 n

end A226514

/-! ## A226514.P9254573588725300690

`record[(n+2)*(n-2)*(n-3)]+n+1`
-/

namespace A226514.P9254573588725300690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * (((n : ℤ) - 2) * ((n : ℤ) - 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n + 1 : ℤ)

end

end A226514.P9254573588725300690

namespace A226514

/-- `record[(n+2)*(n-2)*(n-3)]+n+1` -/
def P9254573588725300690.Spec : Prop :=
  ∀ n, P9254573588725300690.a n = A226514 n

end A226514

/-! ## A226514.P10573592989220093302

`∑[Δ[2*n*C(n+3, 2)]+2*n+1]`
-/

namespace A226514.P10573592989220093302
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * Nat.choose (n + 3) 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) + (2 * n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A226514.P10573592989220093302

namespace A226514

/-- `∑[Δ[2*n*C(n+3, 2)]+2*n+1]` -/
def P10573592989220093302.Spec : Prop :=
  ∀ n, P10573592989220093302.a n = A226514 n

end A226514

/-! ## A226514.P17183045723217496910

`∑[n+3]*Δ[lcm(n+1, n+2)]+n+1`
-/

namespace A226514.P17183045723217496910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 1) (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) + (n + 1 : ℤ)

end

end A226514.P17183045723217496910

namespace A226514

/-- `∑[n+3]*Δ[lcm(n+1, n+2)]+n+1` -/
def P17183045723217496910.Spec : Prop :=
  ∀ n, P17183045723217496910.a n = A226514 n

end A226514

/-! ## A226514.P1132540474578839748

`Δ[A343994(n)]+1`
-/

namespace A226514.P1132540474578839748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343994 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A226514.P1132540474578839748

namespace A226514

/-- `Δ[A343994(n)]+1` -/
def P1132540474578839748.Spec : Prop :=
  ∀ n, P1132540474578839748.a n = A226514 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1132540474578839748.correct : P1132540474578839748.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226514] [A226514.P1132540474578839748.f1, A226514.P1132540474578839748.a, A226514.P8316194481158658202.a] [A343994, A343994.P2681721724159408776.a]

end A226514

/-! ## A226514.P15892384534740445566

`A058794(n+1)-(3*n+5)`
-/

namespace A226514.P15892384534740445566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058794 (n + 1) - (3 * n + 5 : ℤ)

end

end A226514.P15892384534740445566

namespace A226514

/-- `A058794(n+1)-(3*n+5)` -/
def P15892384534740445566.Spec : Prop :=
  ∀ n, P15892384534740445566.a n = A226514 n

/-- Found by the tactic `unfold_references`. -/
theorem P15892384534740445566.correct : P15892384534740445566.Spec := by
  intro n
  simp only [A226514, Nat.add_sub_cancel, A226514.P15892384534740445566.a, A226514.P8316194481158658202.a, A058794, A058794.P11529139745090401027.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A226514

/-! ## A226514.P14828935777710203181

`Δ[(A000217(n+1)+n-1)²]+4`
-/

namespace A226514.P14828935777710203181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000217 (n + 1) + ((n : ℤ) - 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 4

end

end A226514.P14828935777710203181

namespace A226514

/-- `Δ[(A000217(n+1)+n-1)²]+4` -/
def P14828935777710203181.Spec : Prop :=
  ∀ n, P14828935777710203181.a n = A226514 n

/-- Found by the tactic `unfold_references`. -/
theorem P14828935777710203181.correct : P14828935777710203181.Spec := by
  intro n
  simp only [A226514, Nat.add_sub_cancel, A226514.P14828935777710203181.f1, A226514.P14828935777710203181.a, A226514.P8316194481158658202.a, A000217, A000217.P10269402890581615239.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A226514

/-! ## A226514.P402991817647621833

`A027620(n)+A090288(n)+2`
-/

namespace A226514.P402991817647621833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027620 n + (A090288 n + 2)

end

end A226514.P402991817647621833

namespace A226514

/-- `A027620(n)+A090288(n)+2` -/
def P402991817647621833.Spec : Prop :=
  ∀ n, P402991817647621833.a n = A226514 n

/-- Found by the tactic `unfold_references`. -/
theorem P402991817647621833.correct : P402991817647621833.Spec := by
  intro n
  simp only [A226514, Nat.add_sub_cancel, A226514.P402991817647621833.a, A226514.P8316194481158658202.a, A027620, A027620.P6451220114165535432.a, A090288, A090288.P18129157653264208824.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A226514

/-! ## A226514.P7057911188174804135

`A059997(n+1)-A127736(n+1)`
-/

namespace A226514.P7057911188174804135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059997 (n + 1) - A127736 (n + 1)

end

end A226514.P7057911188174804135

namespace A226514

/-- `A059997(n+1)-A127736(n+1)` -/
def P7057911188174804135.Spec : Prop :=
  ∀ n, P7057911188174804135.a n = A226514 n

end A226514

/-! ## A226514.P7771854021155529715

`A173962(n+1)-A382251(n+1)`
-/

namespace A226514.P7771854021155529715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173962 (n + 1) - A382251 (n + 1)

end

end A226514.P7771854021155529715

namespace A226514

/-- `A173962(n+1)-A382251(n+1)` -/
def P7771854021155529715.Spec : Prop :=
  ∀ n, P7771854021155529715.a n = A226514 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7771854021155529715.correct : P7771854021155529715.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226514] [A226514.P7771854021155529715.a, A226514.P8316194481158658202.a] [A173962, A173962.P5696676176511650743.a, A382251, A382251.P12350763960256523374.a]

end A226514

/-! ## A226514.P10091826085166809059

`A033570(n+1)+A034262(n+1)-1`
-/

namespace A226514.P10091826085166809059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033570 (n + 1) + (A034262 (n + 1) - 1)

end

end A226514.P10091826085166809059

namespace A226514

/-- `A033570(n+1)+A034262(n+1)-1` -/
def P10091826085166809059.Spec : Prop :=
  ∀ n, P10091826085166809059.a n = A226514 n

/-- Found by the tactic `unfold_references`. -/
theorem P10091826085166809059.correct : P10091826085166809059.Spec := by
  intro n
  simp only [A226514, Nat.add_sub_cancel, A226514.P10091826085166809059.a, A226514.P8316194481158658202.a, A033570, A033570.P8308357737011808276.a, A034262, A034262.P1986901683698587680.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A226514

/-! ## A226514.P2755923753592864486

`A005914(n+1)+A000578(n)-A003215(n)`
-/

namespace A226514.P2755923753592864486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005914 (n + 1) + (A000578 n - A003215 n)

end

end A226514.P2755923753592864486

namespace A226514

/-- `A005914(n+1)+A000578(n)-A003215(n)` -/
def P2755923753592864486.Spec : Prop :=
  ∀ n, P2755923753592864486.a n = A226514 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2755923753592864486.correct : P2755923753592864486.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226514] [A226514.P2755923753592864486.a, A226514.P8316194481158658202.a] [A000578, A000578.P12162961755414704816.a, A003215, A003215.P5851317289441473820.a, A005914, A005914.P8929701374310542003.a]

end A226514

/-! ## A226514.P6726544156215830234

`∑[A166143(n+2)]`
-/

namespace A226514.P6726544156215830234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166143 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A226514.P6726544156215830234

namespace A226514

/-- `∑[A166143(n+2)]` -/
def P6726544156215830234.Spec : Prop :=
  ∀ n, P6726544156215830234.a n = A226514 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6726544156215830234.correct : P6726544156215830234.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226514] [A226514.P6726544156215830234.f1, A226514.P6726544156215830234.a, A226514.P8316194481158658202.a] [A166143, A166143.P7390283485156560154.a]

end A226514

/-! ## A226514.P17724261385831353705

`A090197(n+1)-1`
-/

namespace A226514.P17724261385831353705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090197 (n + 1) - 1

end

end A226514.P17724261385831353705

namespace A226514

/-- `A090197(n+1)-1` -/
def P17724261385831353705.Spec : Prop :=
  ∀ n, P17724261385831353705.a n = A226514 n

/-- Found by the tactic `unfold_references`. -/
theorem P17724261385831353705.correct : P17724261385831353705.Spec := by
  intro n
  simp only [A226514, Nat.add_sub_cancel, A226514.P17724261385831353705.a, A226514.P8316194481158658202.a, A090197, A090197.P16054348597824220922.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A226514

/-!
# A226515: Row 2 of array in A226513.

The programs for A226515, there is no canonical definition to state claims against.
-/

/-! ## A226515.P976044955363394566

`A226513(∑[3+n])`
-/

namespace A226515.P976044955363394566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226513 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A226515.P976044955363394566

/-! ## A226515.P17746973188749102500

`A258369(n)+Δ[A258369(n)/2]`
-/

namespace A226515.P17746973188749102500
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258369 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258369 n : ℚ) + (f1 (n + 1) - f1 n)

end

end A226515.P17746973188749102500

/-! ## A226515.P4232311907518127243

`record[A226513(n)/A154921(n+2)]`
-/

namespace A226515.P4232311907518127243
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226513 n : ℚ) / (A154921 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A226515.P4232311907518127243

/-! ## A226515.P4211670427245859975

`record[A226513(n)/A226513(n+3)]`
-/

namespace A226515.P4211670427245859975
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226513 n : ℚ) / (A226513 (n + 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A226515.P4211670427245859975

/-! ## A226515.P18327189357743934902

`record[A226513(A027379(A025480(n)))]`
-/

namespace A226515.P18327189357743934902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226513 (A027379 (A025480 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A226515.P18327189357743934902

/-! ## A226515.P18140146045135793262

`record[A226513(A055998(A028242(n)))]`
-/

namespace A226515.P18140146045135793262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226513 (A055998 (A028242 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A226515.P18140146045135793262

/-! ## A226515.P829828077475894901

`record[A226513(A027379(A057979(n)))]`
-/

namespace A226515.P829828077475894901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226513 (A027379 (A057979 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A226515.P829828077475894901

/-! ## A226515.P14139969449723706814

`record[A226513(A027379(A103221(n)))]`
-/

namespace A226515.P14139969449723706814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226513 (A027379 (A103221 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A226515.P14139969449723706814

/-! ## A226515.P1112016640328203859

`record[A226513(A027379(A126759(n)))]`
-/

namespace A226515.P1112016640328203859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226513 (A027379 (A126759 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A226515.P1112016640328203859

/-! ## A226515.P8506099831027552427

`record[A226513(A055998(A285869(n)))]`
-/

namespace A226515.P8506099831027552427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226513 (A055998 (A285869 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A226515.P8506099831027552427

/-!
# A226516: Number of (18,7)-reverse multiples with n digits.

The programs for A226516, the canonical program `A226516.P17419212333813878502` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226516 has offset 0).

The definition of A226516 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226516.P17419212333813878502

`ogf((x^6-x^8+x^11+x^12)/(1-x^2-x^10))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226516

/-- `ogf((x^6-x^8+x^11+x^12)/(1-x^2-x^10))` -/
def P17419212333813878502.Spec : Prop :=
  ∀ n, P17419212333813878502.a n = A226516 n

theorem P17419212333813878502.correct : P17419212333813878502.Spec := by
  intro n
  simp only [A226516]

end A226516

/-!
# A226517: Number of (19,14)-reverse multiples with n digits.

The programs for A226517, the canonical program `A226517.P16502269546334502614` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226517 has offset 0).

The definition of A226517 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226517.P16502269546334502614

`ogf((x^6-x^8+x^10+x^11)/(1-x^2-x^8))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226517

/-- `ogf((x^6-x^8+x^10+x^11)/(1-x^2-x^8))` -/
def P16502269546334502614.Spec : Prop :=
  ∀ n, P16502269546334502614.a n = A226517 n

theorem P16502269546334502614.correct : P16502269546334502614.Spec := by
  intro n
  simp only [A226517]

end A226517

/-! ## A226517.P14011452742709633924

`A037800(A146002(n+1)+A000010(n+1))`
-/

namespace A226517.P14011452742709633924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037800 (A146002 (n + 1) + A000010 (n + 1)).toNat

end

end A226517.P14011452742709633924

namespace A226517

/-- `A037800(A146002(n+1)+A000010(n+1))` -/
def P14011452742709633924.Spec : Prop :=
  ∀ n, P14011452742709633924.a n = A226517 n

end A226517

/-! ## A226517.P2090139204242861331

`A124760(∑{e}[A002322(n+1), A000011(n)-#])`
-/

namespace A226517.P2090139204242861331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002322 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124760 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, (A000011 n - (Nat.factorization (f1 n).natAbs p : ℤ))).toNat

end

end A226517.P2090139204242861331

namespace A226517

/-- `A124760(∑{e}[A002322(n+1), A000011(n)-#])` -/
def P2090139204242861331.Spec : Prop :=
  ∀ n, P2090139204242861331.a n = A226517 n

end A226517

/-! ## A226517.P4048397329374814891

`A297043(A147486(n+5)+A133422(3*n+1))`
-/

namespace A226517.P4048397329374814891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297043 (A147486 (n + 5) + A133422 (3 * n + 1)).toNat

end

end A226517.P4048397329374814891

namespace A226517

/-- `A297043(A147486(n+5)+A133422(3*n+1))` -/
def P4048397329374814891.Spec : Prop :=
  ∀ n, P4048397329374814891.a n = A226517 n

end A226517

/-!
# A226518: Irregular triangle read by rows: T(n,k) = Sum_{i=0..k} Legendre(i,prime(n)).

The programs for A226518, there is no canonical definition to state claims against.
-/

/-! ## A226518.P17078787396126737255

`∑[A226520(1+n)-char[2]]`
-/

namespace A226518.P17078787396126737255
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226520 (1 + n) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A226518.P17078787396126737255

/-! ## A226518.P197416669329281114

`∑[A226520(n*(char[2]+1)+1)]`
-/

namespace A226518.P197416669329281114
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226520 (n * ((if ∃ j, f2 j = n then 1 else 0) + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A226518.P197416669329281114

/-! ## A226518.P127308989144357740

`∑[A226520(n+1)]-A057427(A057353(n))`
-/

namespace A226518.P127308989144357740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226520 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A057427 (A057353 n).toNat

end

end A226518.P127308989144357740

/-! ## A226518.P18337556925167672580

`∑[A226520(n+1)]-A057427(A046079(n+1))`
-/

namespace A226518.P18337556925167672580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226520 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A057427 (A046079 (n + 1)).toNat

end

end A226518.P18337556925167672580

/-! ## A226518.P17696013119975285673

`∑[A226520(n+1)]-A178489(A023645(n+1))`
-/

namespace A226518.P17696013119975285673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226520 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A178489 (A023645 (n + 1)).toNat

end

end A226518.P17696013119975285673

/-! ## A226518.P16701473763406260532

`∑[A226520(n+1)]-A226520(A002378(n)+1)²`
-/

namespace A226518.P16701473763406260532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226520 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A226520 (A002378 n + 1).toNat ^ 2

end

end A226518.P16701473763406260532

/-! ## A226518.P15792641753416700929

`∑[A226520(n+1)]-A057427(n²-n)`
-/

namespace A226518.P15792641753416700929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226520 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A057427 (n ^ 2 - n)

end

end A226518.P15792641753416700929

/-!
# A226519: Irregular triangle read by rows: T(n,k) = Sum_{i=0..k} Legendre(i,prime(n)).

The programs for A226519, there is no canonical definition to state claims against.
-/

/-! ## A226519.P10261871923785108629

`A226518(A175969(n+1))`
-/

namespace A226519.P10261871923785108629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226518 (A175969 (n + 1)).toNat

end

end A226519.P10261871923785108629

/-! ## A226519.P13113338327937253088

`∑[A212157(n+1)-char[1]]`
-/

namespace A226519.P13113338327937253088
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212157 (n + 1) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A226519.P13113338327937253088

/-! ## A226519.P12784645279118164534

`A057428(n)+∑[A212157(n+1)]`
-/

namespace A226519.P12784645279118164534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212157 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A226519.P12784645279118164534

/-! ## A226519.P16908881805904494445

`∑[A212157(n+1)]-A057427(n)`
-/

namespace A226519.P16908881805904494445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212157 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A057427 n

end

end A226519.P16908881805904494445

/-! ## A226519.P12149694613649251347

`∑[A212157(n+1)]-A002828(n²)`
-/

namespace A226519.P12149694613649251347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212157 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A002828 (n ^ 2)

end

end A226519.P12149694613649251347

/-! ## A226519.P972324406514350004

`∑[A212157(n+1)]-A000040(n+1)%2`
-/

namespace A226519.P972324406514350004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212157 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - Int.tmod (A000040 (n + 1)) 2

end

end A226519.P972324406514350004

/-! ## A226519.P6873731753410916525

`∑[A212157(n+1)]-record[A020639(n+2)]%2`
-/

namespace A226519.P6873731753410916525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212157 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) 2

end

end A226519.P6873731753410916525

/-! ## A226519.P3134024034836899075

`a(n-1)+A212157(n+1)^A000040(n)` with `a(0)=1, a(1)=1`
-/

namespace A226519.P3134024034836899075
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + (A212157 (n + 1) : ℚ) ^ (A000040 n : ℤ)

end

end A226519.P3134024034836899075

/-!
# A226520: Irregular triangle read by rows: T(n,k) = Legendre(k,prime(n)), for 0 <= k < prime(n).

The programs for A226520, there is no canonical definition to state claims against.
-/

/-! ## A226520.P11818553181872379439

`A226518(n+1)-A226518(C(2, n)+n)`
-/

namespace A226520.P11818553181872379439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226518 (n + 1) - A226518 (Nat.choose 2 n + n)

end

end A226520.P11818553181872379439

/-! ## A226520.P1143198791134562718

`A268921(A343809(1+n)+1)`
-/

namespace A226520.P1143198791134562718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268921 (A343809 (1 + n) + 1).toNat

end

end A226520.P1143198791134562718

/-! ## A226520.P11598245682256088492

`A330025(A038690(n)*A303421(n+1))`
-/

namespace A226520.P11598245682256088492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330025 (A038690 n * A303421 (n + 1)).toNat

end

end A226520.P11598245682256088492

/-! ## A226520.P822797317175567025

`A134452(xor(A050265(n+5), A097029(n+1)))`
-/

namespace A226520.P822797317175567025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134452 (Int.xor (A050265 (n + 5)) (A097029 (n + 1))).toNat

end

end A226520.P822797317175567025

/-! ## A226520.P140829653931557190

`A163532(A001590(n)*A079696(n+1))`
-/

namespace A226520.P140829653931557190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163532 (A001590 n * A079696 (n + 1)).toNat

end

end A226520.P140829653931557190

/-!
# A226522: Irregular triangle read by rows: T(n,k) = maximal number of minimal codewords over the set of all [n,k] cycle codes, for n >= 3.

The programs for A226522, there is no canonical definition to state claims against.
-/

/-! ## A226522.P6021571383031653817

`filter[A357443(2*n+1), A192490(#)]`
-/

namespace A226522.P6021571383031653817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357443 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A192490 (f1 j).toNat = 1) n)

end

end A226522.P6021571383031653817

/-! ## A226522.P2201020129177976087

`A083743(A341356(∑[A000079(n)]))`
-/

namespace A226522.P2201020129177976087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083743 (A341356 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A226522.P2201020129177976087

/-! ## A226522.P4311095992707344893

`A122111(A341356(A218281(n+1))²)`
-/

namespace A226522.P4311095992707344893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122111 (A341356 (A218281 (n + 1)).toNat ^ 2).toNat

end

end A226522.P4311095992707344893

/-! ## A226522.P11697251928715086203

`∑{d}[A341356(A218281(n+1)), A101113(#)]`
-/

namespace A226522.P11697251928715086203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341356 (A218281 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A101113 d

end

end A226522.P11697251928715086203

/-! ## A226522.P17572962271082684694

`filter[A306533(2*(n+1)), A036987(#)]`
-/

namespace A226522.P17572962271082684694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306533 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A036987 (f1 j).toNat = 1) n)

end

end A226522.P17572962271082684694

/-!
# A226523: a(n) = 0 if p=2, 1 if 2 is a square mod p, -1 otherwise, where p = prime(n).

The programs for A226523, the canonical program `A226523.P9443111382705884996` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226523 has offset 1).

The definition of A226523 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A226523.P16774420430505600525

`A226914(1+n)-1`
-/

namespace A226523.P16774420430505600525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226914 (1 + n) - 1

end

end A226523.P16774420430505600525

namespace A226523

/-- `A226914(1+n)-1` -/
def P16774420430505600525.Spec : Prop :=
  ∀ n, P16774420430505600525.a n = A226523 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16774420430505600525.correct : P16774420430505600525.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226523] [A226523.P16774420430505600525.a, A226523.P9443111382705884996.a] [A039714, A039714.P8834272531705381848.a, A046980, A046980.P9487901244505494090.a, A226914, A226914.P1389379506669709533.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A226523

/-! ## A226523.P14641101708349654316

`2-A004678(1+n)%4`
-/

namespace A226523.P14641101708349654316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - Int.tmod (A004678 (1 + n)) 4

end

end A226523.P14641101708349654316

namespace A226523

/-- `2-A004678(1+n)%4` -/
def P14641101708349654316.Spec : Prop :=
  ∀ n, P14641101708349654316.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P8321628949710755983

`abs(A000040(n+1)%8-4)-2`
-/

namespace A226523.P8321628949710755983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (A000040 (n + 1)) 8 - 4| - 2

end

end A226523.P8321628949710755983

namespace A226523

/-- `abs(A000040(n+1)%8-4)-2` -/
def P8321628949710755983.Spec : Prop :=
  ∀ n, P8321628949710755983.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P9443111382705884996

`A046980(A039714(n+1))`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A226523

/-- `A046980(A039714(n+1))` -/
def P9443111382705884996.Spec : Prop :=
  ∀ n, P9443111382705884996.a n = A226523 (n + 1)

theorem P9443111382705884996.correct : P9443111382705884996.Spec := by
  intro n
  simp only [A226523, Nat.add_sub_cancel]

end A226523

/-! ## A226523.P4900856461051722293

`A048272(A091382(n+1))-1`
-/

namespace A226523.P4900856461051722293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048272 (A091382 (n + 1)).toNat - 1

end

end A226523.P4900856461051722293

namespace A226523

/-- `A048272(A091382(n+1))-1` -/
def P4900856461051722293.Spec : Prop :=
  ∀ n, P4900856461051722293.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P4958135748204589068

`A118917(record[A006530(n+2)])-1`
-/

namespace A226523.P4958135748204589068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118917 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - 1

end

end A226523.P4958135748204589068

namespace A226523

/-- `A118917(record[A006530(n+2)])-1` -/
def P4958135748204589068.Spec : Prop :=
  ∀ n, P4958135748204589068.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P15375022434699376732

`A118917(record[A020639(n+2)])-1`
-/

namespace A226523.P15375022434699376732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118917 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - 1

end

end A226523.P15375022434699376732

namespace A226523

/-- `A118917(record[A020639(n+2)])-1` -/
def P15375022434699376732.Spec : Prop :=
  ∀ n, P15375022434699376732.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P12677822260258008487

`A073097(A095978(n+1))`
-/

namespace A226523.P12677822260258008487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073097 (A095978 (n + 1)).toNat

end

end A226523.P12677822260258008487

namespace A226523

/-- `A073097(A095978(n+1))` -/
def P12677822260258008487.Spec : Prop :=
  ∀ n, P12677822260258008487.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P12338483063307689254

`A091069(record[A006530(n+2)])`
-/

namespace A226523.P12338483063307689254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091069 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A226523.P12338483063307689254

namespace A226523

/-- `A091069(record[A006530(n+2)])` -/
def P12338483063307689254.Spec : Prop :=
  ∀ n, P12338483063307689254.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P15311315654810685777

`A046980(p?[comp[n²]])`
-/

namespace A226523.P15311315654810685777
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046980 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A226523.P15311315654810685777

namespace A226523

/-- `A046980(p?[comp[n²]])` -/
def P15311315654810685777.Spec : Prop :=
  ∀ n, P15311315654810685777.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P15741722889951894335

`A091337(Δ[A007504(n)])`
-/

namespace A226523.P15741722889951894335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091337 (f1 (n + 1) - f1 n).toNat

end

end A226523.P15741722889951894335

namespace A226523

/-- `A091337(Δ[A007504(n)])` -/
def P15741722889951894335.Spec : Prop :=
  ∀ n, P15741722889951894335.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P6044809601920367822

`A014017(A076342(n+1))`
-/

namespace A226523.P6044809601920367822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014017 (A076342 (n + 1)).toNat

end

end A226523.P6044809601920367822

namespace A226523

/-- `A014017(A076342(n+1))` -/
def P6044809601920367822.Spec : Prop :=
  ∀ n, P6044809601920367822.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P11299422504601466743

`A046978(A052147(n+1))`
-/

namespace A226523.P11299422504601466743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046978 (A052147 (n + 1)).toNat

end

end A226523.P11299422504601466743

namespace A226523

/-- `A046978(A052147(n+1))` -/
def P11299422504601466743.Spec : Prop :=
  ∀ n, P11299422504601466743.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P6455877406722760721

`A118822(A039915(n+1))`
-/

namespace A226523.P6455877406722760721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118822 (A039915 (n + 1)).toNat

end

end A226523.P6455877406722760721

namespace A226523

/-- `A118822(A039915(n+1))` -/
def P6455877406722760721.Spec : Prop :=
  ∀ n, P6455877406722760721.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P4682171484176476206

`A132380(A267573(n+1))`
-/

namespace A226523.P4682171484176476206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132380 (A267573 (n + 1)).toNat

end

end A226523.P4682171484176476206

namespace A226523

/-- `A132380(A267573(n+1))` -/
def P4682171484176476206.Spec : Prop :=
  ∀ n, P4682171484176476206.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P16391445777120599402

`A188510(A000040(n+1)+2)`
-/

namespace A226523.P16391445777120599402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188510 (A000040 (n + 1) + 2).toNat

end

end A226523.P16391445777120599402

namespace A226523

/-- `A188510(A000040(n+1)+2)` -/
def P16391445777120599402.Spec : Prop :=
  ∀ n, P16391445777120599402.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P4151993086027625852

`A260192(A162939(n+1))`
-/

namespace A226523.P4151993086027625852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260192 (A162939 (n + 1)).toNat

end

end A226523.P4151993086027625852

namespace A226523

/-- `A260192(A162939(n+1))` -/
def P4151993086027625852.Spec : Prop :=
  ∀ n, P4151993086027625852.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P7041650771690820121

`A118825(A247159(n+1))`
-/

namespace A226523.P7041650771690820121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118825 (A247159 (n + 1)).toNat

end

end A226523.P7041650771690820121

namespace A226523

/-- `A118825(A247159(n+1))` -/
def P7041650771690820121.Spec : Prop :=
  ∀ n, P7041650771690820121.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P13503221665237019443

`A075553(A176003(n+2))`
-/

namespace A226523.P13503221665237019443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075553 (A176003 (n + 2)).toNat

end

end A226523.P13503221665237019443

namespace A226523

/-- `A075553(A176003(n+2))` -/
def P13503221665237019443.Spec : Prop :=
  ∀ n, P13503221665237019443.a n = A226523 (n + 1)

end A226523

/-! ## A226523.P9255831810766642901

`A323377(A000124(n))`
-/

namespace A226523.P9255831810766642901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323377 (A000124 n).toNat

end

end A226523.P9255831810766642901

namespace A226523

/-- `A323377(A000124(n))` -/
def P9255831810766642901.Spec : Prop :=
  ∀ n, P9255831810766642901.a n = A226523 (n + 1)

end A226523

/-!
# A226524: Cubes which are the sum of two consecutive primes.

The programs for A226524, there is no canonical definition to state claims against.
-/

/-! ## A226524.P8308018364214167557

`A074925(n+1)^3`
-/

namespace A226524.P8308018364214167557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074925 (n + 1) ^ 3

end

end A226524.P8308018364214167557

/-! ## A226524.P2234388295042915656

`A074925(Δ[n²]-n)²*A074925(n+1)`
-/

namespace A226524.P2234388295042915656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074925 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat ^ 2 * A074925 (n + 1)

end

end A226524.P2234388295042915656

/-! ## A226524.P7585023072719150613

`A016743(A074925(1+n)/2)`
-/

namespace A226524.P7585023072719150613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016743 (SequenceMachineLib.roundAway ((A074925 (1 + n) : ℚ) / 2)).toNat

end

end A226524.P7585023072719150613

/-! ## A226524.P5933601763955984956

`A000578(A074925(n+1))`
-/

namespace A226524.P5933601763955984956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A074925 (n + 1)).toNat

end

end A226524.P5933601763955984956

/-! ## A226524.P18112622520955176386

`A184628(lcm(2, A074925(n+1)))`
-/

namespace A226524.P18112622520955176386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184628 (Int.lcm 2 (A074925 (n + 1)))

end

end A226524.P18112622520955176386

/-! ## A226524.P5847346100606872723

`∩[A245360(n+1), n*n²]`
-/

namespace A226524.P5847346100606872723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245360 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A226524.P5847346100606872723

/-! ## A226524.P17243337204120741366

`∩[A000578(n), A245360(n+1)]`
-/

namespace A226524.P17243337204120741366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245360 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A226524.P17243337204120741366

/-! ## A226524.P3121314875353448243

`∩[A016743(n), A245360(n+1)]`
-/

namespace A226524.P3121314875353448243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016743 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245360 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A226524.P3121314875353448243

/-! ## A226524.P3029976132929135386

`∩[A153147(n+1), A245360(n+1)]`
-/

namespace A226524.P3029976132929135386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153147 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245360 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A226524.P3029976132929135386

/-! ## A226524.P5149618947784717314

`∩[A179125(n+1), A245360(n+1)]`
-/

namespace A226524.P5149618947784717314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179125 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245360 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A226524.P5149618947784717314

/-! ## A226524.P952468349351572814

`∩[A184628(n+1), A245360(n+1)]`
-/

namespace A226524.P952468349351572814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184628 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245360 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A226524.P952468349351572814

/-! ## A226524.P9818015367712947784

`∩[A301647(n+1), A245360(n+1)]`
-/

namespace A226524.P9818015367712947784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301647 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245360 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A226524.P9818015367712947784

/-! ## A226524.P9291526192715307774

`∩[A109900(n), A245360(n+1)]`
-/

namespace A226524.P9291526192715307774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109900 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245360 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A226524.P9291526192715307774

/-!
# A226526: Slowest-growing sequence of semiprimes where 1/(sp+1) sums to 1 without actually reaching it.

The programs for A226526, there is no canonical definition to state claims against.
-/

/-! ## A226526.P13664593766429737847

`A001358(∑[A008326(A203291(n+1))])`
-/

namespace A226526.P13664593766429737847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008326 (A203291 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A226526.P13664593766429737847

/-! ## A226526.P6522774347114659856

`A006924(A185036(n))+A001358(n+1)`
-/

namespace A226526.P6522774347114659856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006924 (A185036 n).toNat + A001358 (n + 1)

end

end A226526.P6522774347114659856

/-! ## A226526.P7364465663631741715

`A006924(A185236(n))+A001358(n+1)`
-/

namespace A226526.P7364465663631741715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006924 (A185236 n).toNat + A001358 (n + 1)

end

end A226526.P7364465663631741715

/-! ## A226526.P6052142858910862528

`A351592(A173018(n))+A001358(n+1)`
-/

namespace A226526.P6052142858910862528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351592 (A173018 n).toNat + A001358 (n + 1)

end

end A226526.P6052142858910862528

/-! ## A226526.P6679138775832002022

`A168261(A045798(n+1))+A001358(n+1)`
-/

namespace A226526.P6679138775832002022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168261 (A045798 (n + 1)).toNat + A001358 (n + 1)

end

end A226526.P6679138775832002022

/-!
# A226532: If n = Product_{i>0} prime(i)^e(i), then a(n) = Product_{i>0} prime(i)^(XOR_{j>=i} e(j)), where XOR is bitwise XOR.

The programs for A226532, there is no canonical definition to state claims against.
-/

/-! ## A226532.P13624727400872923838

`A335049(A060695(n+1))`
-/

namespace A226532.P13624727400872923838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335049 (A060695 (n + 1)).toNat

end

end A226532.P13624727400872923838

/-! ## A226532.P15287353651581777278

`A335049(n+1)/A035214(A045967(n+1))`
-/

namespace A226532.P15287353651581777278
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A335049 (n + 1) : ℚ) / (A035214 (A045967 (n + 1)).toNat : ℚ)

end

end A226532.P15287353651581777278

/-! ## A226532.P13891391893474537569

`A335049(n+1)/A325625(A234027(3*n+4))`
-/

namespace A226532.P13891391893474537569
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A335049 (n + 1) : ℚ) / (A325625 (A234027 (3 * n + 4)).toNat : ℚ)

end

end A226532.P13891391893474537569

/-! ## A226532.P2814222072890446303

`A335049(n+1)/A325625(A335023(n+1))`
-/

namespace A226532.P2814222072890446303
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A335049 (n + 1) : ℚ) / (A325625 (A335023 (n + 1)).toNat : ℚ)

end

end A226532.P2814222072890446303

/-! ## A226532.P9701826800764291368

`A335049(n+1)/A325625(A334622(n))`
-/

namespace A226532.P9701826800764291368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A335049 (n + 1) : ℚ) / (A325625 (A334622 n).toNat : ℚ)

end

end A226532.P9701826800764291368

/-!
# A226534: a(n) = (p(n+1) + p(n) - 1) mod (p(n+1) - p(n) + 1) where p(n) is the n-th prime.

The programs for A226534, the canonical program `A226534.P2857664192279632362` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226534 has offset 1).

The definition of A226534 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A000040(n+2)+A000040(n+1)-1)%(A000040(n+2)-A000040(n+1)+1)` (program `A226534.P2857664192279632362`, by `A226534.P2857664192279632362.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A226534.P2857664192279632362

`(A000040(n+2)+A000040(n+1)-1)%(A000040(n+2)-A000040(n+1)+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A226534

/-- `(A000040(n+2)+A000040(n+1)-1)%(A000040(n+2)-A000040(n+1)+1)` -/
def P2857664192279632362.Spec : Prop :=
  ∀ n, P2857664192279632362.a n = A226534 (n + 1)

theorem P2857664192279632362.correct : P2857664192279632362.Spec := by
  intro n
  simp only [A226534, Nat.add_sub_cancel]

end A226534

/-! ## A226534.P15561170642329282634

`A076273(n+2)%A076368(n+2)`
-/

namespace A226534.P15561170642329282634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A076273 (n + 2)) (A076368 (n + 2))

end

end A226534.P15561170642329282634

namespace A226534

/-- `A076273(n+2)%A076368(n+2)` -/
def P15561170642329282634.Spec : Prop :=
  ∀ n, P15561170642329282634.a n = A226534 (n + 1)

end A226534

/-! ## A226534.P12283765866319522671

`A037168(n+1)%Δ[A014688(n+1)]`
-/

namespace A226534.P12283765866319522671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037168 (n + 1)) (f1 (n + 1) - f1 n)

end

end A226534.P12283765866319522671

namespace A226534

/-- `A037168(n+1)%Δ[A014688(n+1)]` -/
def P12283765866319522671.Spec : Prop :=
  ∀ n, P12283765866319522671.a n = A226534 (n + 1)

end A226534

/-! ## A226534.P2796686817010951356

`A100484(n+2)%Δ[A014688(n+1)]`
-/

namespace A226534.P2796686817010951356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A100484 (n + 2)) (f1 (n + 1) - f1 n)

end

end A226534.P2796686817010951356

namespace A226534

/-- `A100484(n+2)%Δ[A014688(n+1)]` -/
def P2796686817010951356.Spec : Prop :=
  ∀ n, P2796686817010951356.a n = A226534 (n + 1)

end A226534

/-! ## A226534.P11872375198540827166

`(2*A000040(n+2))%A076368(n+2)`
-/

namespace A226534.P11872375198540827166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * A000040 (n + 2)) (A076368 (n + 2))

end

end A226534.P11872375198540827166

namespace A226534

/-- `(2*A000040(n+2))%A076368(n+2)` -/
def P11872375198540827166.Spec : Prop :=
  ∀ n, P11872375198540827166.a n = A226534 (n + 1)

end A226534

/-! ## A226534.P10361017382872205528

`A001747(n+3)%Δ[A014688(n+1)]`
-/

namespace A226534.P10361017382872205528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001747 (n + 3)) (f1 (n + 1) - f1 n)

end

end A226534.P10361017382872205528

namespace A226534

/-- `A001747(n+3)%Δ[A014688(n+1)]` -/
def P10361017382872205528.Spec : Prop :=
  ∀ n, P10361017382872205528.a n = A226534 (n + 1)

end A226534

/-! ## A226534.P9175877058581886752

`A000010(A001749(n+1))%Δ[A014688(n+1)]`
-/

namespace A226534.P9175877058581886752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000010 (A001749 (n + 1)).toNat) (f1 (n + 1) - f1 n)

end

end A226534.P9175877058581886752

namespace A226534

/-- `A000010(A001749(n+1))%Δ[A014688(n+1)]` -/
def P9175877058581886752.Spec : Prop :=
  ∀ n, P9175877058581886752.a n = A226534 (n + 1)

end A226534

/-! ## A226534.P15414869278333053053

`A000010(lcm(4, A000040(n+1)))%A076368(n+2)`
-/

namespace A226534.P15414869278333053053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000010 (Int.lcm 4 (A000040 (n + 1)))) (A076368 (n + 2))

end

end A226534.P15414869278333053053

namespace A226534

/-- `A000010(lcm(4, A000040(n+1)))%A076368(n+2)` -/
def P15414869278333053053.Spec : Prop :=
  ∀ n, P15414869278333053053.a n = A226534 (n + 1)

end A226534

/-! ## A226534.P243155871400783384

`A004275(A000040(n+1))%Δ[A014688(n+1)]`
-/

namespace A226534.P243155871400783384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004275 (A000040 (n + 1)).toNat) (f1 (n + 1) - f1 n)

end

end A226534.P243155871400783384

namespace A226534

/-- `A004275(A000040(n+1))%Δ[A014688(n+1)]` -/
def P243155871400783384.Spec : Prop :=
  ∀ n, P243155871400783384.a n = A226534 (n + 1)

end A226534

/-!
# A226535: Expansion of b(-q) in powers of q where b() is a cubic AGM theta function.

The programs for A226535, there is no canonical definition to state claims against.
-/

/-! ## A226535.P2444609940468945589

`(-1)^n*A005928(n)`
-/

namespace A226535.P2444609940468945589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A005928 n

end

end A226535.P2444609940468945589

/-! ## A226535.P2132792233532834320

`A005928(n)/(-1)^n`
-/

namespace A226535.P2132792233532834320
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005928 n : ℚ) / ((-1) ^ n : ℚ)

end

end A226535.P2132792233532834320

/-! ## A226535.P5053598679057038004

`A005928(n)*A033999(n)`
-/

namespace A226535.P5053598679057038004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005928 n * A033999 n

end

end A226535.P5053598679057038004

/-! ## A226535.P2515901280040318802

`A010684(n)*A097109(n)`
-/

namespace A226535.P2515901280040318802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n * A097109 n

end

end A226535.P2515901280040318802

/-! ## A226535.P3105978939559521889

`A010892(n)*A113062(n)`
-/

namespace A226535.P3105978939559521889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 n * A113062 n

end

end A226535.P3105978939559521889

/-! ## A226535.P415905282048473571

`A113062(n)*A130151(n)`
-/

namespace A226535.P415905282048473571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113062 n * A130151 n

end

end A226535.P415905282048473571

/-! ## A226535.P12633632694391899397

`A113062(n)*A132367(n)`
-/

namespace A226535.P12633632694391899397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113062 n * A132367 n

end

end A226535.P12633632694391899397

/-! ## A226535.P17826504077621247582

`A113062(n)*A132419(n)`
-/

namespace A226535.P17826504077621247582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113062 n * A132419 n

end

end A226535.P17826504077621247582

/-! ## A226535.P2932034473499727008

`A097109(n)*A167817(n)`
-/

namespace A226535.P2932034473499727008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097109 n * A167817 n

end

end A226535.P2932034473499727008

/-! ## A226535.P6687541798705759376

`A097109(n)*A254745(n)`
-/

namespace A226535.P6687541798705759376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097109 n * A254745 n

end

end A226535.P6687541798705759376

/-! ## A226535.P8315473846722562240

`A004016(n)/A057079(n)`
-/

namespace A226535.P8315473846722562240
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004016 n : ℚ) / (A057079 n : ℚ)

end

end A226535.P8315473846722562240

/-! ## A226535.P9064603253141739340

`A004016(n)/A132954(n)`
-/

namespace A226535.P9064603253141739340
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004016 n : ℚ) / (A132954 n : ℚ)

end

end A226535.P9064603253141739340

/-! ## A226535.P3599701192953680702

`A180318(n)/A131713(n)`
-/

namespace A226535.P3599701192953680702
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180318 n : ℚ) / (A131713 n : ℚ)

end

end A226535.P3599701192953680702

/-! ## A226535.P15630134117481431169

`A073575(n+1)*A097109(n)`
-/

namespace A226535.P15630134117481431169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073575 (n + 1) * A097109 n

end

end A226535.P15630134117481431169

/-! ## A226535.P4478206019746080230

`A097109(n)*A287765(n+1)`
-/

namespace A226535.P4478206019746080230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097109 n * A287765 (n + 1)

end

end A226535.P4478206019746080230

/-! ## A226535.P5506587084300771968

`A180318(n)/(2-A057079(n)²)`
-/

namespace A226535.P5506587084300771968
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180318 n : ℚ) / (2 - A057079 n ^ 2 : ℚ)

end

end A226535.P5506587084300771968

/-! ## A226535.P10918613599640613476

`A180318(n)/(2-A117373(n)²)`
-/

namespace A226535.P10918613599640613476
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180318 n : ℚ) / (2 - A117373 n ^ 2 : ℚ)

end

end A226535.P10918613599640613476

/-! ## A226535.P1092514601078631635

`A180318(n)/(2-A131556(n)²)`
-/

namespace A226535.P1092514601078631635
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180318 n : ℚ) / (2 - A131556 n ^ 2 : ℚ)

end

end A226535.P1092514601078631635

/-! ## A226535.P1745434515459827407

`A180318(n)/(2-A131714(n)²)`
-/

namespace A226535.P1745434515459827407
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180318 n : ℚ) / (2 - A131714 n ^ 2 : ℚ)

end

end A226535.P1745434515459827407

/-! ## A226535.P12673799903172425180

`A180318(n)/(2-A132954(n)²)`
-/

namespace A226535.P12673799903172425180
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180318 n : ℚ) / (2 - A132954 n ^ 2 : ℚ)

end

end A226535.P12673799903172425180

/-!
# A226537: Numbers not of the form p + q^2 + r^3 + s^4 where p, q, r, and s are prime.

The programs for A226537, there is no canonical definition to state claims against.
-/

/-! ## A226537.P319144472516324267

`lt[A334178(A199017(n)), A054353(n+1)]`
-/

namespace A226537.P319144472516324267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334178 (A199017 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054353 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A226537.P319144472516324267

/-! ## A226537.P4173022812361206222

`lt[3*n/12-5, A160651(n)]+1`
-/

namespace A226537.P4173022812361206222
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * ((n : ℚ) / 12) - 5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160651 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n + 1

end

end A226537.P4173022812361206222

/-! ## A226537.P13351784691423140375

`lt[A029374(n), A028949(n+1)]`
-/

namespace A226537.P13351784691423140375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029374 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028949 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A226537.P13351784691423140375

/-! ## A226537.P16474380392813180619

`lt[A029404(n), A028949(n+1)]`
-/

namespace A226537.P16474380392813180619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029404 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028949 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A226537.P16474380392813180619

/-! ## A226537.P10591506910681576062

`lt[A204201(A097793(n)), A016743(n)]`
-/

namespace A226537.P10591506910681576062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204201 (A097793 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016743 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A226537.P10591506910681576062

/-!
# A226538: a(2t) = a(2t-1) + 1, a(2t+1) = a(2t) + a(2t-2) for t >= 1, with a(0) = a(1) = 1.

The programs for A226538, the canonical program `A226538.P17623945793006048119` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226538 has offset 0).

The definition of A226538 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226538.P4369526447614827437

`ogf((1+x+x^3)/(1-2x^2+x^6))`
-/

namespace A226538.P4369526447614827437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 1] [1, 0, -2, 0, 0, 0, 1] n

end

end A226538.P4369526447614827437

namespace A226538

/-- `ogf((1+x+x^3)/(1-2x^2+x^6))` -/
def P4369526447614827437.Spec : Prop :=
  ∀ n, P4369526447614827437.a n = A226538 n

end A226538

/-! ## A226538.P17623945793006048119

`a(n-1)+a(n-3)*(1-(-1)^n)/2+(1+(-1)^n)/2` with `a(0)=1, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226538

/-- `a(n-1)+a(n-3)*(1-(-1)^n)/2+(1+(-1)^n)/2` -/
def P17623945793006048119.Spec : Prop :=
  ∀ n, P17623945793006048119.a n = (A226538 n : ℚ)

end A226538

/-! ## A226538.P8625491156146499653

`a(n-1)+a(n-3)^(n%2)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A226538.P8625491156146499653
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  a (n - 1) + a (n - 3) ^ (n % 2)

end

end A226538.P8625491156146499653

namespace A226538

/-- `a(n-1)+a(n-3)^(n%2)` -/
def P8625491156146499653.Spec : Prop :=
  ∀ n, (P8625491156146499653.a n : ℤ) = A226538 n

end A226538

/-! ## A226538.P7708882908226433191

`a(n-1)+gcd((n+1)%2, a(n-3))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A226538.P7708882908226433191
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  a (n - 1) + Nat.gcd ((n + 1) % 2) (a (n - 3))

end

end A226538.P7708882908226433191

namespace A226538

/-- `a(n-1)+gcd((n+1)%2, a(n-3))` -/
def P7708882908226433191.Spec : Prop :=
  ∀ n, (P7708882908226433191.a n : ℤ) = A226538 n

end A226538

/-! ## A226538.P16554538444602942574

`∑[abs(1-A079977(n+1))]`
-/

namespace A226538.P16554538444602942574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A079977 (n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A226538.P16554538444602942574

namespace A226538

/-- `∑[abs(1-A079977(n+1))]` -/
def P16554538444602942574.Spec : Prop :=
  ∀ n, P16554538444602942574.a n = A226538 n

end A226538

/-! ## A226538.P6988048595160891783

`A000045(floor((n+3)/2))+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A226538.P6988048595160891783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A000045 ⌊(n + 3 : ℚ) / 2⌋.toNat + a (n - 2)

end

end A226538.P6988048595160891783

namespace A226538

/-- `A000045(floor((n+3)/2))+a(n-2)` -/
def P6988048595160891783.Spec : Prop :=
  ∀ n, P6988048595160891783.a n = A226538 n

end A226538

/-! ## A226538.P1757268631063076873

`A163227(n+1)+A131524(n+1)`
-/

namespace A226538.P1757268631063076873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163227 (n + 1) + A131524 (n + 1)

end

end A226538.P1757268631063076873

namespace A226538

/-- `A163227(n+1)+A131524(n+1)` -/
def P1757268631063076873.Spec : Prop :=
  ∀ n, P1757268631063076873.a n = A226538 n

end A226538

/-! ## A226538.P4764208707878189169

`A259623(A051755(n+2)-n)-2`
-/

namespace A226538.P4764208707878189169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259623 (A051755 (n + 2) - (n : ℤ)).toNat - 2

end

end A226538.P4764208707878189169

namespace A226538

/-- `A259623(A051755(n+2)-n)-2` -/
def P4764208707878189169.Spec : Prop :=
  ∀ n, P4764208707878189169.a n = A226538 n

end A226538

/-! ## A226538.P11692100973028031722

`A258085(n+2)-n/A065033(2*n)`
-/

namespace A226538.P11692100973028031722
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258085 (n + 2) : ℚ) - (n : ℚ) / (A065033 (2 * n) : ℚ)

end

end A226538.P11692100973028031722

namespace A226538

/-- `A258085(n+2)-n/A065033(2*n)` -/
def P11692100973028031722.Spec : Prop :=
  ∀ n, P11692100973028031722.a n = (A226538 n : ℚ)

end A226538

/-! ## A226538.P9964281219227349178

`A001911(A065033(n))+Δ[A065033(n)]`
-/

namespace A226538.P9964281219227349178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 (A065033 n).toNat + (f1 (n + 1) - f1 n)

end

end A226538.P9964281219227349178

namespace A226538

/-- `A001911(A065033(n))+Δ[A065033(n)]` -/
def P9964281219227349178.Spec : Prop :=
  ∀ n, P9964281219227349178.a n = A226538 n

end A226538

/-! ## A226538.P7045404770358116984

`A000045(A080513(n)+2)-A000034(n)`
-/

namespace A226538.P7045404770358116984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A080513 n + 2).toNat - A000034 n

end

end A226538.P7045404770358116984

namespace A226538

/-- `A000045(A080513(n)+2)-A000034(n)` -/
def P7045404770358116984.Spec : Prop :=
  ∀ n, P7045404770358116984.a n = A226538 n

end A226538

/-! ## A226538.P6448043199802179208

`A001911(∑[A000035(n)])+A000035(n+1)`
-/

namespace A226538.P6448043199802179208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + A000035 (n + 1)

end

end A226538.P6448043199802179208

namespace A226538

/-- `A001911(∑[A000035(n)])+A000035(n+1)` -/
def P6448043199802179208.Spec : Prop :=
  ∀ n, P6448043199802179208.a n = A226538 n

end A226538

/-! ## A226538.P1372005888123914900

`A065033(2*n)+A258085(n+2)-A065033(2*n+1)`
-/

namespace A226538.P1372005888123914900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (2 * n) + (A258085 (n + 2) - A065033 (2 * n + 1))

end

end A226538.P1372005888123914900

namespace A226538

/-- `A065033(2*n)+A258085(n+2)-A065033(2*n+1)` -/
def P1372005888123914900.Spec : Prop :=
  ∀ n, P1372005888123914900.a n = A226538 n

end A226538

/-! ## A226538.P3178727450414660171

`A143061(A117142(n+1))`
-/

namespace A226538.P3178727450414660171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143061 (A117142 (n + 1)).toNat

end

end A226538.P3178727450414660171

namespace A226538

/-- `A143061(A117142(n+1))` -/
def P3178727450414660171.Spec : Prop :=
  ∀ n, P3178727450414660171.a n = A226538 n

end A226538

/-! ## A226538.P2185518429062320628

`A011794(A101881(n+1))`
-/

namespace A226538.P2185518429062320628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011794 (A101881 (n + 1)).toNat

end

end A226538.P2185518429062320628

namespace A226538

/-- `A011794(A101881(n+1))` -/
def P2185518429062320628.Spec : Prop :=
  ∀ n, P2185518429062320628.a n = A226538 n

end A226538

/-! ## A226538.P16228376982056051903

`A055801(A074148(n+3)+2)`
-/

namespace A226538.P16228376982056051903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055801 (A074148 (n + 3) + 2).toNat

end

end A226538.P16228376982056051903

namespace A226538

/-- `A055801(A074148(n+3)+2)` -/
def P16228376982056051903.Spec : Prop :=
  ∀ n, P16228376982056051903.a n = A226538 n

end A226538

/-!
# A226539: Numbers which are the sum of two squared primes in exactly two ways (ignoring order).

The programs for A226539, there is no canonical definition to state claims against.
-/

/-! ## A226539.P17170026455772012362

`eq[2, A045698(n)]`
-/

namespace A226539.P17170026455772012362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045698 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A226539.P17170026455772012362

/-!
# A226540: Maximum of the proper divisors of the triangular numbers.

The programs for A226540, the canonical program `A226540.P7976735398738753842` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226540 has offset 2).

The definition of A226540 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A226540.P7976735398738753842

`A000217(n+2)/A069901(n+2)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A226540

/-- `A000217(n+2)/A069901(n+2)` -/
def P7976735398738753842.Spec : Prop :=
  ∀ n, P7976735398738753842.a n = (A226540 (n + 2) : ℚ)

end A226540

/-! ## A226540.P16843763625711072146

`C(n+3, 2)/A020639(C(n+3, 2))`
-/

namespace A226540.P16843763625711072146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 3) 2 : ℚ) / (A020639 (Nat.choose (n + 3) 2) : ℚ)

end

end A226540.P16843763625711072146

namespace A226540

/-- `C(n+3, 2)/A020639(C(n+3, 2))` -/
def P16843763625711072146.Spec : Prop :=
  ∀ n, P16843763625711072146.a n = (A226540 (n + 2) : ℚ)

end A226540

/-! ## A226540.P13679807920903843518

`A253145(n+1)/A020639(A253145(n+1))`
-/

namespace A226540.P13679807920903843518
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253145 (n + 1) : ℚ) / (A020639 (A253145 (n + 1)).toNat : ℚ)

end

end A226540.P13679807920903843518

namespace A226540

/-- `A253145(n+1)/A020639(A253145(n+1))` -/
def P13679807920903843518.Spec : Prop :=
  ∀ n, P13679807920903843518.a n = (A226540 (n + 2) : ℚ)

end A226540

/-! ## A226540.P122957250442917647

`A161680(n+3)/A020639(A161680(n+3))`
-/

namespace A226540.P122957250442917647
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A161680 (n + 3) : ℚ) / (A020639 (A161680 (n + 3)).toNat : ℚ)

end

end A226540.P122957250442917647

namespace A226540

/-- `A161680(n+3)/A020639(A161680(n+3))` -/
def P122957250442917647.Spec : Prop :=
  ∀ n, P122957250442917647.a n = (A226540 (n + 2) : ℚ)

end A226540

/-! ## A226540.P2310523123657372636

`A179865(n+3)/A020639(A179865(n+3))`
-/

namespace A226540.P2310523123657372636
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A179865 (n + 3) : ℚ) / (A020639 (A179865 (n + 3)).toNat : ℚ)

end

end A226540.P2310523123657372636

namespace A226540

/-- `A179865(n+3)/A020639(A179865(n+3))` -/
def P2310523123657372636.Spec : Prop :=
  ∀ n, P2310523123657372636.a n = (A226540 (n + 2) : ℚ)

end A226540

/-! ## A226540.P5301128815644247943

`(A000096(n+1)+1)/A020639(A000096(n+1)+1)`
-/

namespace A226540.P5301128815644247943
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000096 (n + 1) + 1 : ℚ) / (A020639 (A000096 (n + 1) + 1).toNat : ℚ)

end

end A226540.P5301128815644247943

namespace A226540

/-- `(A000096(n+1)+1)/A020639(A000096(n+1)+1)` -/
def P5301128815644247943.Spec : Prop :=
  ∀ n, P5301128815644247943.a n = (A226540 (n + 2) : ℚ)

end A226540

/-! ## A226540.P12547900529130614321

`A001972(2*(n+1))/A020639(A001972(2*(n+1)))`
-/

namespace A226540.P12547900529130614321
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001972 (2 * (n + 1)) : ℚ) / (A020639 (A001972 (2 * (n + 1))).toNat : ℚ)

end

end A226540.P12547900529130614321

namespace A226540

/-- `A001972(2*(n+1))/A020639(A001972(2*(n+1)))` -/
def P12547900529130614321.Spec : Prop :=
  ∀ n, P12547900529130614321.a n = (A226540 (n + 2) : ℚ)

end A226540

/-! ## A226540.P12763389452588203714

`A008795(2*(n+1))/A020639(A008795(2*(n+1)))`
-/

namespace A226540.P12763389452588203714
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008795 (2 * (n + 1)) : ℚ) / (A020639 (A008795 (2 * (n + 1))).toNat : ℚ)

end

end A226540.P12763389452588203714

namespace A226540

/-- `A008795(2*(n+1))/A020639(A008795(2*(n+1)))` -/
def P12763389452588203714.Spec : Prop :=
  ∀ n, P12763389452588203714.a n = (A226540 (n + 2) : ℚ)

end A226540

/-! ## A226540.P3149768512353209142

`A008805(2*(n+1))/A020639(A008805(2*(n+1)))`
-/

namespace A226540.P3149768512353209142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008805 (2 * (n + 1)) : ℚ) / (A020639 (A008805 (2 * (n + 1))).toNat : ℚ)

end

end A226540.P3149768512353209142

namespace A226540

/-- `A008805(2*(n+1))/A020639(A008805(2*(n+1)))` -/
def P3149768512353209142.Spec : Prop :=
  ∀ n, P3149768512353209142.a n = (A226540 (n + 2) : ℚ)

end A226540

/-! ## A226540.P8015824612074231188

`A260220(2*(n+1))/A020639(A260220(2*(n+1)))`
-/

namespace A226540.P8015824612074231188
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A260220 (2 * (n + 1)) : ℚ) / (A020639 (A260220 (2 * (n + 1))).toNat : ℚ)

end

end A226540.P8015824612074231188

namespace A226540

/-- `A260220(2*(n+1))/A020639(A260220(2*(n+1)))` -/
def P8015824612074231188.Spec : Prop :=
  ∀ n, P8015824612074231188.a n = (A226540 (n + 2) : ℚ)

end A226540

/-! ## A226540.P166624259153612513

`A160791(2*(n+2))/A020639(A160791(2*(n+2)))`
-/

namespace A226540.P166624259153612513
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A160791 (2 * (n + 2)) : ℚ) / (A020639 (A160791 (2 * (n + 2))).toNat : ℚ)

end

end A226540.P166624259153612513

namespace A226540

/-- `A160791(2*(n+2))/A020639(A160791(2*(n+2)))` -/
def P166624259153612513.Spec : Prop :=
  ∀ n, P166624259153612513.a n = (A226540 (n + 2) : ℚ)

end A226540

/-! ## A226540.P14496585006189508829

`A008734(4*(n+1))/A020639(A008734(4*(n+1)))`
-/

namespace A226540.P14496585006189508829
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008734 (4 * (n + 1)) : ℚ) / (A020639 (A008734 (4 * (n + 1))).toNat : ℚ)

end

end A226540.P14496585006189508829

namespace A226540

/-- `A008734(4*(n+1))/A020639(A008734(4*(n+1)))` -/
def P14496585006189508829.Spec : Prop :=
  ∀ n, P14496585006189508829.a n = (A226540 (n + 2) : ℚ)

end A226540

/-! ## A226540.P14973686692263513277

`A055802(2*(n+3))/A020639(A055802(2*(n+3)))`
-/

namespace A226540.P14973686692263513277
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055802 (2 * (n + 3)) : ℚ) / (A020639 (A055802 (2 * (n + 3))).toNat : ℚ)

end

end A226540.P14973686692263513277

namespace A226540

/-- `A055802(2*(n+3))/A020639(A055802(2*(n+3)))` -/
def P14973686692263513277.Spec : Prop :=
  ∀ n, P14973686692263513277.a n = (A226540 (n + 2) : ℚ)

end A226540

/-! ## A226540.P9642437757517295981

`A134519(2*n+3)/A020639(A134519(2*n+3))`
-/

namespace A226540.P9642437757517295981
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134519 (2 * n + 3) : ℚ) / (A020639 (A134519 (2 * n + 3)).toNat : ℚ)

end

end A226540.P9642437757517295981

namespace A226540

/-- `A134519(2*n+3)/A020639(A134519(2*n+3))` -/
def P9642437757517295981.Spec : Prop :=
  ∀ n, P9642437757517295981.a n = (A226540 (n + 2) : ℚ)

end A226540

/-! ## A226540.P6535173168329386533

`A001971(2*n+5)/A020639(A001971(2*n+5))`
-/

namespace A226540.P6535173168329386533
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001971 (2 * n + 5) : ℚ) / (A020639 (A001971 (2 * n + 5)).toNat : ℚ)

end

end A226540.P6535173168329386533

namespace A226540

/-- `A001971(2*n+5)/A020639(A001971(2*n+5))` -/
def P6535173168329386533.Spec : Prop :=
  ∀ n, P6535173168329386533.a n = (A226540 (n + 2) : ℚ)

end A226540

/-! ## A226540.P3332314655345443157

`A322982(A000217(A040000(n)+n))`
-/

namespace A226540.P3332314655345443157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322982 (A000217 (A040000 n + (n : ℤ)).toNat).toNat

end

end A226540.P3332314655345443157

namespace A226540

/-- `A322982(A000217(A040000(n)+n))` -/
def P3332314655345443157.Spec : Prop :=
  ∀ n, P3332314655345443157.a n = A226540 (n + 2)

end A226540

/-! ## A226540.P12832844984399431803

`A117358(2*(n+2)*(n+3))`
-/

namespace A226540.P12832844984399431803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117358 (2 * ((n + 2) * (n + 3)))

end

end A226540.P12832844984399431803

namespace A226540

/-- `A117358(2*(n+2)*(n+3))` -/
def P12832844984399431803.Spec : Prop :=
  ∀ n, P12832844984399431803.a n = A226540 (n + 2)

end A226540

/-! ## A226540.P11904258273220537902

`A032742(C(n+3, 2))`
-/

namespace A226540.P11904258273220537902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (Nat.choose (n + 3) 2)

end

end A226540.P11904258273220537902

namespace A226540

/-- `A032742(C(n+3, 2))` -/
def P11904258273220537902.Spec : Prop :=
  ∀ n, P11904258273220537902.a n = A226540 (n + 2)

end A226540

/-! ## A226540.P6834988603209024864

`A387543(C(n+3, 2))`
-/

namespace A226540.P6834988603209024864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387543 (Nat.choose (n + 3) 2)

end

end A226540.P6834988603209024864

namespace A226540

/-- `A387543(C(n+3, 2))` -/
def P6834988603209024864.Spec : Prop :=
  ∀ n, P6834988603209024864.a n = A226540 (n + 2)

end A226540

/-!
# A226542: Primes p such that p - 1 can be represented as a repdigit number in some base < p which is a power of two.

The programs for A226542, there is no canonical definition to state claims against.
-/

/-! ## A226542.P11272379232973373442

`p?[A242139(n+1)+1]`
-/

namespace A226542.P11272379232973373442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242139 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A226542.P11272379232973373442

/-! ## A226542.P14335594925806215245

`p?[A004442(A242139(n+1))]`
-/

namespace A226542.P14335594925806215245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A242139 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A226542.P14335594925806215245

/-! ## A226542.P7468580328667621268

`p?[A153152(A242139(n+2))]`
-/

namespace A226542.P7468580328667621268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (A242139 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A226542.P7468580328667621268

/-! ## A226542.P7000792853897930200

`record[A001414(A242139(n+3)+1)]`
-/

namespace A226542.P7000792853897930200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A242139 (n + 3) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A226542.P7000792853897930200

/-! ## A226542.P2561007431661418903

`record[A006530(A242139(n+3)+1)]`
-/

namespace A226542.P2561007431661418903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A242139 (n + 3) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A226542.P2561007431661418903

/-!
# A226543: Number of tilings of a 9 X n rectangle using 1 X 1 squares and L-tiles.

The programs for A226543, there is no canonical definition to state claims against.
-/

/-! ## A226543.P12367668472732520354

`A226444(eq[9, A002262(n)])`
-/

namespace A226543.P12367668472732520354
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226444 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A226543.P12367668472732520354

/-!
# A226544: Number of tilings of a 10 X n rectangle using 1 X 1 squares and L-tiles.

The programs for A226544, there is no canonical definition to state claims against.
-/

/-! ## A226544.P1620156622871319248

`A226444(eq[10, A002262(n)])`
-/

namespace A226544.P1620156622871319248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226444 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A226544.P1620156622871319248

/-!
# A226545: Number A(n,k) of squares in all tilings of a k X n rectangle using integer-sided square tiles; square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A226545, there is no canonical definition to state claims against.
-/

/-! ## A226545.P5976291823935516048

`floor(A390086(A007318(n)+1)/2)`
-/

namespace A226545.P5976291823935516048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A390086 (A007318 n + 1).toNat : ℚ) / 2⌋

end

end A226545.P5976291823935516048

/-! ## A226545.P8047310153668235011

`A046800(A155971(n))`
-/

namespace A226545.P8047310153668235011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046800 (A155971 n).toNat

end

end A226545.P8047310153668235011

/-! ## A226545.P8163008543710239806

`A056811(A347973(n))`
-/

namespace A226545.P8163008543710239806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056811 (A347973 n).toNat

end

end A226545.P8163008543710239806

/-! ## A226545.P8864151645709200266

`A319856(A090011(n))`
-/

namespace A226545.P8864151645709200266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319856 (A090011 n).toNat

end

end A226545.P8864151645709200266

/-!
# A226546: Number of squares in all tilings of a 3 X n rectangle using integer-sided square tiles.

The programs for A226546, the canonical program `A226546.P2937955256737092418` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226546 has offset 0).

The definition of A226546 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226546.P2937955256737092418

`ogf((3x+6x^2+x^3)/(1-2x-3x^2+2x^3+6x^4+4x^5+x^6))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226546

/-- `ogf((3x+6x^2+x^3)/(1-2x-3x^2+2x^3+6x^4+4x^5+x^6))` -/
def P2937955256737092418.Spec : Prop :=
  ∀ n, P2937955256737092418.a n = A226546 n

theorem P2937955256737092418.correct : P2937955256737092418.Spec := by
  intro n
  simp only [A226546]

end A226546

/-! ## A226546.P6385343044761525211

`A226545(∑[n+3]+6)`
-/

namespace A226546.P6385343044761525211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226545 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A226546.P6385343044761525211

namespace A226546

/-- `A226545(∑[n+3]+6)` -/
def P6385343044761525211.Spec : Prop :=
  ∀ n, P6385343044761525211.a n = A226546 n

end A226546

/-! ## A226546.P12594539172424166323

`record[A023531(n+3)*A226545(n)]`
-/

namespace A226546.P12594539172424166323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 (n + 3) * A226545 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A226546.P12594539172424166323

namespace A226546

/-- `record[A023531(n+3)*A226545(n)]` -/
def P12594539172424166323.Spec : Prop :=
  ∀ n, P12594539172424166323.a n = A226546 n

end A226546

/-!
# A226547: Number of squares in all tilings of a 4 X n rectangle using integer-sided square tiles.

The programs for A226547, the canonical program `A226547.P5783244819201175984` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226547 has offset 0).

The definition of A226547 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226547.P5783244819201175984

`ogf((4x+9x^2-10x^3-8x^4+6x^5+x^6)/(1-4x-2x^2+12x^3+11x^4-2x^5-10x^6-6x^7+x^8+2x^9+x^10))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226547

/-- `ogf((4x+9x^2-10x^3-8x^4+6x^5+x^6)/(1-4x-2x^2+12x^3+11x^4-2x^5-10x^6-6x^7+x^8+2x^9+x^10))` -/
def P5783244819201175984.Spec : Prop :=
  ∀ n, P5783244819201175984.a n = A226547 n

theorem P5783244819201175984.correct : P5783244819201175984.Spec := by
  intro n
  simp only [A226547]

end A226547

/-! ## A226547.P8106126091042101984

`A226545(A052905(n+2))`
-/

namespace A226547.P8106126091042101984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226545 (A052905 (n + 2)).toNat

end

end A226547.P8106126091042101984

namespace A226547

/-- `A226545(A052905(n+2))` -/
def P8106126091042101984.Spec : Prop :=
  ∀ n, P8106126091042101984.a n = A226547 n

end A226547

/-!
# A226548: Number of squares in all tilings of a 5 X n rectangle using integer-sided square tiles.

The programs for A226548, the canonical program `A226548.P4983305401239796400` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226548 has offset 0).

The definition of A226548 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226548.P4983305401239796400

`ogf((5x+30x^2+6x^3-42x^4-53x^5+18x^6+33x^7+54x^8+28x^9+12x^10+x^11)/(1-4x-10x^2+16x^3+75x^4+90x^5+6x^6-84x^7-97x^8-60x^9-21x^10+14x^11+36x^12+22x^13+13x^14+6x^15+x^16))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226548

/-- `ogf((5x+30x^2+6x^3-42x^4-53x^5+18x^6+33x^7+54x^8+28x^9+12x^10+x^11)/(1-4x-10x^2+16x^3+75x^4+90x^5+6x^6-84x^7-97x^8-60x^9-21x^10+14x^11+36x^12+22x^13+13x^14+6x^15+x^16))` -/
def P4983305401239796400.Spec : Prop :=
  ∀ n, P4983305401239796400.a n = A226548 n

theorem P4983305401239796400.correct : P4983305401239796400.Spec := by
  intro n
  simp only [A226548]

end A226548

/-! ## A226548.P12604395483356792796

`A226545(eq[5, A025581(n)])`
-/

namespace A226548.P12604395483356792796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226545 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A226548.P12604395483356792796

namespace A226548

/-- `A226545(eq[5, A025581(n)])` -/
def P12604395483356792796.Spec : Prop :=
  ∀ n, P12604395483356792796.a n = A226548 n

end A226548

/-!
# A226549: Number of squares in all tilings of a 6 X n rectangle using integer-sided square tiles.

The programs for A226549, there is no canonical definition to state claims against.
-/

/-! ## A226549.P18100906637440056617

`A226545(C(n+7, 2)+n)`
-/

namespace A226549.P18100906637440056617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226545 (Nat.choose (n + 7) 2 + n)

end

end A226549.P18100906637440056617

/-!
# A226550: Number of squares in all tilings of a 7 X n rectangle using integer-sided square tiles.

The programs for A226550, there is no canonical definition to state claims against.
-/

/-! ## A226550.P16551541428698880336

`A226545(eq[7, A002262(n)])`
-/

namespace A226550.P16551541428698880336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226545 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A226550.P16551541428698880336

/-!
# A226551: Number of squares in all tilings of an 8 X n rectangle using integer-sided square tiles.

The programs for A226551, there is no canonical definition to state claims against.
-/

/-! ## A226551.P11464215983946275171

`A226545(A133263(n+8)+6)`
-/

namespace A226551.P11464215983946275171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226545 (A133263 (n + 8) + 6).toNat

end

end A226551.P11464215983946275171

/-!
# A226552: Number of squares in all tilings of a 9 X n rectangle using integer-sided square tiles.

The programs for A226552, there is no canonical definition to state claims against.
-/

/-! ## A226552.P11055791984083592222

`A226545(eq[9, A002262(n)])`
-/

namespace A226552.P11055791984083592222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226545 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A226552.P11055791984083592222

/-!
# A226553: Number of squares in all tilings of a 10 X n rectangle using integer-sided square tiles.

The programs for A226553, there is no canonical definition to state claims against.
-/

/-! ## A226553.P13134797008386685422

`A226545(eq[10, A002262(n)])`
-/

namespace A226553.P13134797008386685422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226545 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A226553.P13134797008386685422

/-!
# A226554: Number of squares in all tilings of an n X n square using integer-sided square tiles.

The programs for A226554, there is no canonical definition to state claims against.
-/

/-! ## A226554.P3334975741659243917

`A226545(∑[4*n])`
-/

namespace A226554.P3334975741659243917
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226545 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A226554.P3334975741659243917

/-! ## A226554.P629921057485983293

`record[A226545(floor(n/2)*(n+1))]`
-/

namespace A226554.P629921057485983293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226545 (⌊(n : ℚ) / 2⌋ * (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A226554.P629921057485983293

/-! ## A226554.P10216362989185462389

`record[A003982(n)*A226545(n)]`
-/

namespace A226554.P10216362989185462389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A226545 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A226554.P10216362989185462389

/-! ## A226554.P16947491677254261013

`record[A214505(n)*A226545(n)]`
-/

namespace A226554.P16947491677254261013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214505 n * A226545 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A226554.P16947491677254261013

/-!
# A226555: Numerators of row sums of the triangular enumeration of rational numbers A226314(n,k) / A054531(n,k), 1 <= k <= n.

The programs for A226555, the canonical program `A226555.P5954910614484465652` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226555 has offset 1).

The definition of A226555 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A226555.P5954910614484465652

`(A344598(n+1)+1)/gcd(2, n)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A226555

/-- `(A344598(n+1)+1)/gcd(2, n)` -/
def P5954910614484465652.Spec : Prop :=
  ∀ n, P5954910614484465652.a n = (A226555 (n + 1) : ℚ)

end A226555

/-! ## A226555.P12590421713483194671

`A145051(A344598(1+n))`
-/

namespace A226555.P12590421713483194671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145051 (A344598 (1 + n)).toNat

end

end A226555.P12590421713483194671

namespace A226555

/-- `A145051(A344598(1+n))` -/
def P12590421713483194671.Spec : Prop :=
  ∀ n, P12590421713483194671.a n = A226555 (n + 1)

end A226555

/-! ## A226555.P3416646237956682069

`A026741(A344598(1+n)+1)`
-/

namespace A226555.P3416646237956682069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A344598 (1 + n) + 1).toNat

end

end A226555.P3416646237956682069

namespace A226555

/-- `A026741(A344598(1+n)+1)` -/
def P3416646237956682069.Spec : Prop :=
  ∀ n, P3416646237956682069.a n = A226555 (n + 1)

end A226555

/-! ## A226555.P17214123838220246613

`A062828(A344598(n+1)+1)`
-/

namespace A226555.P17214123838220246613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062828 (A344598 (n + 1) + 1).toNat

end

end A226555.P17214123838220246613

namespace A226555

/-- `A062828(A344598(n+1)+1)` -/
def P17214123838220246613.Spec : Prop :=
  ∀ n, P17214123838220246613.a n = A226555 (n + 1)

end A226555

/-! ## A226555.P7955170348497109951

`A029579(xor(1, A344598(n+1)))`
-/

namespace A226555.P7955170348497109951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 (Int.xor 1 (A344598 (n + 1))).toNat

end

end A226555.P7955170348497109951

namespace A226555

/-- `A029579(xor(1, A344598(n+1)))` -/
def P7955170348497109951.Spec : Prop :=
  ∀ n, P7955170348497109951.a n = A226555 (n + 1)

end A226555

/-! ## A226555.P12420033737917059113

`A001281(lcm(2, A344598(n+1)+1))`
-/

namespace A226555.P12420033737917059113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (Int.lcm 2 (A344598 (n + 1) + 1))

end

end A226555.P12420033737917059113

namespace A226555

/-- `A001281(lcm(2, A344598(n+1)+1))` -/
def P12420033737917059113.Spec : Prop :=
  ∀ n, P12420033737917059113.a n = A226555 (n + 1)

end A226555

/-!
# A226556: Expansion of f(x, -x^4) / f(-x^2, x^3) in powers of x where f(,) is Ramanujan's general theta function.

The programs for A226556, there is no canonical definition to state claims against.
-/

/-! ## A226556.P11461661331178525465

`(-1)^n*A007325(n)`
-/

namespace A226556.P11461661331178525465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A007325 n

end

end A226556.P11461661331178525465

/-! ## A226556.P9432920452955874983

`A007325(n)*A033999(n)`
-/

namespace A226556.P9432920452955874983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007325 n * A033999 n

end

end A226556.P9432920452955874983

/-! ## A226556.P7794062672368520194

`A007325(n)*A062157(n+1)`
-/

namespace A226556.P7794062672368520194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007325 n * A062157 (n + 1)

end

end A226556.P7794062672368520194

/-! ## A226556.P16921910475603150527

`A007325(n)*A009001(2*n)`
-/

namespace A226556.P16921910475603150527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007325 n * A009001 (2 * n)

end

end A226556.P16921910475603150527

/-! ## A226556.P5581063000955069166

`A007325(n)/A010815(Δ[or(1, n)])`
-/

namespace A226556.P5581063000955069166
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007325 n : ℚ) / (A010815 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ)

end

end A226556.P5581063000955069166

/-! ## A226556.P1862123855589505467

`A007325(n)*A319993(A007947(n+1))`
-/

namespace A226556.P1862123855589505467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007325 n * A319993 (A007947 (n + 1)).toNat

end

end A226556.P1862123855589505467

/-! ## A226556.P2431277118490994050

`A007325(n)/A033999(n+2)`
-/

namespace A226556.P2431277118490994050
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007325 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A226556.P2431277118490994050

/-! ## A226556.P635515016440421133

`A007325(n)*A112299(2*n+1)`
-/

namespace A226556.P635515016440421133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007325 n * A112299 (2 * n + 1)

end

end A226556.P635515016440421133

/-! ## A226556.P15813217020540588106

`A007325(n)*A117373(3*n)`
-/

namespace A226556.P15813217020540588106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007325 n * A117373 (3 * n)

end

end A226556.P15813217020540588106

/-! ## A226556.P6091895979240412780

`A033999(n)*A286509(A046691(n)+2)`
-/

namespace A226556.P6091895979240412780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A286509 (A046691 n + 2).toNat

end

end A226556.P6091895979240412780

/-!
# A226557: a(n) = |A020497(n) - prime(n+4) + 10|.

The programs for A226557, there is no canonical definition to state claims against.
-/

/-! ## A226557.P2395432276957509700

`abs(A020497(n+1)-A172407(n+1))`
-/

namespace A226557.P2395432276957509700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A020497 (n + 1) - A172407 (n + 1)|

end

end A226557.P2395432276957509700

/-! ## A226557.P13021715108067676463

`abs(A008407(n+1)+1-A172407(n+1))`
-/

namespace A226557.P13021715108067676463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008407 (n + 1) + (1 - A172407 (n + 1))|

end

end A226557.P13021715108067676463

/-! ## A226557.P11930499844437011413

`abs(A008407(n+1)-A004442(A172407(n+1)))`
-/

namespace A226557.P11930499844437011413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008407 (n + 1) - A004442 (A172407 (n + 1)).toNat|

end

end A226557.P11930499844437011413

/-!
# A226559: Expansion of f(-x^1, -x^7) * f(-x^2, -x^6) / (f(-x^3, -x^5) * f(-x^4, -x^4)) in powers of x where f(, ) is Ramanujan's general theta function.

The programs for A226559, there is no canonical definition to state claims against.
-/

/-! ## A226559.P1793305229442591427

`A230534(2*n+1)`
-/

namespace A226559.P1793305229442591427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230534 (2 * n + 1)

end

end A226559.P1793305229442591427

/-! ## A226559.P9694004935575454693

`-A092869(2*n+1)`
-/

namespace A226559.P9694004935575454693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A092869 (2 * n + 1)

end

end A226559.P9694004935575454693

/-! ## A226559.P16811213084551904257

`A230535(4*n+3)`
-/

namespace A226559.P16811213084551904257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230535 (4 * n + 3)

end

end A226559.P16811213084551904257

/-!
# A226560: exp( Sum_{n>=1} A226561(n)*x^n/n ), where A226561(n) = Sum_{d|n} d^n*phi(d).

The programs for A226560, there is no canonical definition to state claims against.
-/

/-! ## A226560.P10904143186390381850

`∑{d}[(n*a(n-1))², gcd(n, #)]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A226560.P10904143186390381850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  (n * f1 (n - 1)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Nat.gcd n d

end

end A226560.P10904143186390381850

/-!
# A226561: a(n) = Sum_{d|n} d^n * phi(d), where phi(n) is the Euler totient function A000010(n).

The programs for A226561, the canonical program `A226561.P7529610900374289283` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226561 has offset 1).

The definition of A226561 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, #^(n+1)*A000010(#)]` (program `A226561.P7529610900374289283`, by `A226561.P7529610900374289283.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A226561.P12425540185915831904

`∑{#}[n, ((n+1)/gcd(#+1, n+1))^(n+1)]`
-/

namespace A226561.P12425540185915831904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((n + 1 : ℚ) / (Nat.gcd (k + 1) (n + 1) : ℚ)) ^ (n + 1)

end

end A226561.P12425540185915831904

namespace A226561

/-- `∑{#}[n, ((n+1)/gcd(#+1, n+1))^(n+1)]` -/
def P12425540185915831904.Spec : Prop :=
  ∀ n, P12425540185915831904.a n = (A226561 (n + 1) : ℚ)

end A226561

/-! ## A226561.P7529610900374289283

`∑{d}[n+1, #^(n+1)*A000010(#)]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A226561

/-- `∑{d}[n+1, #^(n+1)*A000010(#)]` -/
def P7529610900374289283.Spec : Prop :=
  ∀ n, P7529610900374289283.a n = A226561 (n + 1)

theorem P7529610900374289283.correct : P7529610900374289283.Spec := by
  intro n
  simp only [A226561, Nat.add_sub_cancel]

end A226561

/-!
# A226562: Numbers which are the sum of two squared primes in exactly three ways (ignoring order).

The programs for A226562, there is no canonical definition to state claims against.
-/

/-! ## A226562.P6455475508845792323

`A248712(A248719(n+2)^A248764(n+1))`
-/

namespace A226562.P6455475508845792323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248712 (SequenceMachineLib.roundAway ((A248719 (n + 2) : ℚ) ^ (A248764 (n + 1) : ℤ))).toNat

end

end A226562.P6455475508845792323

/-!
# A226563: Numbers k such that sum(d|k, sigma(d)^2) is a multiple of k.

The programs for A226563, there is no canonical definition to state claims against.
-/

/-! ## A226563.P6638445142934447245

`A018418(comp[xor(n, 2*n)])`
-/

namespace A226563.P6638445142934447245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018418 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A226563.P6638445142934447245

/-!
# A226567: Numbers k such that 2*k+1 is neither a square nor a prime.

The programs for A226567, the canonical program `A226567.P14814399466170142573` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226567 has offset 1).

The definition of A226567 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A226567.P10748753317519417284

`comp[A326583(1+n)]`
-/

namespace A226567.P10748753317519417284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326583 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A226567.P10748753317519417284

namespace A226567

/-- `comp[A326583(1+n)]` -/
def P10748753317519417284.Spec : Prop :=
  ∀ n, (P10748753317519417284.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P5473823618396799026

`floor(A082686(n+1)/2)`
-/

namespace A226567.P5473823618396799026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A082686 (n + 1) : ℚ) / 2⌋

end

end A226567.P5473823618396799026

namespace A226567

/-- `floor(A082686(n+1)/2)` -/
def P5473823618396799026.Spec : Prop :=
  ∀ n, P5473823618396799026.a n = A226567 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5473823618396799026.correct : P5473823618396799026.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226567] [A226567.P5473823618396799026.a, A226567.P14814399466170142573.f1, A226567.P14814399466170142573.f2, A226567.P14814399466170142573.a] [A003982, A003982.P6136202056268562101.a, A082686, A082686.P7085759963606305548.a, A101264, A101264.P9977125953316836564.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A226567

/-! ## A226567.P9967909674483649066

`comp[floor(A326581(n+1)/2)]`
-/

namespace A226567.P9967909674483649066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A326581 (n + 1) : ℚ) / 2⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A226567.P9967909674483649066

namespace A226567

/-- `comp[floor(A326581(n+1)/2)]` -/
def P9967909674483649066.Spec : Prop :=
  ∀ n, (P9967909674483649066.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P767243485006125198

`comp[∪[2*n, A222030(n)]-1]/2`
-/

namespace A226567.P767243485006125198
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222030 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n : ℤ) - 1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℚ) / 2

end

end A226567.P767243485006125198

namespace A226567

/-- `comp[∪[2*n, A222030(n)]-1]/2` -/
def P767243485006125198.Spec : Prop :=
  ∀ n, P767243485006125198.a n = (A226567 (n + 1) : ℚ)

end A226567

/-! ## A226567.P14814399466170142573

`eq[A003982(n), A101264(n)]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A226567

/-- `eq[A003982(n), A101264(n)]` -/
def P14814399466170142573.Spec : Prop :=
  ∀ n, (P14814399466170142573.a n : ℤ) = A226567 (n + 1)

theorem P14814399466170142573.correct : P14814399466170142573.Spec := by
  intro n
  simp only [A226567, Nat.add_sub_cancel]

end A226567

/-! ## A226567.P787124163610061205

`lt[1, A053186(A278223(n+1))]`
-/

namespace A226567.P787124163610061205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053186 (A278223 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A226567.P787124163610061205

namespace A226567

/-- `lt[1, A053186(A278223(n+1))]` -/
def P787124163610061205.Spec : Prop :=
  ∀ n, (P787124163610061205.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P8461513492997131411

`lt[0, A285069(A000005(2*n+1))]`
-/

namespace A226567.P8461513492997131411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285069 (A000005 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A226567.P8461513492997131411

namespace A226567

/-- `lt[0, A285069(A000005(2*n+1))]` -/
def P8461513492997131411.Spec : Prop :=
  ∀ n, (P8461513492997131411.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P4731691115553877975

`lt[20, A001938(A000005(n+1+n))]`
-/

namespace A226567.P4731691115553877975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  20

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001938 (A000005 (n + 1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A226567.P4731691115553877975

namespace A226567

/-- `lt[20, A001938(A000005(n+1+n))]` -/
def P4731691115553877975.Spec : Prop :=
  ∀ n, (P4731691115553877975.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P9978281401480573070

`lt[2, A002033(A000005(2*n+1)+1)]`
-/

namespace A226567.P9978281401480573070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 (A000005 (2 * n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A226567.P9978281401480573070

namespace A226567

/-- `lt[2, A002033(A000005(2*n+1)+1)]` -/
def P9978281401480573070.Spec : Prop :=
  ∀ n, (P9978281401480573070.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P2082004496962747786

`lt[5, A085750(A000005(2*n+1)+1)]`
-/

namespace A226567.P2082004496962747786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085750 (A000005 (2 * n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A226567.P2082004496962747786

namespace A226567

/-- `lt[5, A085750(A000005(2*n+1)+1)]` -/
def P2082004496962747786.Spec : Prop :=
  ∀ n, (P2082004496962747786.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P2896609190118148603

`lt[3, A109771(A000005(2*n+1)+1)/4]`
-/

namespace A226567.P2896609190118148603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109771 (A000005 (2 * n + 1) + 1).toNat : ℚ) / 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A226567.P2896609190118148603

namespace A226567

/-- `lt[3, A109771(A000005(2*n+1)+1)/4]` -/
def P2896609190118148603.Spec : Prop :=
  ∀ n, (P2896609190118148603.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P8527987728523118202

`eq[A101264(n), A286100(n+1)]`
-/

namespace A226567.P8527987728523118202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286100 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A226567.P8527987728523118202

namespace A226567

/-- `eq[A101264(n), A286100(n+1)]` -/
def P8527987728523118202.Spec : Prop :=
  ∀ n, (P8527987728523118202.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P6238752405055435321

`lt[4, A320098(A320111(2*n+1))]`
-/

namespace A226567.P6238752405055435321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320098 (A320111 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A226567.P6238752405055435321

namespace A226567

/-- `lt[4, A320098(A320111(2*n+1))]` -/
def P6238752405055435321.Spec : Prop :=
  ∀ n, (P6238752405055435321.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P4757802803337000978

`eq[A003982(n), A211173(n)]`
-/

namespace A226567.P4757802803337000978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211173 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A226567.P4757802803337000978

namespace A226567

/-- `eq[A003982(n), A211173(n)]` -/
def P4757802803337000978.Spec : Prop :=
  ∀ n, (P4757802803337000978.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P16348807376751043269

`eq[A003982(n), A286680(n)]`
-/

namespace A226567.P16348807376751043269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286680 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A226567.P16348807376751043269

namespace A226567

/-- `eq[A003982(n), A286680(n)]` -/
def P16348807376751043269.Spec : Prop :=
  ∀ n, (P16348807376751043269.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P16876952396678482704

`eq[A211173(n), A286100(n+1)]`
-/

namespace A226567.P16876952396678482704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211173 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286100 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A226567.P16876952396678482704

namespace A226567

/-- `eq[A211173(n), A286100(n+1)]` -/
def P16876952396678482704.Spec : Prop :=
  ∀ n, (P16876952396678482704.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P15318325318822386292

`eq[A286100(n+1), A286680(n)]`
-/

namespace A226567.P15318325318822386292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286100 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286680 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A226567.P15318325318822386292

namespace A226567

/-- `eq[A286100(n+1), A286680(n)]` -/
def P15318325318822386292.Spec : Prop :=
  ∀ n, (P15318325318822386292.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P1608862761997744682

`lt[3*n, ∏{d}[2*n+1, -#]]`
-/

namespace A226567.P1608862761997744682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f3 n), (-(d : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A226567.P1608862761997744682

namespace A226567

/-- `lt[3*n, ∏{d}[2*n+1, -#]]` -/
def P1608862761997744682.Spec : Prop :=
  ∀ n, (P1608862761997744682.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P172065595568336421

`eq[A003982(n), A112448(n)]`
-/

namespace A226567.P172065595568336421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112448 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A226567.P172065595568336421

namespace A226567

/-- `eq[A003982(n), A112448(n)]` -/
def P172065595568336421.Spec : Prop :=
  ∀ n, (P172065595568336421.a n : ℤ) = A226567 (n + 1)

end A226567

/-! ## A226567.P13897075725175127691

`eq[A003982(n), A085090(n+1)]`
-/

namespace A226567.P13897075725175127691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085090 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A226567.P13897075725175127691

namespace A226567

/-- `eq[A003982(n), A085090(n+1)]` -/
def P13897075725175127691.Spec : Prop :=
  ∀ n, (P13897075725175127691.a n : ℤ) = A226567 (n + 1)

end A226567

/-!
# A226569: Inverse permutation to A226532.

The programs for A226569, there is no canonical definition to state claims against.
-/

/-! ## A226569.P13135565761485925053

`A053585(n+1)*A334990(n+1)`
-/

namespace A226569.P13135565761485925053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053585 (n + 1) * A334990 (n + 1)

end

end A226569.P13135565761485925053

/-! ## A226569.P2173703332812067690

`lcm(A053585(A000027(n+1)), A334990(n+1))`
-/

namespace A226569.P2173703332812067690
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A053585 (A000027 (n + 1)).toNat) (A334990 (n + 1))

end

end A226569.P2173703332812067690

/-! ## A226569.P15417637967579379491

`lcm(A334990(n+1)%A017005(n), A053585(n+1))`
-/

namespace A226569.P15417637967579379491
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (Int.tmod (A334990 (n + 1)) (A017005 n)) (A053585 (n + 1))

end

end A226569.P15417637967579379491

/-! ## A226569.P17613785440134299032

`A335049(n+1)/A096815(A335095(2*n))`
-/

namespace A226569.P17613785440134299032
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A335049 (n + 1) : ℚ) / (A096815 (A335095 (2 * n)).toNat : ℚ)

end

end A226569.P17613785440134299032

/-!
# A226570: a(n) = Sum_{k=1..n} (k+1)! mod n.

The programs for A226570, the canonical program `A226570.P10213379658734750824` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226570 has offset 1).

The definition of A226570 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A226570.P10213379658734750824

`(A067462(n+1)+n)%(n+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A226570

/-- `(A067462(n+1)+n)%(n+1)` -/
def P10213379658734750824.Spec : Prop :=
  ∀ n, P10213379658734750824.a n = A226570 (n + 1)

theorem P10213379658734750824.correct : P10213379658734750824.Spec := by
  intro n
  simp only [A226570, Nat.add_sub_cancel]

end A226570

/-! ## A226570.P8817822577304916205

`(A049782(n+1)+n-1)%(n+1)`
-/

namespace A226570.P8817822577304916205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A049782 (n + 1) + (n : ℤ) - 1) (n + 1 : ℤ)

end

end A226570.P8817822577304916205

namespace A226570

/-- `(A049782(n+1)+n-1)%(n+1)` -/
def P8817822577304916205.Spec : Prop :=
  ∀ n, P8817822577304916205.a n = A226570 (n + 1)

end A226570

/-! ## A226570.P5985961821597569115

`(2*n+A049782(1+n))%(n+1)`
-/

namespace A226570.P5985961821597569115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((2 * n : ℤ) + A049782 (1 + n)) (n + 1 : ℤ)

end

end A226570.P5985961821597569115

namespace A226570

/-- `(2*n+A049782(1+n))%(n+1)` -/
def P5985961821597569115.Spec : Prop :=
  ∀ n, P5985961821597569115.a n = A226570 (n + 1)

end A226570

/-! ## A226570.P12652740180783181352

`(A049782(n+1)+A005843(n))%(n+1)`
-/

namespace A226570.P12652740180783181352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A049782 (n + 1) + A005843 n) (n + 1 : ℤ)

end

end A226570.P12652740180783181352

namespace A226570

/-- `(A049782(n+1)+A005843(n))%(n+1)` -/
def P12652740180783181352.Spec : Prop :=
  ∀ n, P12652740180783181352.a n = A226570 (n + 1)

end A226570

/-! ## A226570.P926036002566680037

`(A049782(n+1)+record[A114112(n+1)])%(n+1)`
-/

namespace A226570.P926036002566680037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A049782 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (n + 1 : ℤ)

end

end A226570.P926036002566680037

namespace A226570

/-- `(A049782(n+1)+record[A114112(n+1)])%(n+1)` -/
def P926036002566680037.Spec : Prop :=
  ∀ n, P926036002566680037.a n = A226570 (n + 1)

end A226570

/-! ## A226570.P3371475224541827434

`(2*n-A216369(2*(n+1)))%(n+1)`
-/

namespace A226570.P3371475224541827434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((2 * n : ℤ) - A216369 (2 * (n + 1))) (n + 1 : ℤ)

end

end A226570.P3371475224541827434

namespace A226570

/-- `(2*n-A216369(2*(n+1)))%(n+1)` -/
def P3371475224541827434.Spec : Prop :=
  ∀ n, P3371475224541827434.a n = A226570 (n + 1)

end A226570

/-! ## A226570.P1159901994198849661

`A025581(A000217(n)-A067462(n+1))`
-/

namespace A226570.P1159901994198849661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A000217 n - A067462 (n + 1)).toNat

end

end A226570.P1159901994198849661

namespace A226570

/-- `A025581(A000217(n)-A067462(n+1))` -/
def P1159901994198849661.Spec : Prop :=
  ∀ n, P1159901994198849661.a n = A226570 (n + 1)

end A226570

/-! ## A226570.P2396764637194463114

`(∑[n!]-2)%(n+1)`
-/

namespace A226570.P2396764637194463114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2) (n + 1 : ℤ)

end

end A226570.P2396764637194463114

namespace A226570

/-- `(∑[n!]-2)%(n+1)` -/
def P2396764637194463114.Spec : Prop :=
  ∀ n, P2396764637194463114.a n = A226570 (n + 1)

end A226570

/-! ## A226570.P11744684977783451776

`∑[or(1, n!)]%(n+1)`
-/

namespace A226570.P11744684977783451776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (Nat.factorial n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1)

end

end A226570.P11744684977783451776

namespace A226570

/-- `∑[or(1, n!)]%(n+1)` -/
def P11744684977783451776.Spec : Prop :=
  ∀ n, (P11744684977783451776.a n : ℤ) = A226570 (n + 1)

end A226570

/-! ## A226570.P15614206072731557297

`A036782(n)%(n+1)`
-/

namespace A226570.P15614206072731557297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036782 n) (n + 1 : ℤ)

end

end A226570.P15614206072731557297

namespace A226570

/-- `A036782(n)%(n+1)` -/
def P15614206072731557297.Spec : Prop :=
  ∀ n, P15614206072731557297.a n = A226570 (n + 1)

end A226570

/-!
# A226575: Ordered excesses of internal lattice point counts of scaled up primitive Pythagorean triangles (PPT's) (see comments).

The programs for A226575, there is no canonical definition to state claims against.
-/

/-! ## A226575.P11729507596602346283

`A008904(A006880(n))*A056371(n+2)`
-/

namespace A226575.P11729507596602346283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008904 (A006880 n).toNat * A056371 (n + 2)

end

end A226575.P11729507596602346283

/-! ## A226575.P5450866860230260730

`A001223(A185891(n+1))*A359682(3*n)`
-/

namespace A226575.P5450866860230260730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (A185891 (n + 1)).toNat * A359682 (3 * n)

end

end A226575.P5450866860230260730

/-!
# A226576: Smallest number of integer-sided squares needed to tile a 3 X n rectangle.

The programs for A226576, the canonical program `A226576.P11703242237510139500` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226576 has offset 0).

The definition of A226576 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226576.P11703242237510139500

`1+a(n-3)` with `a(0)=0, a(1)=3, a(2)=3`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226576

/-- `1+a(n-3)` -/
def P11703242237510139500.Spec : Prop :=
  ∀ n, (P11703242237510139500.a n : ℤ) = A226576 n

theorem P11703242237510139500.correct : P11703242237510139500.Spec := by
  intro n
  simp only [A226576]

end A226576

/-! ## A226576.P11548489924250099300

`ogf((3x-2x^3)/(1-x-x^3+x^4))`
-/

namespace A226576.P11548489924250099300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 0, -2] [1, -1, 0, -1, 1] n

end

end A226576.P11548489924250099300

namespace A226576

/-- `ogf((3x-2x^3)/(1-x-x^3+x^4))` -/
def P11548489924250099300.Spec : Prop :=
  ∀ n, P11548489924250099300.a n = A226576 n

/-- Found by the tactic `generating_function`. -/
theorem P11548489924250099300.correct : P11548489924250099300.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A226576, Nat.add_sub_cancel, A226576.P11548489924250099300.a, A226576.P11703242237510139500.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A226576

/-! ## A226576.P6185005068748069350

`3*floor((n+2)/3)-2*floor(n/3)`
-/

namespace A226576.P6185005068748069350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ⌊(n + 2 : ℚ) / 3⌋ - 2 * ⌊(n : ℚ) / 3⌋

end

end A226576.P6185005068748069350

namespace A226576

/-- `3*floor((n+2)/3)-2*floor(n/3)` -/
def P6185005068748069350.Spec : Prop :=
  ∀ n, P6185005068748069350.a n = A226576 n

end A226576

/-! ## A226576.P5839060151428221851

`3-floor(gcd(3, n)-n/3)`
-/

namespace A226576.P5839060151428221851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ⌊(Nat.gcd 3 n : ℚ) - (n : ℚ) / 3⌋

end

end A226576.P5839060151428221851

namespace A226576

/-- `3-floor(gcd(3, n)-n/3)` -/
def P5839060151428221851.Spec : Prop :=
  ∀ n, P5839060151428221851.a n = A226576 n

end A226576

/-! ## A226576.P1221549328640987843

`∑[floor(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=0, a(3)=-2`

`floor` is left out, it is the identity on integers.
-/

namespace A226576.P1221549328640987843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 0, -2] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A226576.P1221549328640987843

namespace A226576

/-- `∑[floor(a(n-3))]` -/
def P1221549328640987843.Spec : Prop :=
  ∀ n, P1221549328640987843.a n = A226576 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1221549328640987843.correct : P1221549328640987843.Spec := by
  sequence_tactic Tactics.keepers_merged [A226576] [A226576.P1221549328640987843.f1, A226576.P1221549328640987843.a, A226576.P11703242237510139500.a] []

end A226576

/-! ## A226576.P9707376188881156064

`abs(xor(-1, a(n-3)))` with `a(0)=0, a(1)=3, a(2)=3`
-/

namespace A226576.P9707376188881156064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 3] fun n a =>
  |Int.xor (-1) (a (n - 3))|

end

end A226576.P9707376188881156064

namespace A226576

/-- `abs(xor(-1, a(n-3)))` -/
def P9707376188881156064.Spec : Prop :=
  ∀ n, P9707376188881156064.a n = A226576 n

end A226576

/-! ## A226576.P4005280810733734743

`-xor(-1, a(n-3))` with `a(0)=0, a(1)=3, a(2)=3`
-/

namespace A226576.P4005280810733734743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 3] fun n a =>
  -Int.xor (-1) (a (n - 3))

end

end A226576.P4005280810733734743

namespace A226576

/-- `-xor(-1, a(n-3))` -/
def P4005280810733734743.Spec : Prop :=
  ∀ n, P4005280810733734743.a n = A226576 n

end A226576

/-! ## A226576.P16300344814166007833

`(dr(Δ[n^6])+n-1)/3`
-/

namespace A226576.P16300344814166007833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 6

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digitalRoot ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℤ) + ((n : ℤ) - 1) : ℚ) / 3

end

end A226576.P16300344814166007833

namespace A226576

/-- `(dr(Δ[n^6])+n-1)/3` -/
def P16300344814166007833.Spec : Prop :=
  ∀ n, P16300344814166007833.a n = (A226576 n : ℚ)

end A226576

/-! ## A226576.P639039592095466445

`1-Δ[a(n-3)-n]` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A226576.P639039592095466445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 0] fun n f1 =>
  f1 (n - 3) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A226576.P639039592095466445

namespace A226576

/-- `1-Δ[a(n-3)-n]` -/
def P639039592095466445.Spec : Prop :=
  ∀ n, P639039592095466445.a n = A226576 n

/-- Found by the tactic `keepers_merged`. -/
theorem P639039592095466445.correct : P639039592095466445.Spec := by
  sequence_tactic Tactics.keepers_merged [A226576] [A226576.P639039592095466445.f1, A226576.P639039592095466445.a, A226576.P11703242237510139500.a] []

end A226576

/-! ## A226576.P11063046344958474735

`∑[1-a(n-1)-a(n-2)]` with `a(0)=0, a(1)=3, a(2)=0`
-/

namespace A226576.P11063046344958474735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 0] fun n f1 =>
  1 - f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A226576.P11063046344958474735

namespace A226576

/-- `∑[1-a(n-1)-a(n-2)]` -/
def P11063046344958474735.Spec : Prop :=
  ∀ n, P11063046344958474735.a n = A226576 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11063046344958474735.correct : P11063046344958474735.Spec := by
  sequence_tactic Tactics.keepers_merged [A226576] [A226576.P11063046344958474735.f1, A226576.P11063046344958474735.a, A226576.P11703242237510139500.a] []

end A226576

/-! ## A226576.P7579573342675929357

`4-(a(n-1)-(n-a(n-2)))` with `a(0)=0, a(1)=3`
-/

namespace A226576.P7579573342675929357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n a =>
  4 - (a (n - 1) - ((n : ℤ) - a (n - 2)))

end

end A226576.P7579573342675929357

namespace A226576

/-- `4-(a(n-1)-(n-a(n-2)))` -/
def P7579573342675929357.Spec : Prop :=
  ∀ n, P7579573342675929357.a n = A226576 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7579573342675929357.correct : P7579573342675929357.Spec := by
  sequence_tactic Tactics.keepers_merged [A226576] [A226576.P7579573342675929357.a, A226576.P11703242237510139500.a] []

end A226576

/-! ## A226576.P17524277797587068316

`A027656(2*a(n-3))` with `a(0)=0, a(1)=3, a(2)=3`
-/

namespace A226576.P17524277797587068316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 3] fun n a =>
  A027656 (2 * a (n - 3)).toNat

end

end A226576.P17524277797587068316

namespace A226576

/-- `A027656(2*a(n-3))` -/
def P17524277797587068316.Spec : Prop :=
  ∀ n, P17524277797587068316.a n = A226576 n

end A226576

/-! ## A226576.P2311453467966484232

`A028242(2*a(n-3))` with `a(0)=0, a(1)=3, a(2)=3`
-/

namespace A226576.P2311453467966484232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 3] fun n a =>
  A028242 (2 * a (n - 3)).toNat

end

end A226576.P2311453467966484232

namespace A226576

/-- `A028242(2*a(n-3))` -/
def P2311453467966484232.Spec : Prop :=
  ∀ n, P2311453467966484232.a n = A226576 n

end A226576

/-! ## A226576.P1127466233703308774

`A097065(2*a(n-3))` with `a(0)=0, a(1)=3, a(2)=3`
-/

namespace A226576.P1127466233703308774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 3] fun n a =>
  A097065 (2 * a (n - 3)).toNat

end

end A226576.P1127466233703308774

namespace A226576

/-- `A097065(2*a(n-3))` -/
def P1127466233703308774.Spec : Prop :=
  ∀ n, P1127466233703308774.a n = A226576 n

end A226576

/-! ## A226576.P6785563026876335994

`A110514(2*a(n-3))` with `a(0)=0, a(1)=3, a(2)=3`
-/

namespace A226576.P6785563026876335994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 3] fun n a =>
  A110514 (2 * a (n - 3)).toNat

end

end A226576.P6785563026876335994

namespace A226576

/-- `A110514(2*a(n-3))` -/
def P6785563026876335994.Spec : Prop :=
  ∀ n, P6785563026876335994.a n = A226576 n

end A226576

/-! ## A226576.P10313661389827473651

`A267182(A066481(n+3))`
-/

namespace A226576.P10313661389827473651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267182 (A066481 (n + 3)).toNat

end

end A226576.P10313661389827473651

namespace A226576

/-- `A267182(A066481(n+3))` -/
def P10313661389827473651.Spec : Prop :=
  ∀ n, P10313661389827473651.a n = A226576 n

end A226576

/-! ## A226576.P11535980407087999045

`A084964(A322042(n+2))`
-/

namespace A226576.P11535980407087999045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084964 (A322042 (n + 2)).toNat

end

end A226576.P11535980407087999045

namespace A226576

/-- `A084964(A322042(n+2))` -/
def P11535980407087999045.Spec : Prop :=
  ∀ n, P11535980407087999045.a n = A226576 n

end A226576

/-! ## A226576.P6594326588072313350

`A171088(A113655(n+2))`
-/

namespace A226576.P6594326588072313350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171088 (A113655 (n + 2)).toNat

end

end A226576.P6594326588072313350

namespace A226576

/-- `A171088(A113655(n+2))` -/
def P6594326588072313350.Spec : Prop :=
  ∀ n, P6594326588072313350.a n = A226576 n

end A226576

/-! ## A226576.P4958902333413343002

`A047878(A330396(A011655(n+1)+n+1))`
-/

namespace A226576.P4958902333413343002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047878 (A330396 (A011655 (n + 1) + (n + 1 : ℤ)).toNat).toNat

end

end A226576.P4958902333413343002

namespace A226576

/-- `A047878(A330396(A011655(n+1)+n+1))` -/
def P4958902333413343002.Spec : Prop :=
  ∀ n, P4958902333413343002.a n = A226576 n

end A226576

/-!
# A226577: Smallest number of integer-sided squares needed to tile a 4 X n rectangle.

The programs for A226577, the canonical program `A226577.P13880256772740066255` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226577 has offset 0).

The definition of A226577 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226577.P13880256772740066255

`1+a(n-4)` with `a(0)=0, a(1)=4, a(2)=2, a(3)=4`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226577

/-- `1+a(n-4)` -/
def P13880256772740066255.Spec : Prop :=
  ∀ n, (P13880256772740066255.a n : ℤ) = A226577 n

theorem P13880256772740066255.correct : P13880256772740066255.Spec := by
  intro n
  simp only [A226577]

end A226577

/-! ## A226577.P12663115625084014846

`ogf((4x-2x^2+2x^3-3x^4)/(1-x-x^4+x^5))`
-/

namespace A226577.P12663115625084014846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, -2, 2, -3] [1, -1, 0, 0, -1, 1] n

end

end A226577.P12663115625084014846

namespace A226577

/-- `ogf((4x-2x^2+2x^3-3x^4)/(1-x-x^4+x^5))` -/
def P12663115625084014846.Spec : Prop :=
  ∀ n, P12663115625084014846.a n = A226577 n

/-- Found by the tactic `generating_function`. -/
theorem P12663115625084014846.correct : P12663115625084014846.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A226577, Nat.add_sub_cancel, A226577.P12663115625084014846.a, A226577.P13880256772740066255.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A226577

/-! ## A226577.P14832729365941059206

`∑[floor(a(n-4))]` with `a(0)=0, a(1)=4, a(2)=-2, a(3)=2, a(4)=-3`

`floor` is left out, it is the identity on integers.
-/

namespace A226577.P14832729365941059206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 4, -2, 2, -3] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A226577.P14832729365941059206

namespace A226577

/-- `∑[floor(a(n-4))]` -/
def P14832729365941059206.Spec : Prop :=
  ∀ n, P14832729365941059206.a n = A226577 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14832729365941059206.correct : P14832729365941059206.Spec := by
  sequence_tactic Tactics.keepers_merged [A226577] [A226577.P14832729365941059206.f1, A226577.P14832729365941059206.a, A226577.P13880256772740066255.a] []

end A226577

/-! ## A226577.P8271424599871409251

`a(n-1)-(a(n-5)-a(n-4))` with `a(0)=0, a(1)=4, a(2)=2, a(3)=4, a(4)=1`
-/

namespace A226577.P8271424599871409251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4, 2, 4, 1] fun n a =>
  a (n - 1) - (a (n - 5) - a (n - 4))

end

end A226577.P8271424599871409251

namespace A226577

/-- `a(n-1)-(a(n-5)-a(n-4))` -/
def P8271424599871409251.Spec : Prop :=
  ∀ n, P8271424599871409251.a n = A226577 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8271424599871409251.correct : P8271424599871409251.Spec := by
  sequence_tactic Tactics.keepers_merged [A226577] [A226577.P8271424599871409251.a, A226577.P13880256772740066255.a] []

end A226577

/-! ## A226577.P9715670796557109467

`A002265(n)+log2(A177499(n))`
-/

namespace A226577.P9715670796557109467
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A002265 n : ℝ) + Real.logb 2 (A177499 n : ℝ)

end

end A226577.P9715670796557109467

namespace A226577

/-- `A002265(n)+log2(A177499(n))` -/
def P9715670796557109467.Spec : Prop :=
  ∀ n, P9715670796557109467.a n = (A226577 n : ℝ)

end A226577

/-! ## A226577.P3980022905447956126

`A168284(n+1)-A055264(n)`
-/

namespace A226577.P3980022905447956126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168284 (n + 1) - A055264 n

end

end A226577.P3980022905447956126

namespace A226577

/-- `A168284(n+1)-A055264(n)` -/
def P3980022905447956126.Spec : Prop :=
  ∀ n, P3980022905447956126.a n = A226577 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3980022905447956126.correct : P3980022905447956126.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226577] [A226577.P3980022905447956126.a, A226577.P13880256772740066255.a] [A055264, A055264.P2698837186740764460.a, A168284, A168284.P593276418060880336.a]

end A226577

/-! ## A226577.P17048755716068112241

`A168199(n+1)-A160186(n)`
-/

namespace A226577.P17048755716068112241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168199 (n + 1) - A160186 n

end

end A226577.P17048755716068112241

namespace A226577

/-- `A168199(n+1)-A160186(n)` -/
def P17048755716068112241.Spec : Prop :=
  ∀ n, P17048755716068112241.a n = A226577 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17048755716068112241.correct : P17048755716068112241.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226577] [A226577.P17048755716068112241.a, A226577.P13880256772740066255.a] [A160186, A160186.P10893930691961378422.a, A168199, A168199.P10947129303898864519.a]

end A226577

/-! ## A226577.P13640499553132717716

`A056991(A163980(n+1)-n)-A163980(n+1)`
-/

namespace A226577.P13640499553132717716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056991 (A163980 (n + 1) - (n : ℤ)).toNat - A163980 (n + 1)

end

end A226577.P13640499553132717716

namespace A226577

/-- `A056991(A163980(n+1)-n)-A163980(n+1)` -/
def P13640499553132717716.Spec : Prop :=
  ∀ n, P13640499553132717716.a n = A226577 n

end A226577

/-! ## A226577.P18428335320070139628

`A246552(n+1)+3*n%2`
-/

namespace A226577.P18428335320070139628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246552 (n + 1) + ((3 * (n % 2) : ℕ) : ℤ)

end

end A226577.P18428335320070139628

namespace A226577

/-- `A246552(n+1)+3*n%2` -/
def P18428335320070139628.Spec : Prop :=
  ∀ n, P18428335320070139628.a n = A226577 n

end A226577

/-! ## A226577.P13190583680717212121

`A059169(n+2)+4-gcd(4, n)`
-/

namespace A226577.P13190583680717212121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059169 (n + 2) + (4 - (Nat.gcd 4 n : ℤ))

end

end A226577.P13190583680717212121

namespace A226577

/-- `A059169(n+2)+4-gcd(4, n)` -/
def P13190583680717212121.Spec : Prop :=
  ∀ n, P13190583680717212121.a n = A226577 n

end A226577

/-! ## A226577.P679101133816373822

`A002265(n+3)+A176895(n)-1`
-/

namespace A226577.P679101133816373822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (n + 3) + (A176895 n - 1)

end

end A226577.P679101133816373822

namespace A226577

/-- `A002265(n+3)+A176895(n)-1` -/
def P679101133816373822.Spec : Prop :=
  ∀ n, P679101133816373822.a n = A226577 n

end A226577

/-! ## A226577.P4318061089066864451

`A226581(2*n)`
-/

namespace A226577.P4318061089066864451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226581 (2 * n)

end

end A226577.P4318061089066864451

namespace A226577

/-- `A226581(2*n)` -/
def P4318061089066864451.Spec : Prop :=
  ∀ n, P4318061089066864451.a n = A226577 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4318061089066864451.correct : P4318061089066864451.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A226577] [A226577.P4318061089066864451.a, A226577.P13880256772740066255.a] [A226581, A226581.P8721156269348715464.a]

end A226577

/-! ## A226577.P539331097669445857

`A226581(A008602(n)/2)-n`
-/

namespace A226577.P539331097669445857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226581 (SequenceMachineLib.roundAway ((A008602 n : ℚ) / 2)).toNat - (n : ℤ)

end

end A226577.P539331097669445857

namespace A226577

/-- `A226581(A008602(n)/2)-n` -/
def P539331097669445857.Spec : Prop :=
  ∀ n, P539331097669445857.a n = A226577 n

end A226577

/-! ## A226577.P13749584577094205294

`A113881(A052905(n)+2)-A000038(n)`
-/

namespace A226577.P13749584577094205294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113881 (A052905 n + 2).toNat - A000038 n

end

end A226577.P13749584577094205294

namespace A226577

/-- `A113881(A052905(n)+2)-A000038(n)` -/
def P13749584577094205294.Spec : Prop :=
  ∀ n, P13749584577094205294.a n = A226577 n

end A226577

/-!
# A226578: Smallest number of integer-sided squares needed to tile a 5 X n rectangle.

The programs for A226578, the canonical program `A226578.P14544282390232198381` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226578 has offset 0).

The definition of A226578 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226578.P14544282390232198381

`1+a(n-5)` with `a(0)=0, a(1)=5, a(2)=4, a(3)=4, a(4)=5, a(5)=1, a(6)=5`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226578

/-- `1+a(n-5)` -/
def P14544282390232198381.Spec : Prop :=
  ∀ n, (P14544282390232198381.a n : ℤ) = A226578 n

theorem P14544282390232198381.correct : P14544282390232198381.Spec := by
  intro n
  simp only [A226578]

end A226578

/-! ## A226578.P4051506844017476889

`ogf((5x-x^2+x^4-4x^5-x^6+x^7)/(1-x-x^5+x^6))`
-/

namespace A226578.P4051506844017476889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, -1, 0, 1, -4, -1, 1] [1, -1, 0, 0, 0, -1, 1] n

end

end A226578.P4051506844017476889

namespace A226578

/-- `ogf((5x-x^2+x^4-4x^5-x^6+x^7)/(1-x-x^5+x^6))` -/
def P4051506844017476889.Spec : Prop :=
  ∀ n, P4051506844017476889.a n = A226578 n

/-- Found by the tactic `generating_function`. -/
theorem P4051506844017476889.correct : P4051506844017476889.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A226578, Nat.add_sub_cancel, A226578.P4051506844017476889.a, A226578.P14544282390232198381.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A226578

/-! ## A226578.P8202922339374210062

`A226583(2*n)`
-/

namespace A226578.P8202922339374210062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226583 (2 * n)

end

end A226578.P8202922339374210062

namespace A226578

/-- `A226583(2*n)` -/
def P8202922339374210062.Spec : Prop :=
  ∀ n, P8202922339374210062.a n = A226578 n

end A226578

/-!
# A226579: Smallest number of integer-sided squares needed to tile a 6 X n rectangle.

The programs for A226579, the canonical program `A226579.P1140982492837380230` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226579 has offset 0).

The definition of A226579 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226579.P1140982492837380230

`1+a(n-6)` with `a(0)=0, a(1)=6, a(2)=3, a(3)=2, a(4)=3, a(5)=5, a(6)=1, a(7)=5`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226579

/-- `1+a(n-6)` -/
def P1140982492837380230.Spec : Prop :=
  ∀ n, (P1140982492837380230.a n : ℤ) = A226579 n

theorem P1140982492837380230.correct : P1140982492837380230.Spec := by
  intro n
  simp only [A226579]

end A226579

/-! ## A226579.P15725069697024182518

`ogf((6x+3x^2-4x^3-6x^4+2x^6)/(1-x^2-x^3+x^5))`
-/

namespace A226579.P15725069697024182518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 3, -4, -6, 0, 2] [1, 0, -1, -1, 0, 1] n

end

end A226579.P15725069697024182518

namespace A226579

/-- `ogf((6x+3x^2-4x^3-6x^4+2x^6)/(1-x^2-x^3+x^5))` -/
def P15725069697024182518.Spec : Prop :=
  ∀ n, P15725069697024182518.a n = A226579 n

end A226579

/-! ## A226579.P11823513860899959953

`A113881(∑[n+5]+5)%(10*n+4)`
-/

namespace A226579.P11823513860899959953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A113881 (∑ j ∈ Finset.range (n + 1), f1 j + 5)) (10 * n + 4 : ℤ)

end

end A226579.P11823513860899959953

namespace A226579

/-- `A113881(∑[n+5]+5)%(10*n+4)` -/
def P11823513860899959953.Spec : Prop :=
  ∀ n, P11823513860899959953.a n = A226579 n

end A226579

/-! ## A226579.P2070179906670699233

`C(n, C(n, n²))*A113881(A052905(n+2))`
-/

namespace A226579.P2070179906670699233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n (Nat.choose n (n ^ 2)) : ℤ) * A113881 (A052905 (n + 2)).toNat

end

end A226579.P2070179906670699233

namespace A226579

/-- `C(n, C(n, n²))*A113881(A052905(n+2))` -/
def P2070179906670699233.Spec : Prop :=
  ∀ n, P2070179906670699233.a n = A226579 n

end A226579

/-! ## A226579.P18298049274213664453

`A113881(A052905(n+2))-A000038(n)²`
-/

namespace A226579.P18298049274213664453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113881 (A052905 (n + 2)).toNat - A000038 n ^ 2

end

end A226579.P18298049274213664453

namespace A226579

/-- `A113881(A052905(n+2))-A000038(n)²` -/
def P18298049274213664453.Spec : Prop :=
  ∀ n, P18298049274213664453.a n = A226579 n

end A226579

/-! ## A226579.P1287078081055361317

`A060576(n+1)*A113881(A052905(n+2))`
-/

namespace A226579.P1287078081055361317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 (n + 1) * A113881 (A052905 (n + 2)).toNat

end

end A226579.P1287078081055361317

namespace A226579

/-- `A060576(n+1)*A113881(A052905(n+2))` -/
def P1287078081055361317.Spec : Prop :=
  ∀ n, P1287078081055361317.a n = A226579 n

end A226579

/-! ## A226579.P7223223477547582945

`char[A038722(n+1)]*A113881(A052905(n+2))`
-/

namespace A226579.P7223223477547582945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A113881 (A052905 (n + 2)).toNat

end

end A226579.P7223223477547582945

namespace A226579

/-- `char[A038722(n+1)]*A113881(A052905(n+2))` -/
def P7223223477547582945.Spec : Prop :=
  ∀ n, P7223223477547582945.a n = A226579 n

end A226579

/-! ## A226579.P1712032036738345950

`char[A064413(n+1)]*A113881(A052905(n+2))`
-/

namespace A226579.P1712032036738345950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064413 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A113881 (A052905 (n + 2)).toNat

end

end A226579.P1712032036738345950

namespace A226579

/-- `char[A064413(n+1)]*A113881(A052905(n+2))` -/
def P1712032036738345950.Spec : Prop :=
  ∀ n, P1712032036738345950.a n = A226579 n

end A226579

/-! ## A226579.P15446484647460453431

`A113881(A052905(n+2))-A055999(C(2, n+2))`
-/

namespace A226579.P15446484647460453431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113881 (A052905 (n + 2)).toNat - A055999 (Nat.choose 2 (n + 2))

end

end A226579.P15446484647460453431

namespace A226579

/-- `A113881(A052905(n+2))-A055999(C(2, n+2))` -/
def P15446484647460453431.Spec : Prop :=
  ∀ n, P15446484647460453431.a n = A226579 n

end A226579

/-! ## A226579.P16022201495868478686

`A000007(C(2, n+2))*A113881(A052905(n+2))`
-/

namespace A226579.P16022201495868478686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (Nat.choose 2 (n + 2)) * A113881 (A052905 (n + 2)).toNat

end

end A226579.P16022201495868478686

namespace A226579

/-- `A000007(C(2, n+2))*A113881(A052905(n+2))` -/
def P16022201495868478686.Spec : Prop :=
  ∀ n, P16022201495868478686.a n = A226579 n

end A226579

/-! ## A226579.P15618500592025325318

`A000035(A030101(n))*A113881(A052905(n+2))`
-/

namespace A226579.P15618500592025325318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A030101 n).toNat * A113881 (A052905 (n + 2)).toNat

end

end A226579.P15618500592025325318

namespace A226579

/-- `A000035(A030101(n))*A113881(A052905(n+2))` -/
def P15618500592025325318.Spec : Prop :=
  ∀ n, P15618500592025325318.a n = A226579 n

end A226579

/-! ## A226579.P2023443621130496695

`A000035(A000040(n+1))*A113881(A052905(n+2))`
-/

namespace A226579.P2023443621130496695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A000040 (n + 1)).toNat * A113881 (A052905 (n + 2)).toNat

end

end A226579.P2023443621130496695

namespace A226579

/-- `A000035(A000040(n+1))*A113881(A052905(n+2))` -/
def P2023443621130496695.Spec : Prop :=
  ∀ n, P2023443621130496695.a n = A226579 n

end A226579

/-! ## A226579.P14440899142432047704

`A113881(A052905(n+2))*A131836(A115349(n+1))`
-/

namespace A226579.P14440899142432047704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113881 (A052905 (n + 2)).toNat * A131836 (A115349 (n + 1)).toNat

end

end A226579.P14440899142432047704

namespace A226579

/-- `A113881(A052905(n+2))*A131836(A115349(n+1))` -/
def P14440899142432047704.Spec : Prop :=
  ∀ n, P14440899142432047704.a n = A226579 n

end A226579

/-! ## A226579.P1862361022567436486

`A113881(A052905(n+2))*A348327(A138655(n+1))`
-/

namespace A226579.P1862361022567436486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113881 (A052905 (n + 2)).toNat * A348327 (A138655 (n + 1)).toNat

end

end A226579.P1862361022567436486

namespace A226579

/-- `A113881(A052905(n+2))*A348327(A138655(n+1))` -/
def P1862361022567436486.Spec : Prop :=
  ∀ n, P1862361022567436486.a n = A226579 n

end A226579

/-!
# A226580: Smallest number of integer-sided squares needed to tile a 7 X n rectangle.

The programs for A226580, the canonical program `A226580.P10319682433122822065` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226580 has offset 0).

The definition of A226580 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226580.P10319682433122822065

`1+a(n-7)` with `a(0)=0, a(1)=7, a(2)=5, a(3)=5, a(4)=5, a(5)=5, a(6)=5, a(7)=1, a(8)=7`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226580

/-- `1+a(n-7)` -/
def P10319682433122822065.Spec : Prop :=
  ∀ n, (P10319682433122822065.a n : ℤ) = A226580 n

theorem P10319682433122822065.correct : P10319682433122822065.Spec := by
  intro n
  simp only [A226580]

end A226580

/-! ## A226580.P6211606860170298906

`ogf((7x-2x^2-4x^7-x^8+x^9)/(1-x-x^7+x^8))`
-/

namespace A226580.P6211606860170298906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7, -2, 0, 0, 0, 0, -4, -1, 1] [1, -1, 0, 0, 0, 0, 0, -1, 1] n

end

end A226580.P6211606860170298906

namespace A226580

/-- `ogf((7x-2x^2-4x^7-x^8+x^9)/(1-x-x^7+x^8))` -/
def P6211606860170298906.Spec : Prop :=
  ∀ n, P6211606860170298906.a n = A226580 n

/-- Found by the tactic `generating_function`. -/
theorem P6211606860170298906.correct : P6211606860170298906.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A226580, Nat.add_sub_cancel, A226580.P6211606860170298906.a, A226580.P10319682433122822065.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A226580

/-! ## A226580.P5001469355984733455

`A113881(A055999(n+3))%A008410(n)`
-/

namespace A226580.P5001469355984733455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A113881 (A055999 (n + 3)).toNat) (A008410 n)

end

end A226580.P5001469355984733455

namespace A226580

/-- `A113881(A055999(n+3))%A008410(n)` -/
def P5001469355984733455.Spec : Prop :=
  ∀ n, P5001469355984733455.a n = A226580 n

end A226580

/-! ## A226580.P6574482643190892489

`lcm(A113881(A055999(n+3)), A165471(n))`
-/

namespace A226580.P6574482643190892489
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A113881 (A055999 (n + 3)).toNat) (A165471 n)

end

end A226580.P6574482643190892489

namespace A226580

/-- `lcm(A113881(A055999(n+3)), A165471(n))` -/
def P6574482643190892489.Spec : Prop :=
  ∀ n, (P6574482643190892489.a n : ℤ) = A226580 n

end A226580

/-! ## A226580.P2906677227357561144

`A165476(n²)*A113881(A055999(n+3))`
-/

namespace A226580.P2906677227357561144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165476 (n ^ 2) * A113881 (A055999 (n + 3)).toNat

end

end A226580.P2906677227357561144

namespace A226580

/-- `A165476(n²)*A113881(A055999(n+3))` -/
def P2906677227357561144.Spec : Prop :=
  ∀ n, P2906677227357561144.a n = A226580 n

end A226580

/-! ## A226580.P13826005463154234979

`A165481(n)²*A113881(A055999(n+3))`
-/

namespace A226580.P13826005463154234979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165481 n ^ 2 * A113881 (A055999 (n + 3)).toNat

end

end A226580.P13826005463154234979

namespace A226580

/-- `A165481(n)²*A113881(A055999(n+3))` -/
def P13826005463154234979.Spec : Prop :=
  ∀ n, P13826005463154234979.a n = A226580 n

end A226580

/-! ## A226580.P16368504266553767594

`A165581(n²)*A113881(A055999(n+3))`
-/

namespace A226580.P16368504266553767594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165581 (n ^ 2) * A113881 (A055999 (n + 3)).toNat

end

end A226580.P16368504266553767594

namespace A226580

/-- `A165581(n²)*A113881(A055999(n+3))` -/
def P16368504266553767594.Spec : Prop :=
  ∀ n, P16368504266553767594.a n = A226580 n

end A226580

/-! ## A226580.P880922578172857020

`A113881(A000217(n+6)-6)%A081585(n)`
-/

namespace A226580.P880922578172857020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A113881 (A000217 (n + 6) - 6).toNat) (A081585 n)

end

end A226580.P880922578172857020

namespace A226580

/-- `A113881(A000217(n+6)-6)%A081585(n)` -/
def P880922578172857020.Spec : Prop :=
  ∀ n, P880922578172857020.a n = A226580 n

end A226580

/-! ## A226580.P1822415929026627436

`A165481(n²)*A113881(A055999(n+3))`
-/

namespace A226580.P1822415929026627436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165481 (n ^ 2) * A113881 (A055999 (n + 3)).toNat

end

end A226580.P1822415929026627436

namespace A226580

/-- `A165481(n²)*A113881(A055999(n+3))` -/
def P1822415929026627436.Spec : Prop :=
  ∀ n, P1822415929026627436.a n = A226580 n

end A226580

/-! ## A226580.P17853153483507650877

`A113881(A055999(n+3))*A336541(A000124(n))`
-/

namespace A226580.P17853153483507650877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113881 (A055999 (n + 3)).toNat * A336541 (A000124 n).toNat

end

end A226580.P17853153483507650877

namespace A226580

/-- `A113881(A055999(n+3))*A336541(A000124(n))` -/
def P17853153483507650877.Spec : Prop :=
  ∀ n, P17853153483507650877.a n = A226580 n

end A226580

/-!
# A226581: Smallest number of integer-sided squares needed to tile an 8 X n rectangle.

The programs for A226581, the canonical program `A226581.P8721156269348715464` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226581 has offset 0).

The definition of A226581 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226581.P8721156269348715464

`1+a(n-8)` with `a(0)=0, a(1)=8, a(2)=4, a(3)=5, a(4)=2, a(5)=5, a(6)=4, a(7)=7, a(8)=1, a(9)=7`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226581

/-- `1+a(n-8)` -/
def P8721156269348715464.Spec : Prop :=
  ∀ n, (P8721156269348715464.a n : ℤ) = A226581 n

theorem P8721156269348715464.correct : P8721156269348715464.Spec := by
  intro n
  simp only [A226581]

end A226581

/-! ## A226581.P12402494442857209562

`ogf((8x-4x^2+x^3-3x^4+3x^5-x^6+3x^7-6x^8-2x^9+2x^10)/(1-x-x^8+x^9))`
-/

namespace A226581.P12402494442857209562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, -4, 1, -3, 3, -1, 3, -6, -2, 2] [1, -1, 0, 0, 0, 0, 0, 0, -1, 1] n

end

end A226581.P12402494442857209562

namespace A226581

/-- `ogf((8x-4x^2+x^3-3x^4+3x^5-x^6+3x^7-6x^8-2x^9+2x^10)/(1-x-x^8+x^9))` -/
def P12402494442857209562.Spec : Prop :=
  ∀ n, P12402494442857209562.a n = A226581 n

/-- Found by the tactic `generating_function`. -/
theorem P12402494442857209562.correct : P12402494442857209562.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A226581, Nat.add_sub_cancel, A226581.P12402494442857209562.a, A226581.P8721156269348715464.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 11 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 11) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 11 - 8 = m + 3 by omega, show m + 3 < m + 11 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 11) _ _ (by simp)]
        simp only [show m + 11 - 8 = m + 3 by omega, show m + 3 < m + 11 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A226581

/-! ## A226581.P35305335552970739

`A057427(n)*A113881(A000217(n+7)-7)`
-/

namespace A226581.P35305335552970739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A113881 (A000217 (n + 7) - 7).toNat

end

end A226581.P35305335552970739

namespace A226581

/-- `A057427(n)*A113881(A000217(n+7)-7)` -/
def P35305335552970739.Spec : Prop :=
  ∀ n, P35305335552970739.a n = A226581 n

end A226581

/-! ## A226581.P9752051141636236874

`A113881(A000217(n+7)-7)%A033575(n)`
-/

namespace A226581.P9752051141636236874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A113881 (A000217 (n + 7) - 7).toNat) (A033575 n)

end

end A226581.P9752051141636236874

namespace A226581

/-- `A113881(A000217(n+7)-7)%A033575(n)` -/
def P9752051141636236874.Spec : Prop :=
  ∀ n, P9752051141636236874.a n = A226581 n

end A226581

/-! ## A226581.P17137354074036165246

`(1-A000007(n))*A113881(A000217(n+7)-7)`
-/

namespace A226581.P17137354074036165246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A000007 n) * A113881 (A000217 (n + 7) - 7).toNat

end

end A226581.P17137354074036165246

namespace A226581

/-- `(1-A000007(n))*A113881(A000217(n+7)-7)` -/
def P17137354074036165246.Spec : Prop :=
  ∀ n, P17137354074036165246.a n = A226581 n

end A226581

/-! ## A226581.P16670166993323320091

`A091247(2*(n+1))*A113881(A000217(n+7)-7)`
-/

namespace A226581.P16670166993323320091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091247 (2 * (n + 1)) * A113881 (A000217 (n + 7) - 7).toNat

end

end A226581.P16670166993323320091

namespace A226581

/-- `A091247(2*(n+1))*A113881(A000217(n+7)-7)` -/
def P16670166993323320091.Spec : Prop :=
  ∀ n, P16670166993323320091.a n = A226581 n

end A226581

/-! ## A226581.P15861794864457827818

`A001222(A241686(n+1))*A113881(A000217(n+7)-7)`
-/

namespace A226581.P15861794864457827818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A241686 (n + 1)).toNat * A113881 (A000217 (n + 7) - 7).toNat

end

end A226581.P15861794864457827818

namespace A226581

/-- `A001222(A241686(n+1))*A113881(A000217(n+7)-7)` -/
def P15861794864457827818.Spec : Prop :=
  ∀ n, P15861794864457827818.a n = A226581 n

end A226581

/-! ## A226581.P6449469863267549490

`A113881(eq[7, A004736(n+1)])%A164559(n+1)`
-/

namespace A226581.P6449469863267549490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A113881 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)) (A164559 (n + 1))

end

end A226581.P6449469863267549490

namespace A226581

/-- `A113881(eq[7, A004736(n+1)])%A164559(n+1)` -/
def P6449469863267549490.Spec : Prop :=
  ∀ n, P6449469863267549490.a n = A226581 n

end A226581

/-!
# A226582: Smallest number of integer-sided squares needed to tile a 9 X n rectangle.

The programs for A226582, the canonical program `A226582.P8304881993172992897` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226582 has offset 0).

The definition of A226582 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226582.P8304881993172992897

`ogf((9x-3x^2-3x^3+3x^4-3x^6+3x^7+x^8-6x^9-4x^10+4x^11)/(1-x-x^9+x^10))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226582

/-- `ogf((9x-3x^2-3x^3+3x^4-3x^6+3x^7+x^8-6x^9-4x^10+4x^11)/(1-x-x^9+x^10))` -/
def P8304881993172992897.Spec : Prop :=
  ∀ n, P8304881993172992897.a n = A226582 n

theorem P8304881993172992897.correct : P8304881993172992897.Spec := by
  intro n
  simp only [A226582]

end A226582

/-! ## A226582.P9244195802798377140

`A113881(A000096(n+7)-7)%A005892(n)`
-/

namespace A226582.P9244195802798377140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A113881 (A000096 (n + 7) - 7).toNat) (A005892 n)

end

end A226582.P9244195802798377140

namespace A226582

/-- `A113881(A000096(n+7)-7)%A005892(n)` -/
def P9244195802798377140.Spec : Prop :=
  ∀ n, P9244195802798377140.a n = A226582 n

end A226582

/-! ## A226582.P13213430324189566990

`char[A038722(n+1)]*A113881(A000096(n+7)-7)`
-/

namespace A226582.P13213430324189566990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A113881 (A000096 (n + 7) - 7).toNat

end

end A226582.P13213430324189566990

namespace A226582

/-- `char[A038722(n+1)]*A113881(A000096(n+7)-7)` -/
def P13213430324189566990.Spec : Prop :=
  ∀ n, P13213430324189566990.a n = A226582 n

end A226582

/-! ## A226582.P10672182397726616285

`char[A175500(n+1)]*A113881(A000096(n+7)-7)`
-/

namespace A226582.P10672182397726616285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175500 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A113881 (A000096 (n + 7) - 7).toNat

end

end A226582.P10672182397726616285

namespace A226582

/-- `char[A175500(n+1)]*A113881(A000096(n+7)-7)` -/
def P10672182397726616285.Spec : Prop :=
  ∀ n, P10672182397726616285.a n = A226582 n

end A226582

/-! ## A226582.P1196040164023726478

`char[A194922(n+1)]*A113881(A000096(n+7)-7)`
-/

namespace A226582.P1196040164023726478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194922 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A113881 (A000096 (n + 7) - 7).toNat

end

end A226582.P1196040164023726478

namespace A226582

/-- `char[A194922(n+1)]*A113881(A000096(n+7)-7)` -/
def P1196040164023726478.Spec : Prop :=
  ∀ n, P1196040164023726478.a n = A226582 n

end A226582

/-! ## A226582.P10414741177550331534

`char[A260742(n+1)]*A113881(A000096(n+7)-7)`
-/

namespace A226582.P10414741177550331534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260742 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A113881 (A000096 (n + 7) - 7).toNat

end

end A226582.P10414741177550331534

namespace A226582

/-- `char[A260742(n+1)]*A113881(A000096(n+7)-7)` -/
def P10414741177550331534.Spec : Prop :=
  ∀ n, P10414741177550331534.a n = A226582 n

end A226582

/-! ## A226582.P11736501042682411701

`A001222(A008578(n+1))*A113881(A000096(n+7)-7)`
-/

namespace A226582.P11736501042682411701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A008578 (n + 1)).toNat * A113881 (A000096 (n + 7) - 7).toNat

end

end A226582.P11736501042682411701

namespace A226582

/-- `A001222(A008578(n+1))*A113881(A000096(n+7)-7)` -/
def P11736501042682411701.Spec : Prop :=
  ∀ n, P11736501042682411701.a n = A226582 n

end A226582

/-! ## A226582.P18368074648512609565

`A113881(eq[8, A004736(n+1)])%A016817(n)`
-/

namespace A226582.P18368074648512609565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A113881 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)) (A016817 n)

end

end A226582.P18368074648512609565

namespace A226582

/-- `A113881(eq[8, A004736(n+1)])%A016817(n)` -/
def P18368074648512609565.Spec : Prop :=
  ∀ n, P18368074648512609565.a n = A226582 n

end A226582

/-!
# A226583: Smallest number of integer-sided squares needed to tile a 10 X n rectangle.

The programs for A226583, the canonical program `A226583.P6239284660849880347` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226583 has offset 0).

The definition of A226583 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226583.P6239284660849880347

`ogf((10x+5x^2-4x^3-x^4-4x^5-10x^6-x^7+5x^8+x^9)/(1-x^2-x^5+x^7))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226583

/-- `ogf((10x+5x^2-4x^3-x^4-4x^5-10x^6-x^7+5x^8+x^9)/(1-x^2-x^5+x^7))` -/
def P6239284660849880347.Spec : Prop :=
  ∀ n, P6239284660849880347.a n = A226583 n

theorem P6239284660849880347.correct : P6239284660849880347.Spec := by
  intro n
  simp only [A226583]

end A226583

/-! ## A226583.P4125024544628162201

`floor(atan(n+1))*A113881(A046691(n+7)-5)`
-/

namespace A226583.P4125024544628162201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (n + 1 : ℝ)⌋ * A113881 (A046691 (n + 7) - 5).toNat

end

end A226583.P4125024544628162201

namespace A226583

/-- `floor(atan(n+1))*A113881(A046691(n+7)-5)` -/
def P4125024544628162201.Spec : Prop :=
  ∀ n, P4125024544628162201.a n = A226583 n

end A226583

/-! ## A226583.P14162916977927272511

`A057427(n)*A113881(A046691(n+7)-5)`
-/

namespace A226583.P14162916977927272511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A113881 (A046691 (n + 7) - 5).toNat

end

end A226583.P14162916977927272511

namespace A226583

/-- `A057427(n)*A113881(A046691(n+7)-5)` -/
def P14162916977927272511.Spec : Prop :=
  ∀ n, P14162916977927272511.a n = A226583 n

end A226583

/-! ## A226583.P16755645639413586037

`A113881(A046691(n+7)-5)%A000144(n)`
-/

namespace A226583.P16755645639413586037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A113881 (A046691 (n + 7) - 5).toNat) (A000144 n)

end

end A226583.P16755645639413586037

namespace A226583

/-- `A113881(A046691(n+7)-5)%A000144(n)` -/
def P16755645639413586037.Spec : Prop :=
  ∀ n, P16755645639413586037.a n = A226583 n

end A226583

/-! ## A226583.P8737762276449741623

`(1-A000007(n))*A113881(A046691(n+7)-5)`
-/

namespace A226583.P8737762276449741623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A000007 n) * A113881 (A046691 (n + 7) - 5).toNat

end

end A226583.P8737762276449741623

namespace A226583

/-- `(1-A000007(n))*A113881(A046691(n+7)-5)` -/
def P8737762276449741623.Spec : Prop :=
  ∀ n, P8737762276449741623.a n = A226583 n

end A226583

/-! ## A226583.P2981111558062443894

`A000040(n+1)%2*A113881(A046691(n+7)-5)`
-/

namespace A226583.P2981111558062443894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) 2 * A113881 (A046691 (n + 7) - 5).toNat

end

end A226583.P2981111558062443894

namespace A226583

/-- `A000040(n+1)%2*A113881(A046691(n+7)-5)` -/
def P2981111558062443894.Spec : Prop :=
  ∀ n, P2981111558062443894.a n = A226583 n

end A226583

/-! ## A226583.P3046529715396471533

`A001222(A192594(n+1))*A113881(A046691(n+7)-5)`
-/

namespace A226583.P3046529715396471533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A192594 (n + 1)).toNat * A113881 (A046691 (n + 7) - 5).toNat

end

end A226583.P3046529715396471533

namespace A226583

/-- `A001222(A192594(n+1))*A113881(A046691(n+7)-5)` -/
def P3046529715396471533.Spec : Prop :=
  ∀ n, P3046529715396471533.a n = A226583 n

end A226583

/-!
# A226585: Denominators of the series expansion of the ground-state energy of the Hubbard model in the limits of strong coupling and infinite dimensions.

The programs for A226585, there is no canonical definition to state claims against.
-/

/-! ## A226585.P8650328021998046502

`A336496(A353526(n+5)+A336484(n))`
-/

namespace A226585.P8650328021998046502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336496 (A353526 (n + 5) + A336484 n).toNat

end

end A226585.P8650328021998046502

/-! ## A226585.P6622080902699010373

`∏[∏{e}[∑[-n]^n+1, #+1]]`
-/

namespace A226585.P6622080902699010373
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j) ^ n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, (Nat.factorization (f2 n).natAbs p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A226585.P6622080902699010373

/-!
# A226586: Odd values of sigma(n) - phi(n) in the order of appearance and with repetition.

The programs for A226586, the canonical program `A226586.P1032371712486698964` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226586 has offset 1).

The definition of A226586 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 537 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A226586.P1032371712486698964

`A152677(n+3)-A000010(A028982(n+3))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A226586

/-- `A152677(n+3)-A000010(A028982(n+3))` -/
def P1032371712486698964.Spec : Prop :=
  ∀ n, P1032371712486698964.a n = A226586 (n + 1)

theorem P1032371712486698964.correct : P1032371712486698964.Spec := by
  intro n
  simp only [A226586, Nat.add_sub_cancel]

end A226586

/-! ## A226586.P2272222346102518815

`A051612(lt[2, lcm(n+1, (2*(n+1)-∑{d}[n+1, #])%2)]+1)`
-/

namespace A226586.P2272222346102518815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (Int.tmod ((2 * (n + 1) : ℤ) - ((∑ d ∈ Nat.divisors (f3 n), d : ℕ) : ℤ)) 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051612 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A226586.P2272222346102518815

namespace A226586

/-- `A051612(lt[2, lcm(n+1, (2*(n+1)-∑{d}[n+1, #])%2)]+1)` -/
def P2272222346102518815.Spec : Prop :=
  ∀ n, P2272222346102518815.a n = A226586 (n + 1)

end A226586

/-! ## A226586.P14926781535757002032

`filter[A051612(n+1), A000035(#)]`
-/

namespace A226586.P14926781535757002032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051612 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A226586.P14926781535757002032

namespace A226586

/-- `filter[A051612(n+1), A000035(#)]` -/
def P14926781535757002032.Spec : Prop :=
  ∀ n, P14926781535757002032.a n = A226586 (n + 1)

end A226586

/-! ## A226586.P1567558114924249757

`filter[A051612(n+2), A266070(#)]`
-/

namespace A226586.P1567558114924249757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051612 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A226586.P1567558114924249757

namespace A226586

/-- `filter[A051612(n+2), A266070(#)]` -/
def P1567558114924249757.Spec : Prop :=
  ∀ n, P1567558114924249757.a n = A226586 (n + 1)

end A226586

/-! ## A226586.P6106783369767995102

`filter[A051612(n+2), A267155(#)]`
-/

namespace A226586.P6106783369767995102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051612 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267155 (f1 j).toNat = 1) n)

end

end A226586.P6106783369767995102

namespace A226586

/-- `filter[A051612(n+2), A267155(#)]` -/
def P6106783369767995102.Spec : Prop :=
  ∀ n, P6106783369767995102.a n = A226586 (n + 1)

end A226586

/-!
# A226588: a(n) = c({1}^n), the Cantor tuple function c applied to an n-tuple of 1's.

The programs for A226588, the canonical program `A226588.P17623205007909523643` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226588 has offset 0).

The definition of A226588 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226588.P17623205007909523643

`(a(n-1)+1)*(a(n-1)+2)/2+1` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226588

/-- `(a(n-1)+1)*(a(n-1)+2)/2+1` -/
def P17623205007909523643.Spec : Prop :=
  ∀ n, P17623205007909523643.a n = (A226588 n : ℚ)

end A226588

/-! ## A226588.P9634637669002972916

`C(a(n-1)+2, 2)+1` with `a(0)=0, a(1)=1`
-/

namespace A226588.P9634637669002972916
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  Nat.choose (a (n - 1) + 2) 2 + 1

end

end A226588.P9634637669002972916

namespace A226588

/-- `C(a(n-1)+2, 2)+1` -/
def P9634637669002972916.Spec : Prop :=
  ∀ n, (P9634637669002972916.a n : ℤ) = A226588 n

end A226588

/-! ## A226588.P11112947913618878387

`((a(n-1)+2)²-a(n-1))/2` with `a(0)=0, a(1)=1`
-/

namespace A226588.P11112947913618878387
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((a (n - 1) + 2) ^ 2 - a (n - 1)) / 2

end

end A226588.P11112947913618878387

namespace A226588

/-- `((a(n-1)+2)²-a(n-1))/2` -/
def P11112947913618878387.Spec : Prop :=
  ∀ n, P11112947913618878387.a n = (A226588 n : ℚ)

end A226588

/-! ## A226588.P8134901549853027324

`(a(n-1)+3)/2*a(n-1)+2` with `a(0)=0, a(1)=1`
-/

namespace A226588.P8134901549853027324
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  (a (n - 1) + 3) / 2 * a (n - 1) + 2

end

end A226588.P8134901549853027324

namespace A226588

/-- `(a(n-1)+3)/2*a(n-1)+2` -/
def P8134901549853027324.Spec : Prop :=
  ∀ n, P8134901549853027324.a n = (A226588 n : ℚ)

end A226588

/-! ## A226588.P10334913206094197734

`A067339(A028310(n))-A054977(n)`
-/

namespace A226588.P10334913206094197734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067339 (A028310 n).toNat - A054977 n

end

end A226588.P10334913206094197734

namespace A226588

/-- `A067339(A028310(n))-A054977(n)` -/
def P10334913206094197734.Spec : Prop :=
  ∀ n, P10334913206094197734.a n = A226588 n

end A226588

/-!
# A226590: Total number of 0's in binary expansion of all divisors of n.

The programs for A226590, the canonical program `A226590.P8032106787844506352` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226590 has offset 1).

The definition of A226590 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A093653, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A226590.P8032106787844506352

`A182627(n+1)-A093653(n+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A226590

/-- `A182627(n+1)-A093653(n+1)` -/
def P8032106787844506352.Spec : Prop :=
  ∀ n, P8032106787844506352.a n = A226590 (n + 1)

theorem P8032106787844506352.correct : P8032106787844506352.Spec := by
  intro n
  simp only [A226590, Nat.add_sub_cancel]

end A226590

/-! ## A226590.P5815859543793029578

`∑{d}[1+n, A023416(#)]`
-/

namespace A226590.P5815859543793029578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A023416 d

end

end A226590.P5815859543793029578

namespace A226590

/-- `∑{d}[1+n, A023416(#)]` -/
def P5815859543793029578.Spec : Prop :=
  ∀ n, P5815859543793029578.a n = A226590 (n + 1)

end A226590

/-! ## A226590.P1618459937074921255

`∑{d}[1+n, A080791(#)]`
-/

namespace A226590.P1618459937074921255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A080791 d

end

end A226590.P1618459937074921255

namespace A226590

/-- `∑{d}[1+n, A080791(#)]` -/
def P1618459937074921255.Spec : Prop :=
  ∀ n, P1618459937074921255.a n = A226590 (n + 1)

end A226590

/-! ## A226590.P12769206335365092854

`∑{d}[n+1, A037861(#)+A000120(#)]`
-/

namespace A226590.P12769206335365092854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A037861 d + A000120 d)

end

end A226590.P12769206335365092854

namespace A226590

/-- `∑{d}[n+1, A037861(#)+A000120(#)]` -/
def P12769206335365092854.Spec : Prop :=
  ∀ n, P12769206335365092854.a n = A226590 (n + 1)

end A226590

/-! ## A226590.P13632627245860562114

`∑{d}[n+1, A000120(A004760(#+1)%#)]`
-/

namespace A226590.P13632627245860562114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000120 (Int.tmod (A004760 (d + 1)) (d : ℤ)).toNat

end

end A226590.P13632627245860562114

namespace A226590

/-- `∑{d}[n+1, A000120(A004760(#+1)%#)]` -/
def P13632627245860562114.Spec : Prop :=
  ∀ n, P13632627245860562114.a n = A226590 (n + 1)

end A226590

/-! ## A226590.P6610281800681227016

`∑{digits}[A182621(n+1), 1-#]`
-/

namespace A226590.P6610281800681227016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182621 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => 1 - (x : ℤ)).sum

end

end A226590.P6610281800681227016

namespace A226590

/-- `∑{digits}[A182621(n+1), 1-#]` -/
def P6610281800681227016.Spec : Prop :=
  ∀ n, P6610281800681227016.a n = A226590 (n + 1)

end A226590

/-!
# A226591: Expansion of g.f. (x*(1+x)*(1-x+x^2)*(1+x+x^2)*(1-x^2+x^4))/(1-x^2+x^4-x^5-x^6+x^7-x^9).

The programs for A226591, the canonical program `A226591.P12788115828938032942` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226591 has offset 1).

The definition of A226591 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x+x^4+x^5+x^8+x^9)/(1-x^2+x^4-x^5-x^6+x^7-x^9))` (program `A226591.P12788115828938032942`, by `A226591.P12788115828938032942.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A226591.P12788115828938032942

`ogf((1+x+x^4+x^5+x^8+x^9)/(1-x^2+x^4-x^5-x^6+x^7-x^9))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226591

/-- `ogf((1+x+x^4+x^5+x^8+x^9)/(1-x^2+x^4-x^5-x^6+x^7-x^9))` -/
def P12788115828938032942.Spec : Prop :=
  ∀ n, P12788115828938032942.a n = A226591 (n + 1)

theorem P12788115828938032942.correct : P12788115828938032942.Spec := by
  intro n
  simp only [A226591, Nat.add_sub_cancel]

end A226591

/-!
# A226592: a(n) = 2*( a(n-5) + a(n-8) + a(n-11) ) for n >= 12.

The programs for A226592, the canonical program `A226592.P17098918603906921278` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226592 has offset 0).

The definition of A226592 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226592.P17098918603906921278

`ogf((1+x+x^2+x^3+x^4+x^5+x^6+x^7+x^8+x^9+x^10+x^11)/(1-2x^5-2x^8-2x^11))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226592

/-- `ogf((1+x+x^2+x^3+x^4+x^5+x^6+x^7+x^8+x^9+x^10+x^11)/(1-2x^5-2x^8-2x^11))` -/
def P17098918603906921278.Spec : Prop :=
  ∀ n, P17098918603906921278.a n = A226592 n

theorem P17098918603906921278.correct : P17098918603906921278.Spec := by
  intro n
  simp only [A226592]

end A226592

/-!
# A226593: Largest period of a recurrence sequence of pairs of permutations of length n.

The programs for A226593, there is no canonical definition to state claims against.
-/

/-! ## A226593.P825305123566939282

`∑{d}[A006670(A067411(n)), #]`
-/

namespace A226593.P825305123566939282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006670 (A067411 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A226593.P825305123566939282

/-! ## A226593.P3100539536426686413

`A107111(n)*A352211(2*n+1)`
-/

namespace A226593.P3100539536426686413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107111 n * A352211 (2 * n + 1)

end

end A226593.P3100539536426686413

/-!
# A226594: Number of distinct characteristic polynomials of trees with n nodes.

The programs for A226594, there is no canonical definition to state claims against.
-/

/-! ## A226594.P8503932343095654548

`A130696(A124973(n)+1)`
-/

namespace A226594.P8503932343095654548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130696 (A124973 n + 1).toNat

end

end A226594.P8503932343095654548

/-! ## A226594.P7935814237708599175

`A302496(A316474(n+2))`
-/

namespace A226594.P7935814237708599175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302496 (A316474 (n + 2)).toNat

end

end A226594.P7935814237708599175

/-! ## A226594.P13768671765126682059

`A000055(n)-A037860(A147219(n+1))`
-/

namespace A226594.P13768671765126682059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000055 n - A037860 (A147219 (n + 1)).toNat

end

end A226594.P13768671765126682059

/-!
# A226595: Lengths of maximal nontouching increasing paths in n X n grids.

The programs for A226595, there is no canonical definition to state claims against.
-/

/-! ## A226595.P11991411960418757425

`ceil(A050504(n+1)/ϕ)+n`
-/

namespace A226595.P11991411960418757425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A050504 (n + 1) : ℝ) / Real.goldenRatio⌉ + (n : ℤ)

end

end A226595.P11991411960418757425

/-! ## A226595.P13701119984701868833

`A004773(n)+∑[A112758(n+1)]`
-/

namespace A226595.P13701119984701868833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112758 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004773 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A226595.P13701119984701868833

/-! ## A226595.P4898006103991951706

`A107750(A318735(n+1)-1+n)`
-/

namespace A226595.P4898006103991951706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107750 (A318735 (n + 1) - 1 + (n : ℤ)).toNat

end

end A226595.P4898006103991951706

/-! ## A226595.P5598711516401801590

`∑[A319447(comp[A002322(n+1)]+1)]`
-/

namespace A226595.P5598711516401801590
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002322 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319447 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A226595.P5598711516401801590

/-! ## A226595.P15682116320532095831

`∑[A109301(n+2)]-A188641(n+1)`
-/

namespace A226595.P15682116320532095831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109301 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A188641 (n + 1)

end

end A226595.P15682116320532095831

/-!
# A226597: a(n) = c(1,2,...,n), the Cantor tuple function c applied to n-tuple (1,2,...,n).

The programs for A226597, the canonical program `A226597.P16938778511518771555` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A226597 has offset 0).

The definition of A226597 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A226597.P16938778511518771555

`(a(n-1)+n)*(a(n-1)+n+1)/2+n` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A226597

/-- `(a(n-1)+n)*(a(n-1)+n+1)/2+n` -/
def P16938778511518771555.Spec : Prop :=
  ∀ n, P16938778511518771555.a n = (A226597 n : ℚ)

end A226597

/-! ## A226597.P12727472302190718285

`C(1+a(n-1)+n, 2)+n` with `a(0)=0, a(1)=1`
-/

namespace A226597.P12727472302190718285
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  Nat.choose (1 + (a (n - 1) + n)) 2 + n

end

end A226597.P12727472302190718285

namespace A226597

/-- `C(1+a(n-1)+n, 2)+n` -/
def P12727472302190718285.Spec : Prop :=
  ∀ n, (P12727472302190718285.a n : ℤ) = A226597 n

end A226597

/-!
# A226598: a(n) = c(n,n-1,...,1), the Cantor tuple function c applied to n-tuple (n,n-1,...,1).

The programs for A226598, there is no canonical definition to state claims against.
-/

/-! ## A226598.P11715592654673710431

`A038764(A297584(n+1))%A297561(n+2)`
-/

namespace A226598.P11715592654673710431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038764 (A297584 (n + 1)).toNat) (A297561 (n + 2))

end

end A226598.P11715592654673710431

