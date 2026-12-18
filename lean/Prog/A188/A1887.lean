import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C007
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
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B009.C000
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A188700: Number of n X 3 binary arrays without the pattern 0 0 diagonally or vertically.

The programs for A188700, the canonical program `A188700.P14597305730975180527` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188700 has offset 1).

The definition of A188700 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 178 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188700.P14597305730975180527

`ogf((8+13x+5x^2-2x^3-x^4)/(1-x-8x^2-6x^3+x^4+x^5))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188700

/-- `ogf((8+13x+5x^2-2x^3-x^4)/(1-x-8x^2-6x^3+x^4+x^5))` -/
def P14597305730975180527.Spec : Prop :=
  ∀ n, P14597305730975180527.a n = A188700 (n + 1)

theorem P14597305730975180527.correct : P14597305730975180527.Spec := by
  intro n
  simp only [A188700, Nat.add_sub_cancel]

end A188700

/-! ## A188700.P17824938897729024225

`A268997(n+1)-A268888(n+1)`
-/

namespace A188700.P17824938897729024225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268997 (n + 1) - A268888 (n + 1)

end

end A188700.P17824938897729024225

namespace A188700

/-- `A268997(n+1)-A268888(n+1)` -/
def P17824938897729024225.Spec : Prop :=
  ∀ n, P17824938897729024225.a n = A188700 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17824938897729024225.correct : P17824938897729024225.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188700] [A188700.P17824938897729024225.a, A188700.P14597305730975180527.a] [A268888, A268888.P15038049938809435657.a, A268997, A268997.P2459663803179628151.a]

end A188700

/-! ## A188700.P1216904666867017399

`A188706(∑[n+3]+1)`
-/

namespace A188700.P1216904666867017399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188706 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A188700.P1216904666867017399

namespace A188700

/-- `A188706(∑[n+3]+1)` -/
def P1216904666867017399.Spec : Prop :=
  ∀ n, P1216904666867017399.a n = A188700 (n + 1)

end A188700

/-! ## A188700.P17227054771107446932

`A268997(n+1)-A268886(∑[n+2]+4)`
-/

namespace A188700.P17227054771107446932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268997 (n + 1) - A268886 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A188700.P17227054771107446932

namespace A188700

/-- `A268997(n+1)-A268886(∑[n+2]+4)` -/
def P17227054771107446932.Spec : Prop :=
  ∀ n, P17227054771107446932.a n = A188700 (n + 1)

end A188700

/-! ## A188700.P14664662398085101324

`A268995(A167614(n+1))-A268886(∑[n+2]+4)`
-/

namespace A188700.P14664662398085101324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268995 (A167614 (n + 1)).toNat - A268886 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A188700.P14664662398085101324

namespace A188700

/-- `A268995(A167614(n+1))-A268886(∑[n+2]+4)` -/
def P14664662398085101324.Spec : Prop :=
  ∀ n, P14664662398085101324.a n = A188700 (n + 1)

end A188700

/-!
# A188701: Number of n X 4 binary arrays without the pattern 0 0 diagonally or vertically.

The programs for A188701, the canonical program `A188701.P3854987929182474315` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188701 has offset 1).

The definition of A188701 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 135 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188701.P3854987929182474315

`ogf((16+39x+12x^2-43x^3-20x^4+9x^5+4x^6-x^7)/(1-x-20x^2-27x^3+14x^4+25x^5-4x^6-5x^7+x^8))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188701

/-- `ogf((16+39x+12x^2-43x^3-20x^4+9x^5+4x^6-x^7)/(1-x-20x^2-27x^3+14x^4+25x^5-4x^6-5x^7+x^8))` -/
def P3854987929182474315.Spec : Prop :=
  ∀ n, P3854987929182474315.a n = A188701 (n + 1)

theorem P3854987929182474315.correct : P3854987929182474315.Spec := by
  intro n
  simp only [A188701, Nat.add_sub_cancel]

end A188701

/-! ## A188701.P17731799232842474735

`A268998(n+1)-A268889(n+1)`
-/

namespace A188701.P17731799232842474735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268998 (n + 1) - A268889 (n + 1)

end

end A188701.P17731799232842474735

namespace A188701

/-- `A268998(n+1)-A268889(n+1)` -/
def P17731799232842474735.Spec : Prop :=
  ∀ n, P17731799232842474735.a n = A188701 (n + 1)

end A188701

/-! ## A188701.P17352408399596954885

`A188706(A155212(n)+5)`
-/

namespace A188701.P17352408399596954885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188706 (A155212 n + 5).toNat

end

end A188701.P17352408399596954885

namespace A188701

/-- `A188706(A155212(n)+5)` -/
def P17352408399596954885.Spec : Prop :=
  ∀ n, P17352408399596954885.a n = A188701 (n + 1)

end A188701

/-!
# A188702: Number of nX5 binary arrays without the pattern 0 0 diagonally or vertically.

The programs for A188702, there is no canonical definition to state claims against.
-/

/-! ## A188702.P16711053289086490741

`A268999(n+1)-A268890(n+1)`
-/

namespace A188702.P16711053289086490741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268999 (n + 1) - A268890 (n + 1)

end

end A188702.P16711053289086490741

/-! ## A188702.P16557210275163235792

`A188706(Δ[A264443(n)])`
-/

namespace A188702.P16557210275163235792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188706 (f1 (n + 1) - f1 n).toNat

end

end A188702.P16557210275163235792

/-!
# A188703: Number of nX6 binary arrays without the pattern 0 0 diagonally or vertically.

The programs for A188703, there is no canonical definition to state claims against.
-/

/-! ## A188703.P1260642239333975236

`A188706(A052905(n+3))`
-/

namespace A188703.P1260642239333975236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188706 (A052905 (n + 3)).toNat

end

end A188703.P1260642239333975236

/-!
# A188704: Number of nX7 binary arrays without the pattern 0 0 diagonally or vertically.

The programs for A188704, there is no canonical definition to state claims against.
-/

/-! ## A188704.P3181721446792606853

`A269001(n+1)-A268892(n+1)`
-/

namespace A188704.P3181721446792606853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269001 (n + 1) - A268892 (n + 1)

end

end A188704.P3181721446792606853

/-! ## A188704.P5675536358537459108

`A188706(A055999(n+4))`
-/

namespace A188704.P5675536358537459108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188706 (A055999 (n + 4)).toNat

end

end A188704.P5675536358537459108

/-!
# A188705: Number of nX8 binary arrays without the pattern 0 0 diagonally or vertically.

The programs for A188705, there is no canonical definition to state claims against.
-/

/-! ## A188705.P5273615052191752117

`A188706(eq[5, A219347(n)])`
-/

namespace A188705.P5273615052191752117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188706 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A188705.P5273615052191752117

/-!
# A188707: Number of 3 X n binary arrays without the pattern 0 0 diagonally or vertically.

The programs for A188707, the canonical program `A188707.P2231757960933125635` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188707 has offset 1).

The definition of A188707 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A188707.P13893823731878058548

`ogf((5-4x)/(1-5x+3x^2))`
-/

namespace A188707.P13893823731878058548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -4] [1, -5, 3] n

end

end A188707.P13893823731878058548

namespace A188707

/-- `ogf((5-4x)/(1-5x+3x^2))` -/
def P13893823731878058548.Spec : Prop :=
  ∀ n, P13893823731878058548.a n = A188707 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13893823731878058548.correct : P13893823731878058548.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188707, Nat.add_sub_cancel, A188707.P13893823731878058548.a, A188707.P2231757960933125635.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A188707

/-! ## A188707.P2231757960933125635

`5*a(n-1)-3*a(n-2)` with `a(0)=5, a(1)=21`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188707

/-- `5*a(n-1)-3*a(n-2)` -/
def P2231757960933125635.Spec : Prop :=
  ∀ n, P2231757960933125635.a n = A188707 (n + 1)

theorem P2231757960933125635.correct : P2231757960933125635.Spec := by
  intro n
  simp only [A188707, Nat.add_sub_cancel]

end A188707

/-! ## A188707.P5465841465576506879

`Δ[A109114(n)]`
-/

namespace A188707.P5465841465576506879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109114 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A188707.P5465841465576506879

namespace A188707

/-- `Δ[A109114(n)]` -/
def P5465841465576506879.Spec : Prop :=
  ∀ n, P5465841465576506879.a n = A188707 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5465841465576506879.correct : P5465841465576506879.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188707] [A188707.P5465841465576506879.f1, A188707.P5465841465576506879.a, A188707.P2231757960933125635.a] [A109114, A109114.P6754740154203123611.a]

end A188707

/-! ## A188707.P1099544668047495187

`A018902(n+1)+A018902(n)`
-/

namespace A188707.P1099544668047495187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018902 (n + 1) + A018902 n

end

end A188707.P1099544668047495187

namespace A188707

/-- `A018902(n+1)+A018902(n)` -/
def P1099544668047495187.Spec : Prop :=
  ∀ n, P1099544668047495187.a n = A188707 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1099544668047495187.correct : P1099544668047495187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188707] [A188707.P1099544668047495187.a, A188707.P2231757960933125635.a] [A018902, A018902.P6341118804113423850.a]

end A188707

/-! ## A188707.P6470312429344855990

`A208309(n+1)+A081704(n)`
-/

namespace A188707.P6470312429344855990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208309 (n + 1) + A081704 n

end

end A188707.P6470312429344855990

namespace A188707

/-- `A208309(n+1)+A081704(n)` -/
def P6470312429344855990.Spec : Prop :=
  ∀ n, P6470312429344855990.a n = A188707 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6470312429344855990.correct : P6470312429344855990.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188707] [A188707.P6470312429344855990.a, A188707.P2231757960933125635.a] [A081704, A081704.P18299888481502434258.a, A208309, A208309.P12918701591403919631.a]

end A188707

/-! ## A188707.P14323498678496150951

`A109114(n+1)-A109114(n)`
-/

namespace A188707.P14323498678496150951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109114 (n + 1) - A109114 n

end

end A188707.P14323498678496150951

namespace A188707

/-- `A109114(n+1)-A109114(n)` -/
def P14323498678496150951.Spec : Prop :=
  ∀ n, P14323498678496150951.a n = A188707 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14323498678496150951.correct : P14323498678496150951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188707] [A188707.P14323498678496150951.a, A188707.P2231757960933125635.a] [A109114, A109114.P6754740154203123611.a]

end A188707

/-! ## A188707.P4653536474169190658

`2*A010903(n)-A116415(n)`
-/

namespace A188707.P4653536474169190658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A010903 n - A116415 n

end

end A188707.P4653536474169190658

namespace A188707

/-- `2*A010903(n)-A116415(n)` -/
def P4653536474169190658.Spec : Prop :=
  ∀ n, P4653536474169190658.a n = A188707 (n + 1)

end A188707

/-! ## A188707.P11073839883026719895

`Δ[Δ[A095939(n)]]-A095939(n)`
-/

namespace A188707.P11073839883026719895
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095939 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A095939 n

end

end A188707.P11073839883026719895

namespace A188707

/-- `Δ[Δ[A095939(n)]]-A095939(n)` -/
def P11073839883026719895.Spec : Prop :=
  ∀ n, P11073839883026719895.a n = A188707 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11073839883026719895.correct : P11073839883026719895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188707] [A188707.P11073839883026719895.f2, A188707.P11073839883026719895.f1, A188707.P11073839883026719895.a, A188707.P2231757960933125635.a] [A095939, A095939.P15158776874180774160.a]

end A188707

/-! ## A188707.P5430515823602045582

`A081704(n+1)+Δ[A081704(n)]`
-/

namespace A188707.P5430515823602045582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081704 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081704 (n + 1) + (f1 (n + 1) - f1 n)

end

end A188707.P5430515823602045582

namespace A188707

/-- `A081704(n+1)+Δ[A081704(n)]` -/
def P5430515823602045582.Spec : Prop :=
  ∀ n, P5430515823602045582.a n = A188707 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5430515823602045582.correct : P5430515823602045582.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188707] [A188707.P5430515823602045582.f1, A188707.P5430515823602045582.a, A188707.P2231757960933125635.a] [A081704, A081704.P18299888481502434258.a]

end A188707

/-! ## A188707.P17259043643839383655

`A095939(n+1)+A081704(n+1)`
-/

namespace A188707.P17259043643839383655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095939 (n + 1) + A081704 (n + 1)

end

end A188707.P17259043643839383655

namespace A188707

/-- `A095939(n+1)+A081704(n+1)` -/
def P17259043643839383655.Spec : Prop :=
  ∀ n, P17259043643839383655.a n = A188707 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17259043643839383655.correct : P17259043643839383655.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188707] [A188707.P17259043643839383655.a, A188707.P2231757960933125635.a] [A081704, A081704.P18299888481502434258.a, A095939, A095939.P15158776874180774160.a]

end A188707

/-! ## A188707.P8781292793338714759

`A095940(n+1)+A095940(n+2)`
-/

namespace A188707.P8781292793338714759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095940 (n + 1) + A095940 (n + 2)

end

end A188707.P8781292793338714759

namespace A188707

/-- `A095940(n+1)+A095940(n+2)` -/
def P8781292793338714759.Spec : Prop :=
  ∀ n, P8781292793338714759.a n = A188707 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8781292793338714759.correct : P8781292793338714759.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188707] [A188707.P8781292793338714759.a, A188707.P2231757960933125635.a] [A095940, A095940.P10942198118752155456.a]

end A188707

/-! ## A188707.P16651000458236010012

`∑[A095939(n)]+2*A095939(n+1)`
-/

namespace A188707.P16651000458236010012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095939 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * A095939 (n + 1)

end

end A188707.P16651000458236010012

namespace A188707

/-- `∑[A095939(n)]+2*A095939(n+1)` -/
def P16651000458236010012.Spec : Prop :=
  ∀ n, P16651000458236010012.a n = A188707 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16651000458236010012.correct : P16651000458236010012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188707] [A188707.P16651000458236010012.f1, A188707.P16651000458236010012.a, A188707.P2231757960933125635.a] [A095939, A095939.P15158776874180774160.a]

end A188707

/-! ## A188707.P142779608225370539

`A052961(n+1)+A116415(n)+A095939(n+1)`
-/

namespace A188707.P142779608225370539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052961 (n + 1) + (A116415 n + A095939 (n + 1))

end

end A188707.P142779608225370539

namespace A188707

/-- `A052961(n+1)+A116415(n)+A095939(n+1)` -/
def P142779608225370539.Spec : Prop :=
  ∀ n, P142779608225370539.a n = A188707 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P142779608225370539.correct : P142779608225370539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188707] [A188707.P142779608225370539.a, A188707.P2231757960933125635.a] [A052961, A052961.P8721943041283331526.a, A095939, A095939.P15158776874180774160.a, A116415, A116415.P6847874345185300665.a]

end A188707

/-! ## A188707.P5227957305319121337

`A095934(n+1)+A095934(n+1)-A116415(n)`
-/

namespace A188707.P5227957305319121337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095934 (n + 1) + (A095934 (n + 1) - A116415 n)

end

end A188707.P5227957305319121337

namespace A188707

/-- `A095934(n+1)+A095934(n+1)-A116415(n)` -/
def P5227957305319121337.Spec : Prop :=
  ∀ n, P5227957305319121337.a n = A188707 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5227957305319121337.correct : P5227957305319121337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188707] [A188707.P5227957305319121337.a, A188707.P2231757960933125635.a] [A095934, A095934.P10930955321186613232.a, A116415, A116415.P6847874345185300665.a]

end A188707

/-! ## A188707.P12001576645056389127

`A052961(n+1)+A228569(n+1)-A228569(n)`
-/

namespace A188707.P12001576645056389127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052961 (n + 1) + (A228569 (n + 1) - A228569 n)

end

end A188707.P12001576645056389127

namespace A188707

/-- `A052961(n+1)+A228569(n+1)-A228569(n)` -/
def P12001576645056389127.Spec : Prop :=
  ∀ n, P12001576645056389127.a n = A188707 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12001576645056389127.correct : P12001576645056389127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188707] [A188707.P12001576645056389127.a, A188707.P2231757960933125635.a] [A052961, A052961.P8721943041283331526.a, A228569, A228569.P3710550462835731780.a]

end A188707

/-!
# A188708: Number of 4 X n binary arrays without the pattern 0 0 diagonally or vertically.

The programs for A188708, the canonical program `A188708.P9339706580350676756` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188708 has offset 1).

The definition of A188708 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 126 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188708.P13955150449961218806

`ogf((8-15x+8x^2)/(1-8x+12x^2-4x^3))`
-/

namespace A188708.P13955150449961218806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -15, 8] [1, -8, 12, -4] n

end

end A188708.P13955150449961218806

namespace A188708

/-- `ogf((8-15x+8x^2)/(1-8x+12x^2-4x^3))` -/
def P13955150449961218806.Spec : Prop :=
  ∀ n, P13955150449961218806.a n = A188708 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13955150449961218806.correct : P13955150449961218806.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188708, Nat.add_sub_cancel, A188708.P13955150449961218806.a, A188708.P9339706580350676756.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A188708

/-! ## A188708.P9339706580350676756

`8*a(n-1)-12*a(n-2)+4*a(n-3)` with `a(0)=8, a(1)=49, a(2)=304`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188708

/-- `8*a(n-1)-12*a(n-2)+4*a(n-3)` -/
def P9339706580350676756.Spec : Prop :=
  ∀ n, P9339706580350676756.a n = A188708 (n + 1)

theorem P9339706580350676756.correct : P9339706580350676756.Spec := by
  intro n
  simp only [A188708, Nat.add_sub_cancel]

end A188708

/-! ## A188708.P12983616592871861942

`A188706(A052905(n)+9)`
-/

namespace A188708.P12983616592871861942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188706 (A052905 n + 9).toNat

end

end A188708.P12983616592871861942

namespace A188708

/-- `A188706(A052905(n)+9)` -/
def P12983616592871861942.Spec : Prop :=
  ∀ n, P12983616592871861942.a n = A188708 (n + 1)

end A188708

/-!
# A188709: Number of 5 X n binary arrays without the pattern 0 0 diagonally or vertically.

The programs for A188709, the canonical program `A188709.P14654126824913811696` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188709 has offset 1).

The definition of A188709 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188709.P14654126824913811696

`ogf((13-49x+49x^2-33x^3+4x^4)/(1-13x+36x^2-29x^3+5x^4))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188709

/-- `ogf((13-49x+49x^2-33x^3+4x^4)/(1-13x+36x^2-29x^3+5x^4))` -/
def P14654126824913811696.Spec : Prop :=
  ∀ n, P14654126824913811696.a n = A188709 (n + 1)

theorem P14654126824913811696.correct : P14654126824913811696.Spec := by
  intro n
  simp only [A188709, Nat.add_sub_cancel]

end A188709

/-! ## A188709.P18013804856212986408

`A268992(n+1)-A268883(n+1)`
-/

namespace A188709.P18013804856212986408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268992 (n + 1) - A268883 (n + 1)

end

end A188709.P18013804856212986408

namespace A188709

/-- `A268992(n+1)-A268883(n+1)` -/
def P18013804856212986408.Spec : Prop :=
  ∀ n, P18013804856212986408.a n = A188709 (n + 1)

end A188709

/-! ## A188709.P2562047512718775111

`A188706(A167499(n+3))`
-/

namespace A188709.P2562047512718775111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188706 (A167499 (n + 3)).toNat

end

end A188709.P2562047512718775111

namespace A188709

/-- `A188706(A167499(n+3))` -/
def P2562047512718775111.Spec : Prop :=
  ∀ n, P2562047512718775111.a n = A188709 (n + 1)

end A188709

/-!
# A188710: Number of 6 X n binary arrays without the pattern 0 0 diagonally or vertically.

The programs for A188710, there is no canonical definition to state claims against.
-/

/-! ## A188710.P3587500451888350014

`ogf((21-153x+388x^2-400x^3+553x^4-189x^5)/(1-21x+112x^2-217x^3+157x^4-36x^5))`
-/

namespace A188710.P3587500451888350014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [21, -153, 388, -400, 553, -189] [1, -21, 112, -217, 157, -36] n

end

end A188710.P3587500451888350014

/-! ## A188710.P15381902266234877610

`A268993(n+1)-A268884(n+1)`
-/

namespace A188710.P15381902266234877610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268993 (n + 1) - A268884 (n + 1)

end

end A188710.P15381902266234877610

/-! ## A188710.P9580410916893182585

`A188706(A056115(n)+21)`
-/

namespace A188710.P9580410916893182585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188706 (A056115 n + 21).toNat

end

end A188710.P9580410916893182585

/-!
# A188711: Number of 7Xn binary arrays without the pattern 0 0 diagonally or vertically.

The programs for A188711, there is no canonical definition to state claims against.
-/

/-! ## A188711.P3164112554752094245

`A268994(n+1)-A268885(n+1)`
-/

namespace A188711.P3164112554752094245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268994 (n + 1) - A268885 (n + 1)

end

end A188711.P3164112554752094245

/-! ## A188711.P10904847208834899199

`A188706(A056119(n)+28)`
-/

namespace A188711.P10904847208834899199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188706 (A056119 n + 28).toNat

end

end A188711.P10904847208834899199

/-!
# A188712: Number of 8Xn binary arrays without the pattern 0 0 diagonally or vertically.

The programs for A188712, there is no canonical definition to state claims against.
-/

/-! ## A188712.P15324461638757640238

`A188706(eq[13, A066657(n)])`
-/

namespace A188712.P15324461638757640238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188706 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A188712.P15324461638757640238

/-!
# A188713: Primes of the form 2^x + 2^y - 1.

The programs for A188713, there is no canonical definition to state claims against.
-/

/-! ## A188713.P10193385664064117796

`∩[A128898(n+1), A099627(n)]`
-/

namespace A188713.P10193385664064117796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128898 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099627 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188713.P10193385664064117796

/-! ## A188713.P2952505052286336853

`∪[A171254(n+1), A239712(n+1)]`
-/

namespace A188713.P2952505052286336853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171254 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239712 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A188713.P2952505052286336853

/-! ## A188713.P11943041166088798751

`∩[A100724(n+1), A099627(n)]`
-/

namespace A188713.P11943041166088798751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100724 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099627 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188713.P11943041166088798751

/-! ## A188713.P1163991103325518384

`∩[A100724(n+1), A114994(n)]`
-/

namespace A188713.P1163991103325518384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100724 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114994 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188713.P1163991103325518384

/-! ## A188713.P64328914074749554

`p?[A099627(n)]`
-/

namespace A188713.P64328914074749554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099627 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A188713.P64328914074749554

/-! ## A188713.P8293035440179171491

`p?[∑[A232089(n)]]`
-/

namespace A188713.P8293035440179171491
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232089 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A188713.P8293035440179171491

/-! ## A188713.P17956780685485338876

`p?[A173786(n)-1]`
-/

namespace A188713.P17956780685485338876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173786 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A188713.P17956780685485338876

/-! ## A188713.P5411486275814386038

`p?[floor(A209492(n)/2)]`
-/

namespace A188713.P5411486275814386038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A209492 n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A188713.P5411486275814386038

/-! ## A188713.P15720316532476419517

`p?[record[A161919(n+1)]]`
-/

namespace A188713.P15720316532476419517
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161919 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A188713.P15720316532476419517

/-! ## A188713.P3718719557836580393

`p?[record[A392039(n+1)]]`
-/

namespace A188713.P3718719557836580393
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392039 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A188713.P3718719557836580393

/-!
# A188714: G.f.: (1+x+x^2+x^3)/(1-3*x-3*x^2-3*x^3).

The programs for A188714, the canonical program `A188714.P3766287319146465303` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188714 has offset 0).

The definition of A188714 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188714.P13479280143159390184

`ogf((1+x+x^2+x^3)/(1-3x-3x^2-3x^3))`
-/

namespace A188714.P13479280143159390184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 1] [1, -3, -3, -3] n

end

end A188714.P13479280143159390184

namespace A188714

/-- `ogf((1+x+x^2+x^3)/(1-3x-3x^2-3x^3))` -/
def P13479280143159390184.Spec : Prop :=
  ∀ n, P13479280143159390184.a n = A188714 n

end A188714

/-! ## A188714.P3766287319146465303

`floor(4*A077828(n)/3)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A188714

/-- `floor(4*A077828(n)/3)` -/
def P3766287319146465303.Spec : Prop :=
  ∀ n, P3766287319146465303.a n = A188714 n

theorem P3766287319146465303.correct : P3766287319146465303.Spec := by
  intro n
  simp only [A188714]

end A188714

/-! ## A188714.P5469581489268531166

`(A040000(n)+2)*A077828(n)/3`
-/

namespace A188714.P5469581489268531166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A040000 n + 2 : ℚ) * ((A077828 n : ℚ) / 3)

end

end A188714.P5469581489268531166

namespace A188714

/-- `(A040000(n)+2)*A077828(n)/3` -/
def P5469581489268531166.Spec : Prop :=
  ∀ n, P5469581489268531166.a n = (A188714 n : ℚ)

end A188714

/-! ## A188714.P524760780303970830

`(3-A057428(n))*A077828(n)/3`
-/

namespace A188714.P524760780303970830
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 - A057428 n : ℚ) * ((A077828 n : ℚ) / 3)

end

end A188714.P524760780303970830

namespace A188714

/-- `(3-A057428(n))*A077828(n)/3` -/
def P524760780303970830.Spec : Prop :=
  ∀ n, P524760780303970830.a n = (A188714 n : ℚ)

end A188714

/-! ## A188714.P15007444712398774299

`round((char[A017378(n)²]+4)*A077828(n)/3)`
-/

namespace A188714.P15007444712398774299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017378 n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 4 : ℕ) : ℚ) * ((A077828 n : ℚ) / 3))

end

end A188714.P15007444712398774299

namespace A188714

/-- `round((char[A017378(n)²]+4)*A077828(n)/3)` -/
def P15007444712398774299.Spec : Prop :=
  ∀ n, P15007444712398774299.a n = A188714 n

end A188714

/-! ## A188714.P1663135807752365957

`round((char[A107178(n+2)²]+4)*A077828(n)/3)`
-/

namespace A188714.P1663135807752365957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107178 (n + 2) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 4 : ℕ) : ℚ) * ((A077828 n : ℚ) / 3))

end

end A188714.P1663135807752365957

namespace A188714

/-- `round((char[A107178(n+2)²]+4)*A077828(n)/3)` -/
def P1663135807752365957.Spec : Prop :=
  ∀ n, P1663135807752365957.a n = A188714 n

end A188714

/-!
# A188716: a(n) = n + (n-1)*(2^n-2).

The programs for A188716, the canonical program `A188716.P341178310088021676` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188716 has offset 0).

The definition of A188716 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+(n-1)*(2^n-2)` (program `A188716.P341178310088021676`, by `A188716.P341178310088021676.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A188716.P341178310088021676

`n+(n-1)*(2^n-2)`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188716

/-- `n+(n-1)*(2^n-2)` -/
def P341178310088021676.Spec : Prop :=
  ∀ n, P341178310088021676.a n = A188716 n

theorem P341178310088021676.correct : P341178310088021676.Spec := by
  intro n
  simp only [A188716]

end A188716

/-! ## A188716.P6793066950035009544

`ogf((1-5x+11x^2-8x^3)/(1-6x+13x^2-12x^3+4x^4))`
-/

namespace A188716.P6793066950035009544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 11, -8] [1, -6, 13, -12, 4] n

end

end A188716.P6793066950035009544

namespace A188716

/-- `ogf((1-5x+11x^2-8x^3)/(1-6x+13x^2-12x^3+4x^4))` -/
def P6793066950035009544.Spec : Prop :=
  ∀ n, P6793066950035009544.a n = A188716 n

/-- Found by the tactic `generating_function`. -/
theorem P6793066950035009544.correct : P6793066950035009544.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188716, Nat.add_sub_cancel, A188716.P6793066950035009544.a, A188716.P341178310088021676.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A188716

/-! ## A188716.P691680809669428814

`6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=1, a(2)=4, a(3)=15`
-/

namespace A188716.P691680809669428814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4, 15] fun n a =>
  6 * a (n - 1) - 13 * a (n - 2) + 12 * a (n - 3) - 4 * a (n - 4)

end

end A188716.P691680809669428814

namespace A188716

/-- `6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` -/
def P691680809669428814.Spec : Prop :=
  ∀ n, P691680809669428814.a n = A188716 n

/-- Found by the tactic `recursion_induction`. -/
theorem P691680809669428814.correct : P691680809669428814.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A188716, Nat.add_sub_cancel, A188716.P691680809669428814.a, A188716.P341178310088021676.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A188716, Nat.add_sub_cancel, A188716.P691680809669428814.a, A188716.P341178310088021676.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A188716

/-! ## A188716.P7124235192189945171

`abs(n-A048495(n))`
-/

namespace A188716.P7124235192189945171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - A048495 n|

end

end A188716.P7124235192189945171

namespace A188716

/-- `abs(n-A048495(n))` -/
def P7124235192189945171.Spec : Prop :=
  ∀ n, P7124235192189945171.a n = A188716 n

end A188716

/-! ## A188716.P9837930603193547772

`∑[abs(1-A001787(n))]`
-/

namespace A188716.P9837930603193547772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A001787 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188716.P9837930603193547772

namespace A188716

/-- `∑[abs(1-A001787(n))]` -/
def P9837930603193547772.Spec : Prop :=
  ∀ n, P9837930603193547772.a n = A188716 n

end A188716

/-! ## A188716.P8485328965841054645

`∑[abs(2-A005183(n))]`
-/

namespace A188716.P8485328965841054645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A005183 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188716.P8485328965841054645

namespace A188716

/-- `∑[abs(2-A005183(n))]` -/
def P8485328965841054645.Spec : Prop :=
  ∀ n, P8485328965841054645.a n = A188716 n

end A188716

/-! ## A188716.P13927983052721056530

`abs(n-(A000337(n)+1))`
-/

namespace A188716.P13927983052721056530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - (A000337 n + 1)|

end

end A188716.P13927983052721056530

namespace A188716

/-- `abs(n-(A000337(n)+1))` -/
def P13927983052721056530.Spec : Prop :=
  ∀ n, P13927983052721056530.a n = A188716 n

end A188716

/-! ## A188716.P2645775405542945099

`∑[abs(1-abs(A118442(n)))]`
-/

namespace A188716.P2645775405542945099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(1 - |A118442 n|)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188716.P2645775405542945099

namespace A188716

/-- `∑[abs(1-abs(A118442(n)))]` -/
def P2645775405542945099.Spec : Prop :=
  ∀ n, P2645775405542945099.a n = A188716 n

end A188716

/-! ## A188716.P1584216784081442113

`∑[abs(1-A139756(n+1))]`
-/

namespace A188716.P1584216784081442113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A139756 (n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188716.P1584216784081442113

namespace A188716

/-- `∑[abs(1-A139756(n+1))]` -/
def P1584216784081442113.Spec : Prop :=
  ∀ n, P1584216784081442113.a n = A188716 n

end A188716

/-! ## A188716.P2704846382426691475

`∑[abs(1-n*A011782(n))]`
-/

namespace A188716.P2704846382426691475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ) * A011782 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188716.P2704846382426691475

namespace A188716

/-- `∑[abs(1-n*A011782(n))]` -/
def P2704846382426691475.Spec : Prop :=
  ∀ n, P2704846382426691475.a n = A188716 n

end A188716

/-! ## A188716.P9517027195666006148

`∑[abs(1-n*A131577(n))]`
-/

namespace A188716.P9517027195666006148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ) * A131577 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188716.P9517027195666006148

namespace A188716

/-- `∑[abs(1-n*A131577(n))]` -/
def P9517027195666006148.Spec : Prop :=
  ∀ n, P9517027195666006148.a n = A188716 n

end A188716

/-! ## A188716.P8881028444810583720

`∑[abs(1-abs(A085750(n+1)))]`
-/

namespace A188716.P8881028444810583720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(1 - |A085750 (n + 1)|)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188716.P8881028444810583720

namespace A188716

/-- `∑[abs(1-abs(A085750(n+1)))]` -/
def P8881028444810583720.Spec : Prop :=
  ∀ n, P8881028444810583720.a n = A188716 n

end A188716

/-! ## A188716.P9886815773638437536

`∑[abs(1-n/2*A000079(n))]`
-/

namespace A188716.P9886815773638437536
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℚ) / 2 * (A000079 n : ℚ)|

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188716.P9886815773638437536

namespace A188716

/-- `∑[abs(1-n/2*A000079(n))]` -/
def P9886815773638437536.Spec : Prop :=
  ∀ n, P9886815773638437536.a n = (A188716 n : ℚ)

end A188716

/-! ## A188716.P13361273529246430576

`∑[abs(n*A000079(abs(1-n))-1)]`
-/

namespace A188716.P13361273529246430576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((n : ℤ) * A000079 |1 - (n : ℤ)|.toNat - 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188716.P13361273529246430576

namespace A188716

/-- `∑[abs(n*A000079(abs(1-n))-1)]` -/
def P13361273529246430576.Spec : Prop :=
  ∀ n, P13361273529246430576.a n = A188716 n

end A188716

/-! ## A188716.P6723359176296537391

`ceil(A088578(n)/2-n)`
-/

namespace A188716.P6723359176296537391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A088578 n : ℚ) / 2 - (n : ℚ)⌉

end

end A188716.P6723359176296537391

namespace A188716

/-- `ceil(A088578(n)/2-n)` -/
def P6723359176296537391.Spec : Prop :=
  ∀ n, P6723359176296537391.a n = A188716 n

end A188716

/-! ## A188716.P11730864730833563408

`-(A159964(n)-2+n)`
-/

namespace A188716.P11730864730833563408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A159964 n - 2 + (n : ℤ))

end

end A188716.P11730864730833563408

namespace A188716

/-- `-(A159964(n)-2+n)` -/
def P11730864730833563408.Spec : Prop :=
  ∀ n, P11730864730833563408.a n = A188716 n

/-- Found by the tactic `unfold_references`. -/
theorem P11730864730833563408.correct : P11730864730833563408.Spec := by
  intro n
  simp only [A188716, Nat.add_sub_cancel, A188716.P11730864730833563408.a, A188716.P341178310088021676.a, A159964, A159964.P12711502051530852782.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A188716

/-!
# A188717: Primes p such that all prime factors of p-1 have exponent 4.

The programs for A188717, there is no canonical definition to state claims against.
-/

/-! ## A188717.P7793780736715553873

`record[A089120(∏{p}[n+1, #]²)]`
-/

namespace A188717.P7793780736715553873
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089120 ((∏ p ∈ Nat.primeFactors (f2 n), p) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188717.P7793780736715553873

/-! ## A188717.P4785527150131417201

`record[A089120((1+n)*∏{p}[n+1, #])]`
-/

namespace A188717.P4785527150131417201
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089120 ((1 + n) * (∏ p ∈ Nat.primeFactors (f2 n), p))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188717.P4785527150131417201

/-! ## A188717.P10968204490022608205

`record[A089120(A062503(n+1))]`
-/

namespace A188717.P10968204490022608205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089120 (A062503 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188717.P10968204490022608205

/-!
# A188718: a(n) = 4^n*R_n where R_n are the coefficients discussed in A188984.

The programs for A188718, there is no canonical definition to state claims against.
-/

/-! ## A188718.P1679746476469133188

`A001316(n)*A188984(n)`
-/

namespace A188718.P1679746476469133188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n * A188984 n

end

end A188718.P1679746476469133188

/-! ## A188718.P2262862803488773656

`sqrt(A102376(n))*A188984(n)`
-/

namespace A188718.P2262862803488773656
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A102376 n : ℝ) * (A188984 n : ℝ)

end

end A188718.P2262862803488773656

/-! ## A188718.P12877059079214296866

`(A038573(n)+1)*A188984(n)`
-/

namespace A188718.P12877059079214296866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A038573 n + 1) * A188984 n

end

end A188718.P12877059079214296866

/-! ## A188718.P12921341138911179010

`A000079(A000120(n))*A188984(n)`
-/

namespace A188718.P12921341138911179010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A000120 n).toNat * A188984 n

end

end A188718.P12921341138911179010

/-! ## A188718.P15721027648983787090

`A000005(A019565(n))*A188984(n)`
-/

namespace A188718.P15721027648983787090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A019565 n).toNat * A188984 n

end

end A188718.P15721027648983787090

/-!
# A188719: Number of safe primes < 10^n.

The programs for A188719, there is no canonical definition to state claims against.
-/

/-! ## A188719.P17856924190809296734

`A194386(A376478(n+1)+A371723(n))`
-/

namespace A188719.P17856924190809296734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194386 (A376478 (n + 1) + A371723 n).toNat

end

end A188719.P17856924190809296734

/-!
# A188740: Number of n X n binary arrays without the pattern 1 1 1 diagonally, vertically or antidiagonally.

The programs for A188740, there is no canonical definition to state claims against.
-/

/-! ## A188740.P17370107030581112279

`A188747(∑[4*n]+1)`
-/

namespace A188740.P17370107030581112279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188747 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A188740.P17370107030581112279

/-! ## A188740.P1312484479705888898

`record[root(A188747(n+1), A143182(n))]`
-/

namespace A188740.P1312484479705888898
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A188747 (n + 1) : ℝ) ^ (1 / (A143182 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188740.P1312484479705888898

/-! ## A188740.P12702688981347405527

`record[gcd(A188747(n+1), A257570(n+1))]`
-/

namespace A188740.P12702688981347405527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A188747 (n + 1)) (A257570 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188740.P12702688981347405527

/-!
# A188741: Number of nX3 binary arrays without the pattern 1 1 1 diagonally, vertically or antidiagonally.

The programs for A188741, there is no canonical definition to state claims against.
-/

/-! ## A188741.P17914791885525170184

`A188747(∑[n+3]+1)`
-/

namespace A188741.P17914791885525170184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188747 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A188741.P17914791885525170184

/-! ## A188741.P16865036639124295684

`record[A188747(A198464(n+1))]`
-/

namespace A188741.P16865036639124295684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188747 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188741.P16865036639124295684

/-!
# A188742: Number of nX4 binary arrays without the pattern 1 1 1 diagonally, vertically or antidiagonally.

The programs for A188742, there is no canonical definition to state claims against.
-/

/-! ## A188742.P5963142518091444570

`A188747(A141214(n+1))`
-/

namespace A188742.P5963142518091444570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188747 (A141214 (n + 1)).toNat

end

end A188742.P5963142518091444570

/-!
# A188743: Number of nX5 binary arrays without the pattern 1 1 1 diagonally, vertically or antidiagonally.

The programs for A188743, there is no canonical definition to state claims against.
-/

/-! ## A188743.P14299255367272896985

`A188747(Δ[A264443(n)])`
-/

namespace A188743.P14299255367272896985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188747 (f1 (n + 1) - f1 n).toNat

end

end A188743.P14299255367272896985

/-!
# A188744: Number of nX6 binary arrays without the pattern 1 1 1 diagonally, vertically or antidiagonally.

The programs for A188744, there is no canonical definition to state claims against.
-/

/-! ## A188744.P8549995917203072172

`A188747(A052905(n+3))`
-/

namespace A188744.P8549995917203072172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188747 (A052905 (n + 3)).toNat

end

end A188744.P8549995917203072172

/-!
# A188745: Number of n X 7 binary arrays without the pattern 1 1 1 diagonally, vertically or antidiagonally.

The programs for A188745, there is no canonical definition to state claims against.
-/

/-! ## A188745.P15071958992369840036

`A188747(A055999(n+4))`
-/

namespace A188745.P15071958992369840036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188747 (A055999 (n + 4)).toNat

end

end A188745.P15071958992369840036

/-!
# A188746: Number of nX8 binary arrays without the pattern 1 1 1 diagonally, vertically or antidiagonally.

The programs for A188746, there is no canonical definition to state claims against.
-/

/-! ## A188746.P9845721887818750116

`A188747(eq[5, A219347(n)])`
-/

namespace A188746.P9845721887818750116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188747 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A188746.P9845721887818750116

/-!
# A188747: T(n,k)=Number of nXk binary arrays without the pattern 1 1 1 diagonally, vertically or antidiagonally.

The programs for A188747, there is no canonical definition to state claims against.
-/

/-! ## A188747.P4959020526031385588

`A189696(n+1)+A025469(A051164(n))`
-/

namespace A188747.P4959020526031385588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189696 (n + 1) + A025469 (A051164 n).toNat

end

end A188747.P4959020526031385588

/-! ## A188747.P7275930911020662774

`A189696(n+1)+A055641(A026786(n))`
-/

namespace A188747.P7275930911020662774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189696 (n + 1) + A055641 (A026786 n).toNat

end

end A188747.P7275930911020662774

/-! ## A188747.P2879233988214796684

`A189696(n+1)+A025469(A113225(n))`
-/

namespace A188747.P2879233988214796684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189696 (n + 1) + A025469 (A113225 n).toNat

end

end A188747.P2879233988214796684

/-! ## A188747.P3271776763116566470

`A189696(n+1)+A025469(A129952(n))`
-/

namespace A188747.P3271776763116566470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189696 (n + 1) + A025469 (A129952 n).toNat

end

end A188747.P3271776763116566470

/-! ## A188747.P11749464514710177959

`A189696(n+1)+A010054(A174465(n+2))`
-/

namespace A188747.P11749464514710177959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189696 (n + 1) + A010054 (A174465 (n + 2)).toNat

end

end A188747.P11749464514710177959

/-!
# A188748: Number of 3 X n binary arrays without the pattern 1 1 1 diagonally, vertically or antidiagonally.

The programs for A188748, the canonical program `A188748.P4547481322160255914` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188748 has offset 1).

The definition of A188748 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 128 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188748.P4547481322160255914

`ogf((7+7x+12x^2-8x^3-36x^4-12x^5)/(1-6x+2x^2-11x^3-10x^4+30x^5+12x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188748

/-- `ogf((7+7x+12x^2-8x^3-36x^4-12x^5)/(1-6x+2x^2-11x^3-10x^4+30x^5+12x^6))` -/
def P4547481322160255914.Spec : Prop :=
  ∀ n, P4547481322160255914.a n = A188748 (n + 1)

theorem P4547481322160255914.correct : P4547481322160255914.Spec := by
  intro n
  simp only [A188748, Nat.add_sub_cancel]

end A188748

/-! ## A188748.P15403367983254840899

`A189696(∑[n+2]+4)`
-/

namespace A188748.P15403367983254840899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189696 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A188748.P15403367983254840899

namespace A188748

/-- `A189696(∑[n+2]+4)` -/
def P15403367983254840899.Spec : Prop :=
  ∀ n, P15403367983254840899.a n = A188748 (n + 1)

end A188748

/-! ## A188748.P15574332578617331687

`A188747(A167614(n+1))`
-/

namespace A188748.P15574332578617331687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188747 (A167614 (n + 1)).toNat

end

end A188748.P15574332578617331687

namespace A188748

/-- `A188747(A167614(n+1))` -/
def P15574332578617331687.Spec : Prop :=
  ∀ n, P15574332578617331687.a n = A188748 (n + 1)

end A188748

/-! ## A188748.P14781125216877753878

`A189617(A034856(n+2))`
-/

namespace A188748.P14781125216877753878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189617 (A034856 (n + 2)).toNat

end

end A188748.P14781125216877753878

namespace A188748

/-- `A189617(A034856(n+2))` -/
def P14781125216877753878.Spec : Prop :=
  ∀ n, P14781125216877753878.a n = A188748 (n + 1)

end A188748

/-! ## A188748.P3949655280937096943

`A223669(A000124(n+2)+n)`
-/

namespace A188748.P3949655280937096943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223669 (A000124 (n + 2) + (n : ℤ)).toNat

end

end A188748.P3949655280937096943

namespace A188748

/-- `A223669(A000124(n+2)+n)` -/
def P3949655280937096943.Spec : Prop :=
  ∀ n, P3949655280937096943.a n = A188748 (n + 1)

end A188748

/-!
# A188749: Number of 4 X n binary arrays without the pattern 1 1 1 diagonally, vertically or antidiagonally.

The programs for A188749, there is no canonical definition to state claims against.
-/

/-! ## A188749.P17083663471317176829

`A188747(A141214(n)+7)`
-/

namespace A188749.P17083663471317176829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188747 (A141214 n + 7).toNat

end

end A188749.P17083663471317176829

/-!
# A188750: Number of 5Xn binary arrays without the pattern 1 1 1 diagonally, vertically or antidiagonally.

The programs for A188750, there is no canonical definition to state claims against.
-/

/-! ## A188750.P15328671044960289080

`A188747(A167499(n+3))`
-/

namespace A188750.P15328671044960289080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188747 (A167499 (n + 3)).toNat

end

end A188750.P15328671044960289080

/-!
# A188751: Number of 6Xn binary arrays without the pattern 1 1 1 diagonally, vertically or antidiagonally.

The programs for A188751, there is no canonical definition to state claims against.
-/

/-! ## A188751.P4339257837204643068

`A188747(A056115(n)+21)`
-/

namespace A188751.P4339257837204643068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188747 (A056115 n + 21).toNat

end

end A188751.P4339257837204643068

/-!
# A188752: Number of 7Xn binary arrays without the pattern 1 1 1 diagonally, vertically or antidiagonally.

The programs for A188752, there is no canonical definition to state claims against.
-/

/-! ## A188752.P12368677494306627616

`A188747(A056119(n)+28)`
-/

namespace A188752.P12368677494306627616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188747 (A056119 n + 28).toNat

end

end A188752.P12368677494306627616

/-!
# A188753: Number of 8 X n binary arrays without the pattern 1 1 1 diagonally, vertically or antidiagonally.

The programs for A188753, there is no canonical definition to state claims against.
-/

/-! ## A188753.P16044390746569918434

`A188747(eq[13, A066657(n)])`
-/

namespace A188753.P16044390746569918434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188747 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A188753.P16044390746569918434

/-!
# A188754: Primes in A031344.

The programs for A188754, there is no canonical definition to state claims against.
-/

/-! ## A188754.P14801470066323599646

`p?[A031344(n+1)]`
-/

namespace A188754.P14801470066323599646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A188754.P14801470066323599646

/-! ## A188754.P15291495730161633460

`∩[A031344(n+1), A380468(n+1)]`
-/

namespace A188754.P15291495730161633460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P15291495730161633460

/-! ## A188754.P235198256328958683

`∩[A000040(n+1), A031344(n+1)]`
-/

namespace A188754.P235198256328958683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P235198256328958683

/-! ## A188754.P10674610401495684495

`∩[A008578(n+1), A031344(n+1)]`
-/

namespace A188754.P10674610401495684495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P10674610401495684495

/-! ## A188754.P12916114210670602490

`∩[A031344(n+1), A033946(n+1)]`
-/

namespace A188754.P12916114210670602490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P12916114210670602490

/-! ## A188754.P6314627666434163448

`∩[A031344(n+1), A046022(n+1)]`
-/

namespace A188754.P6314627666434163448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P6314627666434163448

/-! ## A188754.P742677957286698558

`∩[A031344(n+1), A051948(n+1)]`
-/

namespace A188754.P742677957286698558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P742677957286698558

/-! ## A188754.P4419539658312499908

`∩[A031344(n+1), A053813(n+1)]`
-/

namespace A188754.P4419539658312499908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P4419539658312499908

/-! ## A188754.P4512865562273832579

`∩[A031344(n+1), A066050(n+1)]`
-/

namespace A188754.P4512865562273832579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P4512865562273832579

/-! ## A188754.P16263689365776660364

`∩[A031344(n+1), A067126(n+1)]`
-/

namespace A188754.P16263689365776660364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P16263689365776660364

/-! ## A188754.P11969683355270775953

`∩[A031344(n+1), A067133(n+1)]`
-/

namespace A188754.P11969683355270775953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067133 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P11969683355270775953

/-! ## A188754.P13839800725502430570

`∩[A031344(n+1), A093515(n+1)]`
-/

namespace A188754.P13839800725502430570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P13839800725502430570

/-! ## A188754.P1777036016564433825

`∩[A031344(n+1), A106118(n+1)]`
-/

namespace A188754.P1777036016564433825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106118 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P1777036016564433825

/-! ## A188754.P5275050139509191030

`∩[A031344(n+1), A116974(n+1)]`
-/

namespace A188754.P5275050139509191030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P5275050139509191030

/-! ## A188754.P13261769388694180965

`∩[A031344(n+1), A158611(n+1)]`
-/

namespace A188754.P13261769388694180965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P13261769388694180965

/-! ## A188754.P5360427746206331178

`∩[A031344(n+1), A174090(n+1)]`
-/

namespace A188754.P5360427746206331178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P5360427746206331178

/-! ## A188754.P17310821414388773164

`∩[A031344(n+1), A175787(n+1)]`
-/

namespace A188754.P17310821414388773164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P17310821414388773164

/-! ## A188754.P1910017929251884267

`∩[A031344(n+1), A182986(n+1)]`
-/

namespace A188754.P1910017929251884267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P1910017929251884267

/-! ## A188754.P14241355918928407840

`∩[A031344(n+1), A201879(n+1)]`
-/

namespace A188754.P14241355918928407840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201879 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P14241355918928407840

/-! ## A188754.P8797616071705521780

`∩[A031344(n+1), A283599(n+1)]`
-/

namespace A188754.P8797616071705521780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283599 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188754.P8797616071705521780

/-!
# A188756: Number of n X n binary arrays without the pattern 0 0 1 vertically or horizontally.

The programs for A188756, there is no canonical definition to state claims against.
-/

/-! ## A188756.P13763929659041662575

`A188763(∑[4*n]+1)`
-/

namespace A188756.P13763929659041662575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188763 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A188756.P13763929659041662575

/-! ## A188756.P12544200445514365047

`record[root(A188763(n+1), A143182(n))]`
-/

namespace A188756.P12544200445514365047
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A188763 (n + 1) : ℝ) ^ (1 / (A143182 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188756.P12544200445514365047

/-! ## A188756.P10070807666863474347

`record[gcd(A188763(n+1), A323833(n))]`
-/

namespace A188756.P10070807666863474347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A188763 (n + 1)) (A323833 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188756.P10070807666863474347

/-!
# A188757: Number of nX3 binary arrays without the pattern 0 0 1 vertically or horizontally.

The programs for A188757, there is no canonical definition to state claims against.
-/

/-! ## A188757.P18290878238203301333

`A188763(∑[n+2]+4)`
-/

namespace A188757.P18290878238203301333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188763 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A188757.P18290878238203301333

/-!
# A188758: Number of nX4 binary arrays without the pattern 0 0 1 vertically or horizontally.

The programs for A188758, there is no canonical definition to state claims against.
-/

/-! ## A188758.P10465898592906030625

`A188763(A052905(n)+9)`
-/

namespace A188758.P10465898592906030625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188763 (A052905 n + 9).toNat

end

end A188758.P10465898592906030625

/-! ## A188758.P2917297461305855062

`A188763(A141214(n+1))`
-/

namespace A188758.P2917297461305855062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188763 (A141214 (n + 1)).toNat

end

end A188758.P2917297461305855062

/-!
# A188759: Number of nX5 binary arrays without the pattern 0 0 1 vertically or horizontally.

The programs for A188759, there is no canonical definition to state claims against.
-/

/-! ## A188759.P5534799119896696428

`A188763(A155212(n)+13)`
-/

namespace A188759.P5534799119896696428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188763 (A155212 n + 13).toNat

end

end A188759.P5534799119896696428

/-! ## A188759.P17076654308007697120

`A188763(A374005(n+1))`
-/

namespace A188759.P17076654308007697120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188763 (A374005 (n + 1)).toNat

end

end A188759.P17076654308007697120

/-!
# A188760: Number of nX6 binary arrays without the pattern 0 0 1 vertically or horizontally.

The programs for A188760, there is no canonical definition to state claims against.
-/

/-! ## A188760.P7029763240920061010

`A188763(eq[7, A131818(n+1)])`
-/

namespace A188760.P7029763240920061010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188763 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A188760.P7029763240920061010

/-! ## A188760.P305260457643569286

`A188763(A374007(n+1))`
-/

namespace A188760.P305260457643569286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188763 (A374007 (n + 1)).toNat

end

end A188760.P305260457643569286

/-!
# A188761: Number of nX7 binary arrays without the pattern 0 0 1 vertically or horizontally.

The programs for A188761, there is no canonical definition to state claims against.
-/

/-! ## A188761.P15014348549127247092

`A188763(eq[11, A066657(n)])`
-/

namespace A188761.P15014348549127247092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188763 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A188761.P15014348549127247092

/-! ## A188761.P16243075638293371029

`A188763(A374008(n+1))`
-/

namespace A188761.P16243075638293371029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188763 (A374008 (n + 1)).toNat

end

end A188761.P16243075638293371029

/-!
# A188762: Number of nX8 binary arrays without the pattern 0 0 1 vertically or horizontally.

The programs for A188762, there is no canonical definition to state claims against.
-/

/-! ## A188762.P13820761922774946015

`A188763(eq[13, A066657(n)])`
-/

namespace A188762.P13820761922774946015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188763 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A188762.P13820761922774946015

/-! ## A188762.P14037266572971610647

`A188763(A374009(n+1))`
-/

namespace A188762.P14037266572971610647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188763 (A374009 (n + 1)).toNat

end

end A188762.P14037266572971610647

/-!
# A188763: T(n,k)=Number of nXk binary arrays without the pattern 0 0 1 vertically or horizontally.

The programs for A188763, there is no canonical definition to state claims against.
-/

/-! ## A188763.P3861092489303550619

`A188523(n+1)+A185203(A131131(n))`
-/

namespace A188763.P3861092489303550619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188523 (n + 1) + A185203 (A131131 n).toNat

end

end A188763.P3861092489303550619

/-! ## A188763.P16975088327194335899

`A188523(n+1)+A185203(A134066(n))`
-/

namespace A188763.P16975088327194335899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188523 (n + 1) + A185203 (A134066 n).toNat

end

end A188763.P16975088327194335899

/-! ## A188763.P1678872339248371529

`A188851(n+1)+A186747(A174545(n))`
-/

namespace A188763.P1678872339248371529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188851 (n + 1) + A186747 (A174545 n).toNat

end

end A188763.P1678872339248371529

/-! ## A188763.P10683382856818347196

`A268688(A135302(n))+A206785(n+1)`
-/

namespace A188763.P10683382856818347196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268688 (A135302 n).toNat + A206785 (n + 1)

end

end A188763.P10683382856818347196

/-! ## A188763.P7833654695568534829

`xor(A123262(A059328(n)), A206785(n+1))`
-/

namespace A188763.P7833654695568534829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A123262 (A059328 n).toNat) (A206785 (n + 1))

end

end A188763.P7833654695568534829

/-!
# A188764: Primes p such that all prime factors of p-2 have exponent 3.

The programs for A188764, there is no canonical definition to state claims against.
-/

/-! ## A188764.P1180528504919067739

`∩[A084380(A005117(n+1)), A144953(n+1)]`
-/

namespace A188764.P1180528504919067739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084380 (A005117 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144953 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A188764.P1180528504919067739

/-!
# A188765: Number of binary strings of length n with no substrings equal to 00000 or 00100.

The programs for A188765, the canonical program `A188765.P10662347646904677447` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188765 has offset 0).

The definition of A188765 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A188765.P10662347646904677447

`ogf((1+x+x^2+2x^3+3x^4+2x^5+x^6)/(1-x-x^2-x^4-2x^5-2x^6-x^7))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188765

/-- `ogf((1+x+x^2+2x^3+3x^4+2x^5+x^6)/(1-x-x^2-x^4-2x^5-2x^6-x^7))` -/
def P10662347646904677447.Spec : Prop :=
  ∀ n, P10662347646904677447.a n = A188765 n

theorem P10662347646904677447.correct : P10662347646904677447.Spec := by
  intro n
  simp only [A188765]

end A188765

/-! ## A188765.P9298512905817013048

`A164231(n)+A132896(A054360(n+1))`
-/

namespace A188765.P9298512905817013048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164231 n + A132896 (A054360 (n + 1)).toNat

end

end A188765.P9298512905817013048

namespace A188765

/-- `A164231(n)+A132896(A054360(n+1))` -/
def P9298512905817013048.Spec : Prop :=
  ∀ n, P9298512905817013048.a n = A188765 n

end A188765

/-! ## A188765.P2034368190629768631

`A001462(A079120(n))`
-/

namespace A188765.P2034368190629768631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A079120 n).toNat

end

end A188765.P2034368190629768631

namespace A188765

/-- `A001462(A079120(n))` -/
def P2034368190629768631.Spec : Prop :=
  ∀ n, P2034368190629768631.a n = A188765 n

end A188765

/-! ## A188765.P10039375455602556340

`A185283(A220948(n))`
-/

namespace A188765.P10039375455602556340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185283 (A220948 n).toNat

end

end A188765.P10039375455602556340

namespace A188765

/-- `A185283(A220948(n))` -/
def P10039375455602556340.Spec : Prop :=
  ∀ n, P10039375455602556340.a n = A188765 n

end A188765

/-! ## A188765.P15852332978718225371

`∑[A000194(A150052(n))]`
-/

namespace A188765.P15852332978718225371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A150052 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188765.P15852332978718225371

namespace A188765

/-- `∑[A000194(A150052(n))]` -/
def P15852332978718225371.Spec : Prop :=
  ∀ n, P15852332978718225371.a n = A188765 n

end A188765

/-!
# A188766: Numbers n such that the number of decompositions of 2n into sum of two primes (counting 1 as a prime) is 1 or a composite.

The programs for A188766, there is no canonical definition to state claims against.
-/

/-! ## A188766.P12658985995081520764

`eq[1, A005171(A001031(1+n))]+1`
-/

namespace A188766.P12658985995081520764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A001031 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A188766.P12658985995081520764

/-! ## A188766.P18354846343480567833

`lt[0, A005171(A001031(abs(n-1)+1))]`
-/

namespace A188766.P18354846343480567833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A001031 (|(n : ℤ) - 1| + 1).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A188766.P18354846343480567833

/-! ## A188766.P6624863952117599230

`record[A000027(n+1)*A005171(A001031(n+1))]`
-/

namespace A188766.P6624863952117599230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A005171 (A001031 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188766.P6624863952117599230

/-! ## A188766.P14052453039472878744

`record[A005171(A001031(n+1))*A130446(n+1)]`
-/

namespace A188766.P14052453039472878744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A001031 (n + 1)).toNat * A130446 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188766.P14052453039472878744

/-! ## A188766.P6320872416034049054

`record[A005171(A001031(n+1))*A008619(2*n)]`
-/

namespace A188766.P6320872416034049054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A001031 (n + 1)).toNat * A008619 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188766.P6320872416034049054

/-! ## A188766.P13903103606307665313

`record[A005171(A001031(n+1))*A052938(2*n)]`
-/

namespace A188766.P13903103606307665313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A001031 (n + 1)).toNat * A052938 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188766.P13903103606307665313

/-! ## A188766.P5116376638251826191

`record[A005171(A001031(n+1))*A065033(2*n+1)]`
-/

namespace A188766.P5116376638251826191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A001031 (n + 1)).toNat * A065033 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188766.P5116376638251826191

/-!
# A188767: Number of n X n binary arrays without the pattern 0 1 0 vertically or horizontally.

The programs for A188767, there is no canonical definition to state claims against.
-/

/-! ## A188767.P17233274870295997550

`A188774(∑[4*n]+1)`
-/

namespace A188767.P17233274870295997550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A188767.P17233274870295997550

/-! ## A188767.P4681030950928497971

`record[A003982(n)*A188774(n+1)]`
-/

namespace A188767.P4681030950928497971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A188774 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188767.P4681030950928497971

/-! ## A188767.P14168044058300947389

`record[gcd(A114327(n), A188774(n+1))]`
-/

namespace A188767.P14168044058300947389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A188774 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A188767.P14168044058300947389

/-!
# A188768: Number of nX3 binary arrays without the pattern 0 1 0 vertically or horizontally.

The programs for A188768, there is no canonical definition to state claims against.
-/

/-! ## A188768.P13880541532146879514

`A206889(∑[n+2]+4)`
-/

namespace A188768.P13880541532146879514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206889 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A188768.P13880541532146879514

/-! ## A188768.P8106016661111710093

`A188774(A167614(n+1))`
-/

namespace A188768.P8106016661111710093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (A167614 (n + 1)).toNat

end

end A188768.P8106016661111710093

/-!
# A188769: Number of nX4 binary arrays without the pattern 0 1 0 vertically or horizontally.

The programs for A188769, there is no canonical definition to state claims against.
-/

/-! ## A188769.P15625975700023181947

`A188774(A141214(n)+7)`
-/

namespace A188769.P15625975700023181947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (A141214 n + 7).toNat

end

end A188769.P15625975700023181947

/-! ## A188769.P10619939235937830077

`A188774(A141214(n+1))`
-/

namespace A188769.P10619939235937830077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (A141214 (n + 1)).toNat

end

end A188769.P10619939235937830077

/-!
# A188770: Number of nX5 binary arrays without the pattern 0 1 0 vertically or horizontally.

The programs for A188770, there is no canonical definition to state claims against.
-/

/-! ## A188770.P1201569901869867131

`A188774(A056000(n)+15)`
-/

namespace A188770.P1201569901869867131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (A056000 n + 15).toNat

end

end A188770.P1201569901869867131

/-! ## A188770.P6332969356105934730

`A188774(Δ[A264443(n)])`
-/

namespace A188770.P6332969356105934730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (f1 (n + 1) - f1 n).toNat

end

end A188770.P6332969356105934730

/-!
# A188771: Number of nX6 binary arrays without the pattern 0 1 0 vertically or horizontally.

The programs for A188771, there is no canonical definition to state claims against.
-/

/-! ## A188771.P9720292391987925207

`A188774(A167614(n+4)+3)`
-/

namespace A188771.P9720292391987925207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (A167614 (n + 4) + 3).toNat

end

end A188771.P9720292391987925207

/-! ## A188771.P6074402682022182797

`A188774(A374007(n+1))`
-/

namespace A188771.P6074402682022182797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (A374007 (n + 1)).toNat

end

end A188771.P6074402682022182797

/-!
# A188772: Number of n X 7 binary arrays without the pattern 0 1 0 vertically or horizontally.

The programs for A188772, there is no canonical definition to state claims against.
-/

/-! ## A188772.P981941932157353972

`A188774(A000217(n+6)+7)`
-/

namespace A188772.P981941932157353972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (A000217 (n + 6) + 7).toNat

end

end A188772.P981941932157353972

/-! ## A188772.P18123713177808731653

`A188774(A374008(n+1))`
-/

namespace A188772.P18123713177808731653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (A374008 (n + 1)).toNat

end

end A188772.P18123713177808731653

/-!
# A188773: Number of nX8 binary arrays without the pattern 0 1 0 vertically or horizontally.

The programs for A188773, there is no canonical definition to state claims against.
-/

/-! ## A188773.P4680270606848107391

`A188774(eq[9, A131818(n+1)])`
-/

namespace A188773.P4680270606848107391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A188773.P4680270606848107391

/-! ## A188773.P12972881995252619896

`A188774(A374009(n+1))`
-/

namespace A188773.P12972881995252619896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (A374009 (n + 1)).toNat

end

end A188773.P12972881995252619896

/-!
# A188774: T(n,k)=Number of nXk binary arrays without the pattern 0 1 0 vertically or horizontally.

The programs for A188774, there is no canonical definition to state claims against.
-/

/-! ## A188774.P17220286579126572759

`A206889(n+1)+A025465(A132832(n))`
-/

namespace A188774.P17220286579126572759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206889 (n + 1) + A025465 (A132832 n).toNat

end

end A188774.P17220286579126572759

/-! ## A188774.P8461295773012591034

`A206889(n+1)+A025465(A276658(n))`
-/

namespace A188774.P8461295773012591034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206889 (n + 1) + A025465 (A276658 n).toNat

end

end A188774.P8461295773012591034

/-! ## A188774.P16477499286694481438

`A336355(A007481(n))+A206889(n+1)`
-/

namespace A188774.P16477499286694481438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336355 (A007481 n).toNat + A206889 (n + 1)

end

end A188774.P16477499286694481438

/-! ## A188774.P737988171407588181

`A336355(A028909(n))+A206889(n+1)`
-/

namespace A188774.P737988171407588181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336355 (A028909 n).toNat + A206889 (n + 1)

end

end A188774.P737988171407588181

/-! ## A188774.P3396495372070301522

`A206889(n+1)-A178798(A100861(n))`
-/

namespace A188774.P3396495372070301522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206889 (n + 1) - A178798 (A100861 n).toNat

end

end A188774.P3396495372070301522

/-!
# A188776: Numbers n such that Sum_{k=1..n} k^k == 1 (mod n).

The programs for A188776, there is no canonical definition to state claims against.
-/

/-! ## A188776.P7813664315113928627

`A349156(A093397(n+2))+A093397(n+2)`
-/

namespace A188776.P7813664315113928627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349156 (A093397 (n + 2)).toNat + A093397 (n + 2)

end

end A188776.P7813664315113928627

/-!
# A188777: T(n,k) = Number of n-turn bishop's tours on a k X k board summed over all starting positions.

The programs for A188777, there is no canonical definition to state claims against.
-/

/-! ## A188777.P15478588691768169131

`A187046(n+1)+A185215(A035042(n))`
-/

namespace A188777.P15478588691768169131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187046 (n + 1) + A185215 (A035042 n).toNat

end

end A188777.P15478588691768169131

/-! ## A188777.P16801240220859269526

`A187046(n+1)+A124482(A026681(n+1))`
-/

namespace A188777.P16801240220859269526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187046 (n + 1) + A124482 (A026681 (n + 1)).toNat

end

end A188777.P16801240220859269526

/-! ## A188777.P12899350323958714132

`A299302(A299321(n+1))+A187046(n+1)`
-/

namespace A188777.P12899350323958714132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299302 (A299321 (n + 1)).toNat + A187046 (n + 1)

end

end A188777.P12899350323958714132

/-!
# A188778: Number of 3-turn bishop's tours on an n X n board summed over all starting positions.

The programs for A188778, the canonical program `A188778.P14252274079525233859` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188778 has offset 1).

The definition of A188778 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188778.P14252274079525233859

`ogf((28x^2+40x^3+20x^4)/(1-4x+5x^2-5x^4+4x^5-x^6))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188778

/-- `ogf((28x^2+40x^3+20x^4)/(1-4x+5x^2-5x^4+4x^5-x^6))` -/
def P14252274079525233859.Spec : Prop :=
  ∀ n, P14252274079525233859.a n = A188778 (n + 1)

theorem P14252274079525233859.correct : P14252274079525233859.Spec := by
  intro n
  simp only [A188778, Nat.add_sub_cancel]

end A188778

/-! ## A188778.P3867550815486276709

`A188777(∑[n+2]+4)`
-/

namespace A188778.P3867550815486276709
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188777 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A188778.P3867550815486276709

namespace A188778

/-- `A188777(∑[n+2]+4)` -/
def P3867550815486276709.Spec : Prop :=
  ∀ n, P3867550815486276709.a n = A188778 (n + 1)

end A188778

/-!
# A188779: Number of 4-turn bishop's tours on an n X n board summed over all starting positions.

The programs for A188779, the canonical program `A188779.P6832179193918442702` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188779 has offset 1).

The definition of A188779 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188779.P6832179193918442702

`ogf((24x^2+232x^3+504x^4+344x^5+112x^6)/(1-4x+4x^2+4x^3-10x^4+4x^5+4x^6-4x^7+x^8))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188779

/-- `ogf((24x^2+232x^3+504x^4+344x^5+112x^6)/(1-4x+4x^2+4x^3-10x^4+4x^5+4x^6-4x^7+x^8))` -/
def P6832179193918442702.Spec : Prop :=
  ∀ n, P6832179193918442702.a n = A188779 (n + 1)

theorem P6832179193918442702.correct : P6832179193918442702.Spec := by
  intro n
  simp only [A188779, Nat.add_sub_cancel]

end A188779

/-! ## A188779.P4546910727788238037

`A188777(∑[n+3]+7)`
-/

namespace A188779.P4546910727788238037
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188777 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A188779.P4546910727788238037

namespace A188779

/-- `A188777(∑[n+3]+7)` -/
def P4546910727788238037.Spec : Prop :=
  ∀ n, P4546910727788238037.a n = A188779 (n + 1)

end A188779

/-!
# A188780: Number of 5-turn bishop's tours on an n X n board summed over all starting positions.

The programs for A188780, there is no canonical definition to state claims against.
-/

/-! ## A188780.P2965529184371340426

`A188777(∑[n+4]+11)`
-/

namespace A188780.P2965529184371340426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188777 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A188780.P2965529184371340426

/-!
# A188781: Number of 6-turn bishop's tours on an n X n board summed over all starting positions.

The programs for A188781, there is no canonical definition to state claims against.
-/

/-! ## A188781.P15788335534507781564

`A188777(A166136(n+4))`
-/

namespace A188781.P15788335534507781564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188777 (A166136 (n + 4)).toNat

end

end A188781.P15788335534507781564

/-!
# A188782: Number of 7-turn bishop's tours on an n X n board summed over all starting positions.

The programs for A188782, there is no canonical definition to state claims against.
-/

/-! ## A188782.P18151982377971381456

`A188777(A302537(n)+27)`
-/

namespace A188782.P18151982377971381456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188777 (A302537 n + 27).toNat

end

end A188782.P18151982377971381456

/-!
# A188783: Number of 8-turn bishop's tours on an n X n board summed over all starting positions.

The programs for A188783, there is no canonical definition to state claims against.
-/

/-! ## A188783.P722086284161175991

`A188777(eq[13, A066657(n)])`
-/

namespace A188783.P722086284161175991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188777 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A188783.P722086284161175991

/-!
# A188784: T(n,k) = Number of n-step self-avoiding walks on a k X k X k X k 4-cube summed over all starting positions.

The programs for A188784, there is no canonical definition to state claims against.
-/

/-! ## A188784.P15066346369503853922

`A187189(A270436(n+1))²`
-/

namespace A188784.P15066346369503853922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187189 (A270436 (n + 1)).toNat ^ 2

end

end A188784.P15066346369503853922

/-! ## A188784.P11226923125689680426

`A100196(A187189(n+1)^3)`
-/

namespace A188784.P11226923125689680426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A187189 (n + 1) ^ 3).toNat

end

end A188784.P11226923125689680426

/-!
# A188785: Number of 2-step self-avoiding walks on an n X n X n X n 4-cube summed over all starting positions.

The programs for A188785, the canonical program `A188785.P6870109204826159088` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188785 has offset 1).

The definition of A188785 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188785.P6870109204826159088

`ogf((64x+112x^2+16x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188785

/-- `ogf((64x+112x^2+16x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P6870109204826159088.Spec : Prop :=
  ∀ n, P6870109204826159088.a n = A188785 (n + 1)

theorem P6870109204826159088.correct : P6870109204826159088.Spec := by
  intro n
  simp only [A188785, Nat.add_sub_cancel]

end A188785

/-! ## A188785.P14797794995009147181

`8*(n+1)^4-8*(n+1)^3`
-/

namespace A188785.P14797794995009147181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * (n + 1) ^ 4 : ℤ) - (8 * (n + 1) ^ 3 : ℤ)

end

end A188785.P14797794995009147181

namespace A188785

/-- `8*(n+1)^4-8*(n+1)^3` -/
def P14797794995009147181.Spec : Prop :=
  ∀ n, P14797794995009147181.a n = A188785 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14797794995009147181.correct : P14797794995009147181.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188785, Nat.add_sub_cancel, A188785.P14797794995009147181.a, A188785.P6870109204826159088.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A188785

/-! ## A188785.P9071777122030392668

`lcm(2, n*(2*(n+1))^3)`
-/

namespace A188785.P9071777122030392668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n * (2 * (n + 1)) ^ 3)

end

end A188785.P9071777122030392668

namespace A188785

/-- `lcm(2, n*(2*(n+1))^3)` -/
def P9071777122030392668.Spec : Prop :=
  ∀ n, (P9071777122030392668.a n : ℤ) = A188785 (n + 1)

end A188785

/-! ## A188785.P5188012451518368277

`-(n*(2*xor(n, -1))^3)`
-/

namespace A188785.P5188012451518368277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((n : ℤ) * (2 * Int.xor (n : ℤ) (-1)) ^ 3)

end

end A188785.P5188012451518368277

namespace A188785

/-- `-(n*(2*xor(n, -1))^3)` -/
def P5188012451518368277.Spec : Prop :=
  ∀ n, P5188012451518368277.a n = A188785 (n + 1)

end A188785

/-! ## A188785.P18127176239423057927

`and(n*(2*(n+1))^3, -1)`
-/

namespace A188785.P18127176239423057927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n * (2 * (n + 1)) ^ 3 : ℤ) (-1)

end

end A188785.P18127176239423057927

namespace A188785

/-- `and(n*(2*(n+1))^3, -1)` -/
def P18127176239423057927.Spec : Prop :=
  ∀ n, P18127176239423057927.a n = A188785 (n + 1)

end A188785

/-! ## A188785.P18109188347292710899

`∑{#}[1, (n+1)^3*n*7^#]`
-/

namespace A188785.P18109188347292710899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (n + 1) ^ 3 * n * 7 ^ k

end

end A188785.P18109188347292710899

namespace A188785

/-- `∑{#}[1, (n+1)^3*n*7^#]` -/
def P18109188347292710899.Spec : Prop :=
  ∀ n, (P18109188347292710899.a n : ℤ) = A188785 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18109188347292710899.correct : P18109188347292710899.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188785, Nat.add_sub_cancel, A188785.P18109188347292710899.f1, A188785.P18109188347292710899.a, A188785.P6870109204826159088.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A188785

/-! ## A188785.P2151510835642185143

`(4*(n+1))²*∑[a(n-1)+1]` with `a(0)=0`
-/

namespace A188785.P2151510835642185143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (4 * (n + 1)) ^ 2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A188785.P2151510835642185143

namespace A188785

/-- `(4*(n+1))²*∑[a(n-1)+1]` -/
def P2151510835642185143.Spec : Prop :=
  ∀ n, (P2151510835642185143.a n : ℤ) = A188785 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2151510835642185143.correct : P2151510835642185143.Spec := by
  sequence_tactic Tactics.keepers_merged [A188785] [A188785.P2151510835642185143.f1, A188785.P2151510835642185143.a, A188785.P6870109204826159088.a] []

end A188785

/-! ## A188785.P3578192966443451209

`floor(8*n*record[(1-n)²²]/(n+1))`
-/

namespace A188785.P3578192966443451209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 - (n : ℤ)) ^ 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊8 * (((n : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (n + 1 : ℚ))⌋

end

end A188785.P3578192966443451209

namespace A188785

/-- `floor(8*n*record[(1-n)²²]/(n+1))` -/
def P3578192966443451209.Spec : Prop :=
  ∀ n, P3578192966443451209.a n = A188785 (n + 1)

end A188785

/-! ## A188785.P11306475741566300734

`n*Δ[A046092(n)²]/2`
-/

namespace A188785.P11306475741566300734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A188785.P11306475741566300734

namespace A188785

/-- `n*Δ[A046092(n)²]/2` -/
def P11306475741566300734.Spec : Prop :=
  ∀ n, P11306475741566300734.a n = (A188785 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11306475741566300734.correct : P11306475741566300734.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188785] [A188785.P11306475741566300734.f1, A188785.P11306475741566300734.a, A188785.P6870109204826159088.a] [A046092, A046092.P16411658895297056450.a]

end A188785

/-! ## A188785.P17514658897927453912

`∑[2*(A046142(n+1)-1)]`
-/

namespace A188785.P17514658897927453912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A046142 (n + 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188785.P17514658897927453912

namespace A188785

/-- `∑[2*(A046142(n+1)-1)]` -/
def P17514658897927453912.Spec : Prop :=
  ∀ n, P17514658897927453912.a n = A188785 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P17514658897927453912.correct : P17514658897927453912.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A188785, Nat.add_sub_cancel, A188785.P17514658897927453912.f1, A188785.P17514658897927453912.a, A188785.P6870109204826159088.a, A046142, A046142.P862032000347106236.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 64, 112, 16] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A188785

/-! ## A188785.P17057799351847505866

`∑[A005917(2*n+1)-1]`
-/

namespace A188785.P17057799351847505866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005917 (2 * n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188785.P17057799351847505866

namespace A188785

/-- `∑[A005917(2*n+1)-1]` -/
def P17057799351847505866.Spec : Prop :=
  ∀ n, P17057799351847505866.a n = A188785 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17057799351847505866.correct : P17057799351847505866.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188785] [A188785.P17057799351847505866.f1, A188785.P17057799351847505866.a, A188785.P6870109204826159088.a] [A005917, A005917.P593194106963301078.a]

end A188785

/-! ## A188785.P17536107610090208501

`∑[A268201(2*n+1)+2*n]`
-/

namespace A188785.P17536107610090208501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268201 (2 * n + 1) + (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A188785.P17536107610090208501

namespace A188785

/-- `∑[A268201(2*n+1)+2*n]` -/
def P17536107610090208501.Spec : Prop :=
  ∀ n, P17536107610090208501.a n = A188785 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17536107610090208501.correct : P17536107610090208501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A188785] [A188785.P17536107610090208501.f1, A188785.P17536107610090208501.a, A188785.P6870109204826159088.a] [A268201, A268201.P11308216973235781731.a]

end A188785

/-!
# A188786: Number of 3-step self-avoiding walks on an n X n X n X n 4-cube summed over all starting positions.

The programs for A188786, the canonical program `A188786.P9203249761733181454` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188786 has offset 1).

The definition of A188786 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A188786.P9203249761733181454

`ogf((192x+984x^2+136x^3+40x^4-8x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188786

/-- `ogf((192x+984x^2+136x^3+40x^4-8x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P9203249761733181454.Spec : Prop :=
  ∀ n, P9203249761733181454.a n = A188786 (n + 1)

theorem P9203249761733181454.correct : P9203249761733181454.Spec := by
  intro n
  simp only [A188786, Nat.add_sub_cancel]

end A188786

/-! ## A188786.P17277658589583319889

`A188784(∑[n+2]+4)`
-/

namespace A188786.P17277658589583319889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188784 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A188786.P17277658589583319889

namespace A188786

/-- `A188784(∑[n+2]+4)` -/
def P17277658589583319889.Spec : Prop :=
  ∀ n, P17277658589583319889.a n = A188786 (n + 1)

end A188786

/-!
# A188787: Number of 4-step self-avoiding walks on an n X n X n X n 4-cube summed over all starting positions.

The programs for A188787, there is no canonical definition to state claims against.
-/

/-! ## A188787.P13719846248131109214

`A188784(∑[n+3]+6-log2(1/2))`
-/

namespace A188787.P13719846248131109214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188784 (SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j + 6 : ℕ) : ℝ) - Real.logb 2 ((1 : ℚ) / 2 : ℝ))).toNat

end

end A188787.P13719846248131109214

/-!
# A188788: Number of 5-step self-avoiding walks on an n X n X n X n 4-cube summed over all starting positions.

The programs for A188788, there is no canonical definition to state claims against.
-/

/-! ## A188788.P10180179766532856945

`A188784(∑[n+4]+11)`
-/

namespace A188788.P10180179766532856945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188784 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A188788.P10180179766532856945

/-!
# A188793: Start with 1 and 5, then repeatedly adjoin the smallest number that is greater than the last term and not equal to the sum of a subset of the existing terms.

The programs for A188793, the canonical program `A188793.P12829911171154948300` is in `Seq.B000.C032`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A188793 has offset 1).

The definition of A188793 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A188793.P12829911171154948300

`ogf((1+6x+9x^2-2x^3-16x^4-8x^5)/(1+x-3x^2-3x^3))`

The canonical program, it is in `Seq.B000.C032`.
-/

namespace A188793

/-- `ogf((1+6x+9x^2-2x^3-16x^4-8x^5)/(1+x-3x^2-3x^3))` -/
def P12829911171154948300.Spec : Prop :=
  ∀ n, P12829911171154948300.a n = A188793 (n + 1)

theorem P12829911171154948300.correct : P12829911171154948300.Spec := by
  intro n
  simp only [A188793, Nat.add_sub_cancel]

end A188793

/-!
# A188794: a(n) is the smallest integer k >= 2 such that the number of divisors d>1 of n-k with k|(n-d) equals A188550(n).

The programs for A188794, there is no canonical definition to state claims against.
-/

/-! ## A188794.P2606057419411462454

`p?[A319689(A091242(n+1)²)]`
-/

namespace A188794.P2606057419411462454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319689 (A091242 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A188794.P2606057419411462454

/-! ## A188794.P15158054599751186984

`p?[A237451(n+1)-A145326(n+1)]`
-/

namespace A188794.P15158054599751186984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237451 (n + 1) - A145326 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A188794.P15158054599751186984

/-! ## A188794.P17820693539904135664

`A244445(A208575(n)!)`
-/

namespace A188794.P17820693539904135664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244445 (Nat.factorial (A208575 n).toNat)

end

end A188794.P17820693539904135664

/-! ## A188794.P5903956574359505015

`A248596(5^A208575(n))`
-/

namespace A188794.P5903956574359505015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248596 (SequenceMachineLib.roundAway ((5 : ℚ) ^ (A208575 n : ℤ))).toNat

end

end A188794.P5903956574359505015

/-!
# A188795: a(n) counts all integers k in [2,floor(sqrt(n))] such that the number of divisors d>1 of n-k with k|(n-d) equals A188550(n).

The programs for A188795, there is no canonical definition to state claims against.
-/

/-! ## A188795.P15185281699421347389

`A071625(A270890(n+5)+A199343(n)²)`
-/

namespace A188795.P15185281699421347389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071625 (A270890 (n + 5) + A199343 n ^ 2).toNat

end

end A188795.P15185281699421347389

/-! ## A188795.P12469859774892655971

`A353849(A133084(2*(n+1))+A010815(2*n))`
-/

namespace A188795.P12469859774892655971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353849 (A133084 (2 * (n + 1)) + A010815 (2 * n)).toNat

end

end A188795.P12469859774892655971

/-! ## A188795.P13812678232317717562

`A000120(∏{e}[A020639(3*n+2)+A326020(n), #+1])`
-/

namespace A188795.P13812678232317717562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (3 * n + 2) + A326020 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1))

end

end A188795.P13812678232317717562

/-!
# A188798: Expansion of Weierstrass sigma function where g2 = 0, g3 = 1/2.

The programs for A188798, there is no canonical definition to state claims against.
-/

/-! ## A188798.P14404018982851617022

`A188797(∑[n]+n)`
-/

namespace A188798.P14404018982851617022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188797 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A188798.P14404018982851617022

/-!
# A188799: Row 1 of array in A188797.

The programs for A188799, there is no canonical definition to state claims against.
-/

/-! ## A188799.P5278298378007395317

`A188798(n+1)/3`
-/

namespace A188799.P5278298378007395317
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188798 (n + 1) : ℚ) / 3

end

end A188799.P5278298378007395317

/-! ## A188799.P396770299460129875

`Δ[∑[A188798(n)]/3]`
-/

namespace A188799.P396770299460129875
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188798 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A188799.P396770299460129875

/-! ## A188799.P1476643670574939204

`A188797(∑[n+2]-1)`
-/

namespace A188799.P1476643670574939204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188797 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A188799.P1476643670574939204

/-! ## A188799.P6391300642699973264

`A188797(∑[n+2])/3`
-/

namespace A188799.P6391300642699973264
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188797 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 3

end

end A188799.P6391300642699973264

