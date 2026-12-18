import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C016
import Seq.B000.C029
import Seq.B001.C000
import Seq.B002.C000
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A021400: Decimal expansion of 1/396.

The programs for A021400, the canonical program `A021400.P901710156926617086` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021400 has offset 0).

The definition of A021400 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021400.anchor (n : ℕ) : A021400 n = ((10 ^ (n + 1) / 396 % 10 : ℕ) : ℤ)` in `Proof.A021.A021400`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021400.P12905147863370315367

`ogf((2x^2+5x^3)/(1-x^2))`
-/

namespace A021400.P12905147863370315367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 5] [1, 0, -1] n

end

end A021400.P12905147863370315367

namespace A021400

/-- `ogf((2x^2+5x^3)/(1-x^2))` -/
def P12905147863370315367.Spec : Prop :=
  ∀ n, P12905147863370315367.a n = A021400 n

/-- Found by the tactic `generating_function`. -/
theorem P12905147863370315367.correct : P12905147863370315367.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021400, Nat.add_sub_cancel, A021400.P12905147863370315367.a, A021400.P901710156926617086.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021400

/-! ## A021400.P901710156926617086

`a(n-2)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021400

/-- `a(n-2)` -/
def P901710156926617086.Spec : Prop :=
  ∀ n, (P901710156926617086.a n : ℤ) = A021400 n

theorem P901710156926617086.correct : P901710156926617086.Spec := by
  intro n
  simp only [A021400]

end A021400

/-!
# A021403: Decimal expansion of 1/399.

The programs for A021403, the canonical program `A021403.P11807217327430040666` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021403 has offset 0).

The definition of A021403 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021403.anchor (n : ℕ) : A021403 n = ((10 ^ (n + 1) / 399 % 10 : ℕ) : ℤ)` in `Proof.A021.A021403`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021403.P12696589723956536810

`ogf((2x^2+3x^3-5x^4+6x^5-4x^6+4x^7-x^8+x^9)/(1-x+x^9-x^10))`
-/

namespace A021403.P12696589723956536810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 3, -5, 6, -4, 4, -1, 1] [1, -1, 0, 0, 0, 0, 0, 0, 0, 1, -1] n

end

end A021403.P12696589723956536810

namespace A021403

/-- `ogf((2x^2+3x^3-5x^4+6x^5-4x^6+4x^7-x^8+x^9)/(1-x+x^9-x^10))` -/
def P12696589723956536810.Spec : Prop :=
  ∀ n, P12696589723956536810.a n = A021403 n

/-- Found by the tactic `generating_function`. -/
theorem P12696589723956536810.correct : P12696589723956536810.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021403, Nat.add_sub_cancel, A021403.P12696589723956536810.a, A021403.P11807217327430040666.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021403

/-! ## A021403.P11807217327430040666

`a(n-1)-a(n-9)+a(n-10)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=5, a(4)=0, a(5)=6, a(6)=2, a(7)=6, a(8)=5, a(9)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021403

/-- `a(n-1)-a(n-9)+a(n-10)` -/
def P11807217327430040666.Spec : Prop :=
  ∀ n, P11807217327430040666.a n = A021403 n

theorem P11807217327430040666.correct : P11807217327430040666.Spec := by
  intro n
  simp only [A021403]

end A021403

/-!
# A021404: Expansion of 1/((1-x)*(1-3x)*(1-4x)*(1-12x)).

The programs for A021404, the canonical program `A021404.P3032887642216013212` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021404 has offset 0).

The definition of A021404 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+115x^2-240x^3+144x^4))` (program `A021404.P3032887642216013212`, by `A021404.P3032887642216013212.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021404.P3032887642216013212

`ogf(1/(1-20x+115x^2-240x^3+144x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021404

/-- `ogf(1/(1-20x+115x^2-240x^3+144x^4))` -/
def P3032887642216013212.Spec : Prop :=
  ∀ n, P3032887642216013212.a n = A021404 n

theorem P3032887642216013212.correct : P3032887642216013212.Spec := by
  intro n
  simp only [A021404]

end A021404

/-! ## A021404.P10921507713033116698

`(144*12^n-176*4^n+99*3^n-1)/66`
-/

namespace A021404.P10921507713033116698
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((144 * 12 ^ n : ℤ) - (176 * 4 ^ n : ℤ) + (99 * 3 ^ n : ℤ) - 1 : ℚ) / 66

end

end A021404.P10921507713033116698

namespace A021404

/-- `(144*12^n-176*4^n+99*3^n-1)/66` -/
def P10921507713033116698.Spec : Prop :=
  ∀ n, P10921507713033116698.a n = (A021404 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10921507713033116698.correct : P10921507713033116698.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021404, Nat.add_sub_cancel, A021404.P10921507713033116698.a, A021404.P3032887642216013212.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021404

/-! ## A021404.P15208072852988860696

`∑[A017161(n)]`
-/

namespace A021404.P15208072852988860696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017161 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021404.P15208072852988860696

namespace A021404

/-- `∑[A017161(n)]` -/
def P15208072852988860696.Spec : Prop :=
  ∀ n, P15208072852988860696.a n = A021404 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15208072852988860696.correct : P15208072852988860696.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021404, Nat.add_sub_cancel, A021404.P15208072852988860696.f1, A021404.P15208072852988860696.a, A021404.P3032887642216013212.a, A017161, A017161.P2125447771219900463.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 115, -240, 144] [1] [1, -20, 115, -240, 144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 96, -144] [1] [1, -19, 96, -144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021404

/-! ## A021404.P4510981696951204670

`A016217(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021404.P4510981696951204670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016217 n + 4 * a (n - 1)

end

end A021404.P4510981696951204670

namespace A021404

/-- `A016217(n)+4*a(n-1)` -/
def P4510981696951204670.Spec : Prop :=
  ∀ n, P4510981696951204670.a n = A021404 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4510981696951204670.correct : P4510981696951204670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021404] [A021404.P4510981696951204670.a, A021404.P3032887642216013212.a] [A016217, A016217.P16398442337173217841.a]

end A021404

/-! ## A021404.P3700670372902823912

`∑[A016147(n)]+4*a(n-1)` with `a(0)=1`
-/

namespace A021404.P3700670372902823912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016147 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4 * a (n - 1)

end

end A021404.P3700670372902823912

namespace A021404

/-- `∑[A016147(n)]+4*a(n-1)` -/
def P3700670372902823912.Spec : Prop :=
  ∀ n, P3700670372902823912.a n = A021404 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3700670372902823912.correct : P3700670372902823912.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021404] [A021404.P3700670372902823912.f1, A021404.P3700670372902823912.a, A021404.P3032887642216013212.a] [A016147, A016147.P10969337429018647893.a]

end A021404

/-! ## A021404.P11236970032689717985

`2*A021104(n)-A021064(n)`
-/

namespace A021404.P11236970032689717985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021104 n - A021064 n

end

end A021404.P11236970032689717985

namespace A021404

/-- `2*A021104(n)-A021064(n)` -/
def P11236970032689717985.Spec : Prop :=
  ∀ n, P11236970032689717985.a n = A021404 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11236970032689717985.correct : P11236970032689717985.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021404, Nat.add_sub_cancel, A021404.P11236970032689717985.a, A021404.P3032887642216013212.a, A021064, A021064.P6258380572035032374.a, A021104, A021104.P2080204169722371946.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 115, -240, 144] [1, -18, 83, -138, 72] [1, -38, 558, -4108, 16841, -39822, 53352, -37152, 10368] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 98, -176, 96] [1, -19, 99, -189, 108] [1, -38, 558, -4108, 16841, -39822, 53352, -37152, 10368] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 83, -138, 72] [1, -20, 115, -240, 144] [1, -38, 558, -4108, 16841, -39822, 53352, -37152, 10368] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021404

/-! ## A021404.P7276593861435455078

`2*A021484(n)-A021794(n)`
-/

namespace A021404.P7276593861435455078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021484 n - A021794 n

end

end A021404.P7276593861435455078

namespace A021404

/-- `2*A021484(n)-A021794(n)` -/
def P7276593861435455078.Spec : Prop :=
  ∀ n, P7276593861435455078.a n = A021404 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7276593861435455078.correct : P7276593861435455078.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021404, Nat.add_sub_cancel, A021404.P7276593861435455078.a, A021404.P3032887642216013212.a, A021484, A021484.P16377536325579660163.a, A021794, A021794.P8477416988508594353.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 115, -240, 144] [1, -21, 131, -291, 180] [1, -41, 666, -5566, 26249, -71529, 109404, -85104, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 149, -368, 240] [1, -19, 99, -189, 108] [1, -41, 666, -5566, 26249, -71529, 109404, -85104, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 131, -291, 180] [1, -20, 115, -240, 144] [1, -41, 666, -5566, 26249, -71529, 109404, -85104, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021404

/-! ## A021404.P17175753942032918451

`A017161(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A021404.P17175753942032918451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017161 n + a (A023443 n).toNat

end

end A021404.P17175753942032918451

namespace A021404

/-- `A017161(n)+a(A023443(n))` -/
def P17175753942032918451.Spec : Prop :=
  ∀ n, P17175753942032918451.a n = A021404 n

end A021404

/-! ## A021404.P5350545377904671775

`∑[A000244(n)*A004171(n)-A085350(n)]`
-/

namespace A021404.P5350545377904671775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n * A004171 n - A085350 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021404.P5350545377904671775

namespace A021404

/-- `∑[A000244(n)*A004171(n)-A085350(n)]` -/
def P5350545377904671775.Spec : Prop :=
  ∀ n, P5350545377904671775.a n = A021404 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5350545377904671775.correct : P5350545377904671775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021404] [A021404.P5350545377904671775.f1, A021404.P5350545377904671775.a, A021404.P3032887642216013212.a] [A000244, A000244.P17162167222172810417.a, A004171, A004171.P4825528214568774058.a, A085350, A085350.P14273173048243709078.a]

end A021404

/-! ## A021404.P10714442785233938183

`A016227(n+1)-A016217(n+1)`
-/

namespace A021404.P10714442785233938183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016227 (n + 1) - A016217 (n + 1)

end

end A021404.P10714442785233938183

namespace A021404

/-- `A016227(n+1)-A016217(n+1)` -/
def P10714442785233938183.Spec : Prop :=
  ∀ n, P10714442785233938183.a n = A021404 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10714442785233938183.correct : P10714442785233938183.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021404, Nat.add_sub_cancel, A021404.P10714442785233938183.a, A021404.P3032887642216013212.a, A016217, A016217.P16398442337173217841.a, A016227, A016227.P677849717498520082.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 115, -240, 144] [1] [1, -20, 115, -240, 144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -17, 64, -48] [1, -3] [1, -20, 115, -240, 144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -16, 51, -36] [1, -4] [1, -20, 115, -240, 144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021404

/-!
# A021408: Decimal expansion of 1/404.

The programs for A021408, the canonical program `A021408.P10141694295047754286` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021408 has offset 0).

The definition of A021408 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021408.anchor (n : ℕ) : A021408 n = ((10 ^ (n + 1) / 404 % 10 : ℕ) : ℤ)` in `Proof.A021.A021408`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021408.P15751651154354890795

`ogf((2x^2+2x^3+5x^4)/(1-x+x^2-x^3))`
-/

namespace A021408.P15751651154354890795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 2, 5] [1, -1, 1, -1] n

end

end A021408.P15751651154354890795

namespace A021408

/-- `ogf((2x^2+2x^3+5x^4)/(1-x+x^2-x^3))` -/
def P15751651154354890795.Spec : Prop :=
  ∀ n, P15751651154354890795.a n = A021408 n

/-- Found by the tactic `generating_function`. -/
theorem P15751651154354890795.correct : P15751651154354890795.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021408, Nat.add_sub_cancel, A021408.P15751651154354890795.a, A021408.P10141694295047754286.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021408

/-! ## A021408.P10141694295047754286

`a(n-4)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=4, a(4)=7, a(5)=5, a(6)=2, a(7)=4`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021408

/-- `a(n-4)` -/
def P10141694295047754286.Spec : Prop :=
  ∀ n, (P10141694295047754286.a n : ℤ) = A021408 n

theorem P10141694295047754286.correct : P10141694295047754286.Spec := by
  intro n
  simp only [A021408]

end A021408

/-!
# A021409: Decimal expansion of 1/405.

The programs for A021409, the canonical program `A021409.P17093460775978934110` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021409 has offset 0).

The definition of A021409 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3281 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A021409.P17093460775978934110

`A289207(A007095(2*n))%10`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A021409

/-- `A289207(A007095(2*n))%10` -/
def P17093460775978934110.Spec : Prop :=
  ∀ n, P17093460775978934110.a n = A021409 n

theorem P17093460775978934110.correct : P17093460775978934110.Spec := by
  intro n
  simp only [A021409]

end A021409

/-!
# A021411: Decimal expansion of 1/407.

The programs for A021411, the canonical program `A021411.P8544129409873969328` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021411 has offset 0).

The definition of A021411 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A021411.P8544129409873969328

`round(atan(n%6)^6)`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021411

/-- `round(atan(n%6)^6)` -/
def P8544129409873969328.Spec : Prop :=
  ∀ n, P8544129409873969328.a n = A021411 n

theorem P8544129409873969328.correct : P8544129409873969328.Spec := by
  intro n
  simp only [A021411]

end A021411

/-!
# A021414: Expansion of 1/((1-x)(1-3x)(1-5x)(1-6x)).

The programs for A021414, the canonical program `A021414.P12530873902836268994` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021414 has offset 0).

The definition of A021414 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+77x^2-153x^3+90x^4))` (program `A021414.P12530873902836268994`, by `A021414.P12530873902836268994.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021414.P12530873902836268994

`ogf(1/(1-15x+77x^2-153x^3+90x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021414

/-- `ogf(1/(1-15x+77x^2-153x^3+90x^4))` -/
def P12530873902836268994.Spec : Prop :=
  ∀ n, P12530873902836268994.a n = A021414 n

theorem P12530873902836268994.correct : P12530873902836268994.Spec := by
  intro n
  simp only [A021414]

end A021414

/-! ## A021414.P9257354443817733627

`(8*6^(n+3)-15*5^(n+3)+10*3^(n+3)-3)/120`
-/

namespace A021414.P9257354443817733627
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 * 6 ^ (n + 3) : ℤ) - (15 * 5 ^ (n + 3) : ℤ) + (10 * 3 ^ (n + 3) : ℤ) - 3 : ℚ) / 120

end

end A021414.P9257354443817733627

namespace A021414

/-- `(8*6^(n+3)-15*5^(n+3)+10*3^(n+3)-3)/120` -/
def P9257354443817733627.Spec : Prop :=
  ∀ n, P9257354443817733627.a n = (A021414 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9257354443817733627.correct : P9257354443817733627.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021414, Nat.add_sub_cancel, A021414.P9257354443817733627.a, A021414.P12530873902836268994.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021414

/-! ## A021414.P15590115603884455487

`∑[A017269(n)]`
-/

namespace A021414.P15590115603884455487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017269 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021414.P15590115603884455487

namespace A021414

/-- `∑[A017269(n)]` -/
def P15590115603884455487.Spec : Prop :=
  ∀ n, P15590115603884455487.a n = A021414 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15590115603884455487.correct : P15590115603884455487.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021414, Nat.add_sub_cancel, A021414.P15590115603884455487.f1, A021414.P15590115603884455487.a, A021414.P12530873902836268994.a, A017269, A017269.P6427660025962019252.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 77, -153, 90] [1] [1, -15, 77, -153, 90] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 63, -90] [1] [1, -14, 63, -90] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021414

/-! ## A021414.P12250435832129872898

`A016209(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A021414.P12250435832129872898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016209 n + 6 * a (n - 1)

end

end A021414.P12250435832129872898

namespace A021414

/-- `A016209(n)+6*a(n-1)` -/
def P12250435832129872898.Spec : Prop :=
  ∀ n, P12250435832129872898.a n = A021414 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12250435832129872898.correct : P12250435832129872898.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021414] [A021414.P12250435832129872898.a, A021414.P12530873902836268994.a] [A016209, A016209.P3978607685772921139.a]

end A021414

/-! ## A021414.P14911794541450167379

`2*A016228(n)-A016209(n)`
-/

namespace A021414.P14911794541450167379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016228 n - A016209 n

end

end A021414.P14911794541450167379

namespace A021414

/-- `2*A016228(n)-A016209(n)` -/
def P14911794541450167379.Spec : Prop :=
  ∀ n, P14911794541450167379.a n = A021414 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14911794541450167379.correct : P14911794541450167379.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021414, Nat.add_sub_cancel, A021414.P14911794541450167379.a, A021414.P12530873902836268994.a, A016209, A016209.P3978607685772921139.a, A016228, A016228.P16867048909392698774.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 77, -153, 90] [1] [1, -15, 77, -153, 90] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -12, 41, -30] [1, -3] [1, -15, 77, -153, 90] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -9, 23, -15] [1, -6] [1, -15, 77, -153, 90] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021414

/-! ## A021414.P7837801047162902966

`2*A021354(n)-A021344(n)`
-/

namespace A021414.P7837801047162902966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021354 n - A021344 n

end

end A021414.P7837801047162902966

namespace A021414

/-- `2*A021354(n)-A021344(n)` -/
def P7837801047162902966.Spec : Prop :=
  ∀ n, P7837801047162902966.a n = A021414 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7837801047162902966.correct : P7837801047162902966.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021414, Nat.add_sub_cancel, A021414.P7837801047162902966.a, A021414.P12530873902836268994.a, A021344, A021344.P500651923286587914.a, A021354, A021354.P14866241064526450960.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 77, -153, 90] [1, -13, 59, -107, 60] [1, -28, 331, -2146, 8287, -19336, 26301, -18810, 5400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 67, -126, 72] [1, -14, 68, -130, 75] [1, -28, 331, -2146, 8287, -19336, 26301, -18810, 5400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 59, -107, 60] [1, -15, 77, -153, 90] [1, -28, 331, -2146, 8287, -19336, 26301, -18810, 5400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021414

/-! ## A021414.P5522997251001691153

`∑[2*A016765(n)-A016753(n)]`
-/

namespace A021414.P5522997251001691153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016765 n - A016753 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021414.P5522997251001691153

namespace A021414

/-- `∑[2*A016765(n)-A016753(n)]` -/
def P5522997251001691153.Spec : Prop :=
  ∀ n, P5522997251001691153.a n = A021414 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5522997251001691153.correct : P5522997251001691153.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021414, Nat.add_sub_cancel, A021414.P5522997251001691153.f1, A021414.P5522997251001691153.a, A021414.P12530873902836268994.a, A016753, A016753.P4778269406227184547.a, A016765, A016765.P12707879281516995447.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -15, 77, -153, 90] [1, -12, 47, -60] [1, -27, 304, -1842, 6445, -12891, 13410, -5400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -13, 54, -72] [1, -13, 55, -75] [1, -26, 278, -1564, 4881, -8010, 5400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -12, 47, -60] [1, -14, 63, -90] [1, -26, 278, -1564, 4881, -8010, 5400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021414

/-! ## A021414.P6137590720214565392

`A016211(n+1)-A016209(n+1)`
-/

namespace A021414.P6137590720214565392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016211 (n + 1) - A016209 (n + 1)

end

end A021414.P6137590720214565392

namespace A021414

/-- `A016211(n+1)-A016209(n+1)` -/
def P6137590720214565392.Spec : Prop :=
  ∀ n, P6137590720214565392.a n = A021414 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6137590720214565392.correct : P6137590720214565392.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021414, Nat.add_sub_cancel, A021414.P6137590720214565392.a, A021414.P12530873902836268994.a, A016209, A016209.P3978607685772921139.a, A016211, A016211.P5068018464670714855.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 77, -153, 90] [1] [1, -15, 77, -153, 90] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 27, -18] [1, -5] [1, -15, 77, -153, 90] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -9, 23, -15] [1, -6] [1, -15, 77, -153, 90] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021414

/-! ## A021414.P8221360482968252259

`2*A021424(n)-A021494(n)`
-/

namespace A021414.P8221360482968252259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021424 n - A021494 n

end

end A021414.P8221360482968252259

namespace A021414

/-- `2*A021424(n)-A021494(n)` -/
def P8221360482968252259.Spec : Prop :=
  ∀ n, P8221360482968252259.a n = A021414 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8221360482968252259.correct : P8221360482968252259.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021414, Nat.add_sub_cancel, A021414.P8221360482968252259.a, A021414.P12530873902836268994.a, A021424, A021424.P102650957123181650.a, A021494, A021494.P11943266353281723206.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 77, -153, 90] [1, -16, 86, -176, 105] [1, -31, 403, -2851, 11905, -29725, 42753, -31905, 9450] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 97, -207, 126] [1, -14, 68, -130, 75] [1, -31, 403, -2851, 11905, -29725, 42753, -31905, 9450] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -15, 77, -153, 90] [1, -31, 403, -2851, 11905, -29725, 42753, -31905, 9450] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021414

/-! ## A021414.P5107767961299975621

`2*A021504(n)-A028055(n)`
-/

namespace A021414.P5107767961299975621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021504 n - A028055 n

end

end A021414.P5107767961299975621

namespace A021414

/-- `2*A021504(n)-A028055(n)` -/
def P5107767961299975621.Spec : Prop :=
  ∀ n, P5107767961299975621.a n = A021414 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5107767961299975621.correct : P5107767961299975621.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021414, Nat.add_sub_cancel, A021414.P5107767961299975621.a, A021414.P12530873902836268994.a, A021504, A021504.P15521397290571296023.a, A028055, A028055.P10607433164331704682.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 77, -153, 90] [1, -19, 117, -261, 162] [1, -34, 479, -3632, 16083, -42138, 62937, -48276, 14580] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 189, -657, 810] [1, -11, 37, -45, 18] [1, -34, 479, -3632, 16083, -42138, 62937, -48276, 14580] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 117, -261, 162] [1, -15, 77, -153, 90] [1, -34, 479, -3632, 16083, -42138, 62937, -48276, 14580] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021414

/-!
# A021420: Decimal expansion of 1/416.

The programs for A021420, the canonical program `A021420.P17602692373178697445` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021420 has offset 0).

The definition of A021420 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021420.anchor (n : ℕ) : A021420 n = ((10 ^ (n + 1) / 416 % 10 : ℕ) : ℤ)` in `Proof.A021.A021420`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021420.P17995812346544102566

`ogf((2x^2+2x^3-4x^4+5x^5+7x^6-8x^7+5x^8)/(1-x+x^3-x^4))`
-/

namespace A021420.P17995812346544102566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 2, -4, 5, 7, -8, 5] [1, -1, 0, 1, -1] n

end

end A021420.P17995812346544102566

namespace A021420

/-- `ogf((2x^2+2x^3-4x^4+5x^5+7x^6-8x^7+5x^8)/(1-x+x^3-x^4))` -/
def P17995812346544102566.Spec : Prop :=
  ∀ n, P17995812346544102566.a n = A021420 n

/-- Found by the tactic `generating_function`. -/
theorem P17995812346544102566.correct : P17995812346544102566.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021420, Nat.add_sub_cancel, A021420.P17995812346544102566.a, A021420.P17602692373178697445.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021420

/-! ## A021420.P17602692373178697445

`a(n-1)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=4, a(4)=0, a(5)=3, a(6)=8, a(7)=4, a(8)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021420

/-- `a(n-1)-a(n-3)+a(n-4)` -/
def P17602692373178697445.Spec : Prop :=
  ∀ n, P17602692373178697445.a n = A021420 n

theorem P17602692373178697445.correct : P17602692373178697445.Spec := by
  intro n
  simp only [A021420]

end A021420

/-!
# A021422: Decimal expansion of 1/418.

The programs for A021422, the canonical program `A021422.P7087559960154348246` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021422 has offset 0).

The definition of A021422 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021422.anchor (n : ℕ) : A021422 n = ((10 ^ (n + 1) / 418 % 10 : ℕ) : ℤ)` in `Proof.A021.A021422`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021422.P7087559960154348246

`ogf((2x^2+x^3+6x^4-7x^5+x^6+x^7+5x^10)/(1-x+x^9-x^10))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021422

/-- `ogf((2x^2+x^3+6x^4-7x^5+x^6+x^7+5x^10)/(1-x+x^9-x^10))` -/
def P7087559960154348246.Spec : Prop :=
  ∀ n, P7087559960154348246.a n = A021422 n

theorem P7087559960154348246.correct : P7087559960154348246.Spec := by
  intro n
  simp only [A021422]

end A021422

/-!
# A021424: Expansion of 1/((1-x)(1-3x)(1-5x)(1-7x)).

The programs for A021424, the canonical program `A021424.P102650957123181650` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021424 has offset 0).

The definition of A021424 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+86x^2-176x^3+105x^4))` (program `A021424.P102650957123181650`, by `A021424.P102650957123181650.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021424.P102650957123181650

`ogf(1/(1-16x+86x^2-176x^3+105x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021424

/-- `ogf(1/(1-16x+86x^2-176x^3+105x^4))` -/
def P102650957123181650.Spec : Prop :=
  ∀ n, P102650957123181650.a n = A021424 n

theorem P102650957123181650.correct : P102650957123181650.Spec := by
  intro n
  simp only [A021424]

end A021424

/-! ## A021424.P8549120849405029087

`∑[A017389(n)]`
-/

namespace A021424.P8549120849405029087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017389 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021424.P8549120849405029087

namespace A021424

/-- `∑[A017389(n)]` -/
def P8549120849405029087.Spec : Prop :=
  ∀ n, P8549120849405029087.a n = A021424 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8549120849405029087.correct : P8549120849405029087.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021424, Nat.add_sub_cancel, A021424.P8549120849405029087.f1, A021424.P8549120849405029087.a, A021424.P102650957123181650.a, A017389, A017389.P5637587815750051355.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 86, -176, 105] [1] [1, -16, 86, -176, 105] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 71, -105] [1] [1, -15, 71, -105] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021424

/-! ## A021424.P1211544684564913192

`A016230(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021424.P1211544684564913192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016230 n + 3 * a (n - 1)

end

end A021424.P1211544684564913192

namespace A021424

/-- `A016230(n)+3*a(n-1)` -/
def P1211544684564913192.Spec : Prop :=
  ∀ n, P1211544684564913192.a n = A021424 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1211544684564913192.correct : P1211544684564913192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021424] [A021424.P1211544684564913192.a, A021424.P102650957123181650.a] [A016230, A016230.P10172196558896794715.a]

end A021424

/-! ## A021424.P6440080055016159886

`A016209(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A021424.P6440080055016159886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016209 n + 7 * a (n - 1)

end

end A021424.P6440080055016159886

namespace A021424

/-- `A016209(n)+7*a(n-1)` -/
def P6440080055016159886.Spec : Prop :=
  ∀ n, P6440080055016159886.a n = A021424 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6440080055016159886.correct : P6440080055016159886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021424] [A021424.P6440080055016159886.a, A021424.P102650957123181650.a] [A016209, A016209.P3978607685772921139.a]

end A021424

/-! ## A021424.P13105656854173272435

`∑[A016138(n)+5*a(n-1)]` with `a(0)=1`
-/

namespace A021424.P13105656854173272435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A016138 n + 5 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021424.P13105656854173272435

namespace A021424

/-- `∑[A016138(n)+5*a(n-1)]` -/
def P13105656854173272435.Spec : Prop :=
  ∀ n, P13105656854173272435.a n = A021424 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13105656854173272435.correct : P13105656854173272435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021424] [A021424.P13105656854173272435.f1, A021424.P13105656854173272435.a, A021424.P102650957123181650.a] [A016138, A016138.P16394303589190341108.a]

end A021424

/-! ## A021424.P3298517392736311373

`(A025931(n)+A021124(n))/2`
-/

namespace A021424.P3298517392736311373
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025931 n + A021124 n : ℚ) / 2

end

end A021424.P3298517392736311373

namespace A021424

/-- `(A025931(n)+A021124(n))/2` -/
def P3298517392736311373.Spec : Prop :=
  ∀ n, P3298517392736311373.a n = (A021424 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3298517392736311373.correct : P3298517392736311373.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021424, Nat.add_sub_cancel, A021424.P3298517392736311373.a, A021424.P102650957123181650.a, A021124, A021124.P13976478902979080514.a, A025931, A025931.P6192433816313007881.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -15, 73, -129, 70] [1, -31, 399, -2763, 11157, -26637, 36389, -25865, 7350] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 101, -247, 210] [1, -14, 60, -82, 35] [1, -31, 399, -2763, 11157, -26637, 36389, -25865, 7350] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 73, -129, 70] [1, -16, 86, -176, 105] [1, -31, 399, -2763, 11157, -26637, 36389, -25865, 7350] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021424

/-! ## A021424.P664514321413488046

`2*A021454(n)-A021594(n)`
-/

namespace A021424.P664514321413488046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021454 n - A021594 n

end

end A021424.P664514321413488046

namespace A021424

/-- `2*A021454(n)-A021594(n)` -/
def P664514321413488046.Spec : Prop :=
  ∀ n, P664514321413488046.a n = A021424 n

/-- Found by the tactic `common_recurrence`. -/
theorem P664514321413488046.correct : P664514321413488046.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021424, Nat.add_sub_cancel, A021424.P664514321413488046.a, A021424.P102650957123181650.a, A021454, A021454.P13458891443214044424.a, A021594, A021594.P12796524301981661009.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -18, 104, -222, 135] [1, -34, 478, -3610, 15904, -41446, 61602, -47070, 14175] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 130, -300, 189] [1, -14, 68, -130, 75] [1, -34, 478, -3610, 15904, -41446, 61602, -47070, 14175] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 104, -222, 135] [1, -16, 86, -176, 105] [1, -34, 478, -3610, 15904, -41446, 61602, -47070, 14175] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021424

/-! ## A021424.P16032803064168811139

`A039755(A167614(n+2))`
-/

namespace A021424.P16032803064168811139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039755 (A167614 (n + 2)).toNat

end

end A021424.P16032803064168811139

namespace A021424

/-- `A039755(A167614(n+2))` -/
def P16032803064168811139.Spec : Prop :=
  ∀ n, P16032803064168811139.a n = A021424 n

end A021424

/-!
# A021429: Decimal expansion of 1/425.

The programs for A021429, the canonical program `A021429.P8895449560345122059` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021429 has offset 0).

The definition of A021429 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9998 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A021429.P8895449560345122059

`A007450(n+2)%round(1/acot(n²))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A021429

/-- `A007450(n+2)%round(1/acot(n²))` -/
def P8895449560345122059.Spec : Prop :=
  ∀ n, P8895449560345122059.a n = A021429 n

theorem P8895449560345122059.correct : P8895449560345122059.Spec := by
  intro n
  simp only [A021429]

end A021429

/-!
# A021433: Decimal expansion of 1/429.

The programs for A021433, the canonical program `A021433.P7665663993037603839` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021433 has offset 0).

The definition of A021433 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021433.anchor (n : ℕ) : A021433 n = ((10 ^ (n + 1) / 429 % 10 : ℕ) : ℤ)` in `Proof.A021.A021433`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021433.P7665663993037603839

`3-a(n-3)` with `a(0)=0, a(1)=0, a(2)=2`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021433

/-- `3-a(n-3)` -/
def P7665663993037603839.Spec : Prop :=
  ∀ n, P7665663993037603839.a n = A021433 n

theorem P7665663993037603839.correct : P7665663993037603839.Spec := by
  intro n
  simp only [A021433]

end A021433

/-!
# A021434: Expansion of 1/((1-x)(1-3x)(1-5x)(1-8x)).

The programs for A021434, the canonical program `A021434.P4015057971242735832` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021434 has offset 0).

The definition of A021434 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+95x^2-199x^3+120x^4))` (program `A021434.P4015057971242735832`, by `A021434.P4015057971242735832.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021434.P4015057971242735832

`ogf(1/(1-17x+95x^2-199x^3+120x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021434

/-- `ogf(1/(1-17x+95x^2-199x^3+120x^4))` -/
def P4015057971242735832.Spec : Prop :=
  ∀ n, P4015057971242735832.a n = A021434 n

theorem P4015057971242735832.correct : P4015057971242735832.Spec := by
  intro n
  simp only [A021434]

end A021434

/-! ## A021434.P9916888968984811589

`(8^(n+4)-7*5^(n+4)+14*3^(n+4)-15)/840`
-/

namespace A021434.P9916888968984811589
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 ^ (n + 4) : ℤ) - (7 * 5 ^ (n + 4) : ℤ) + (14 * 3 ^ (n + 4) : ℤ) - 15 : ℚ) / 840

end

end A021434.P9916888968984811589

namespace A021434

/-- `(8^(n+4)-7*5^(n+4)+14*3^(n+4)-15)/840` -/
def P9916888968984811589.Spec : Prop :=
  ∀ n, P9916888968984811589.a n = (A021434 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9916888968984811589.correct : P9916888968984811589.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021434, Nat.add_sub_cancel, A021434.P9916888968984811589.a, A021434.P4015057971242735832.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021434

/-! ## A021434.P5266220349421346410

`∑[A017521(n)]`
-/

namespace A021434.P5266220349421346410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017521 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021434.P5266220349421346410

namespace A021434

/-- `∑[A017521(n)]` -/
def P5266220349421346410.Spec : Prop :=
  ∀ n, P5266220349421346410.a n = A021434 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5266220349421346410.correct : P5266220349421346410.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021434, Nat.add_sub_cancel, A021434.P5266220349421346410.f1, A021434.P5266220349421346410.a, A021434.P4015057971242735832.a, A017521, A017521.P10679545054611461736.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 95, -199, 120] [1] [1, -17, 95, -199, 120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 79, -120] [1] [1, -16, 79, -120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021434

/-! ## A021434.P16087552233674810778

`A016214(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A021434.P16087552233674810778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016214 n + 5 * a (n - 1)

end

end A021434.P16087552233674810778

namespace A021434

/-- `A016214(n)+5*a(n-1)` -/
def P16087552233674810778.Spec : Prop :=
  ∀ n, P16087552233674810778.a n = A021434 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16087552233674810778.correct : P16087552233674810778.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021434] [A021434.P16087552233674810778.a, A021434.P4015057971242735832.a] [A016214, A016214.P5556812510382951738.a]

end A021434

/-! ## A021434.P11994764932279181456

`A016209(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A021434.P11994764932279181456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016209 n + 8 * a (n - 1)

end

end A021434.P11994764932279181456

namespace A021434

/-- `A016209(n)+8*a(n-1)` -/
def P11994764932279181456.Spec : Prop :=
  ∀ n, P11994764932279181456.a n = A021434 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11994764932279181456.correct : P11994764932279181456.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021434] [A021434.P11994764932279181456.a, A021434.P4015057971242735832.a] [A016209, A016209.P3978607685772921139.a]

end A021434

/-! ## A021434.P8648159953310932922

`2*A021044(n)-A021024(n)`
-/

namespace A021434.P8648159953310932922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021044 n - A021024 n

end

end A021434.P8648159953310932922

namespace A021434

/-- `2*A021044(n)-A021024(n)` -/
def P8648159953310932922.Spec : Prop :=
  ∀ n, P8648159953310932922.a n = A021434 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8648159953310932922.correct : P8648159953310932922.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021434, Nat.add_sub_cancel, A021434.P8648159953310932922.a, A021434.P4015057971242735832.a, A021024, A021024.P4854971225598141455.a, A021044, A021044.P7725288055420087983.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 95, -199, 120] [1, -11, 41, -61, 30] [1, -28, 323, -2002, 7271, -15784, 19909, -13290, 3600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 59, -94, 48] [1, -14, 68, -130, 75] [1, -28, 323, -2002, 7271, -15784, 19909, -13290, 3600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -11, 41, -61, 30] [1, -17, 95, -199, 120] [1, -28, 323, -2002, 7271, -15784, 19909, -13290, 3600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021434

/-! ## A021434.P17657408886981209256

`2*A021544(n)-A022452(n)`
-/

namespace A021434.P17657408886981209256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021544 n - A022452 n

end

end A021434.P17657408886981209256

namespace A021434

/-- `2*A021544(n)-A022452(n)` -/
def P17657408886981209256.Spec : Prop :=
  ∀ n, P17657408886981209256.a n = A021434 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17657408886981209256.correct : P17657408886981209256.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021434, Nat.add_sub_cancel, A021434.P17657408886981209256.a, A021434.P4015057971242735832.a, A021544, A021544.P1947391946574971869.a, A022452, A022452.P4602929851949619853.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 95, -199, 120] [1, -19, 119, -269, 168] [1, -36, 537, -4296, 19947, -54372, 83771, -65712, 20160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 151, -411, 280] [1, -15, 71, -129, 72] [1, -36, 537, -4296, 19947, -54372, 83771, -65712, 20160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -269, 168] [1, -17, 95, -199, 120] [1, -36, 537, -4296, 19947, -54372, 83771, -65712, 20160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021434

/-! ## A021434.P10904994183429250393

`A021344(n)+A028027(n)-A021374(n)`
-/

namespace A021434.P10904994183429250393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021344 n + (A028027 n - A021374 n)

end

end A021434.P10904994183429250393

namespace A021434

/-- `A021344(n)+A028027(n)-A021374(n)` -/
def P10904994183429250393.Spec : Prop :=
  ∀ n, P10904994183429250393.a n = A021434 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10904994183429250393.correct : P10904994183429250393.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021434, Nat.add_sub_cancel, A021434.P10904994183429250393.a, A021434.P4015057971242735832.a, A021344, A021344.P500651923286587914.a, A021374, A021374.P3500286924474961342.a, A028027, A028027.P5183383336306433763.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 95, -199, 120] [1, -13, 59, -107, 60] [1, -30, 375, -2544, 10191, -24486, 34073, -24780, 7200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 143, -436, 480] [1, -10, 32, -38, 15] [1, -30, 375, -2544, 10191, -24486, 34073, -24780, 7200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -164, 96] [1, -14, 68, -130, 75] [1, -30, 375, -2544, 10191, -24486, 34073, -24780, 7200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 59, -107, 60] [1, -17, 95, -199, 120] [1, -30, 375, -2544, 10191, -24486, 34073, -24780, 7200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021434

/-! ## A021434.P8887563140830149348

`2*A021474(n)-A021664(n)`
-/

namespace A021434.P8887563140830149348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021474 n - A021664 n

end

end A021434.P8887563140830149348

namespace A021434

/-- `2*A021474(n)-A021664(n)` -/
def P8887563140830149348.Spec : Prop :=
  ∀ n, P8887563140830149348.a n = A021434 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8887563140830149348.correct : P8887563140830149348.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021434, Nat.add_sub_cancel, A021434.P8887563140830149348.a, A021434.P4015057971242735832.a, A021474, A021474.P1153325411045422694.a, A021664, A021664.P5370980675407048310.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 95, -199, 120] [1, -20, 122, -268, 165] [1, -37, 557, -4441, 20411, -54943, 83647, -64995, 19800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 167, -409, 264] [1, -14, 68, -130, 75] [1, -37, 557, -4441, 20411, -54943, 83647, -64995, 19800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 122, -268, 165] [1, -17, 95, -199, 120] [1, -37, 557, -4441, 20411, -54943, 83647, -64995, 19800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021434

/-! ## A021434.P1386667789940477119

`A021154(n)+A025935(n)-A021664(n)`
-/

namespace A021434.P1386667789940477119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021154 n + (A025935 n - A021664 n)

end

end A021434.P1386667789940477119

namespace A021434

/-- `A021154(n)+A025935(n)-A021664(n)` -/
def P1386667789940477119.Spec : Prop :=
  ∀ n, P1386667789940477119.a n = A021434 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1386667789940477119.correct : P1386667789940477119.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021434, Nat.add_sub_cancel, A021434.P1386667789940477119.a, A021434.P4015057971242735832.a, A021154, A021154.P15016140758553112027.a, A021664, A021664.P5370980675407048310.a, A025935, A025935.P573524739943700715.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 95, -199, 120] [1, -19, 105, -197, 110] [1, -36, 523, -3986, 17335, -43760, 62253, -45530, 13200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 141, -371, 330] [1, -15, 67, -93, 40] [1, -36, 523, -3986, 17335, -43760, 62253, -45530, 13200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 167, -409, 264] [1, -13, 57, -95, 50] [1, -36, 523, -3986, 17335, -43760, 62253, -45530, 13200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 105, -197, 110] [1, -17, 95, -199, 120] [1, -36, 523, -3986, 17335, -43760, 62253, -45530, 13200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021434

/-!
# A021436: Decimal expansion of 1/432.

The programs for A021436, the canonical program `A021436.P7372230912301981606` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021436 has offset 0).

The definition of A021436 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021436.anchor (n : ℕ) : A021436 n = ((10 ^ (n + 1) / 432 % 10 : ℕ) : ℤ)` in `Proof.A021.A021436`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021436.P7372230912301981606

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=3, a(4)=1, a(5)=4, a(6)=8`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021436

/-- `a(n-3)` -/
def P7372230912301981606.Spec : Prop :=
  ∀ n, (P7372230912301981606.a n : ℤ) = A021436 n

theorem P7372230912301981606.correct : P7372230912301981606.Spec := by
  intro n
  simp only [A021436]

end A021436

/-!
# A021444: Decimal expansion of 1/440.

The programs for A021444, the canonical program `A021444.P9110247987521309681` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021444 has offset 0).

The definition of A021444 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021444.anchor (n : ℕ) : A021444 n = ((10 ^ (n + 1) / 440 % 10 : ℕ) : ℤ)` in `Proof.A021.A021444`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021444.P9110247987521309681

`a(n-2)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=2, a(4)=7`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021444

/-- `a(n-2)` -/
def P9110247987521309681.Spec : Prop :=
  ∀ n, (P9110247987521309681.a n : ℤ) = A021444 n

theorem P9110247987521309681.correct : P9110247987521309681.Spec := by
  intro n
  simp only [A021444]

end A021444

/-!
# A021448: Decimal expansion of 1/444.

The programs for A021448, the canonical program `A021448.P6157008774988354605` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021448 has offset 0).

The definition of A021448 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021448.anchor (n : ℕ) : A021448 n = ((10 ^ (n + 1) / 444 % 10 : ℕ) : ℤ)` in `Proof.A021.A021448`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021448.P6157008774988354605

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=2, a(4)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021448

/-- `a(n-3)` -/
def P6157008774988354605.Spec : Prop :=
  ∀ n, (P6157008774988354605.a n : ℤ) = A021448 n

theorem P6157008774988354605.correct : P6157008774988354605.Spec := by
  intro n
  simp only [A021448]

end A021448

/-!
# A021454: Expansion of 1/((1-x)(1-3x)(1-5x)(1-9x)).

The programs for A021454, the canonical program `A021454.P13458891443214044424` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021454 has offset 0).

The definition of A021454 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+104x^2-222x^3+135x^4))` (program `A021454.P13458891443214044424`, by `A021454.P13458891443214044424.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021454.P13458891443214044424

`ogf(1/(1-18x+104x^2-222x^3+135x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021454

/-- `ogf(1/(1-18x+104x^2-222x^3+135x^4))` -/
def P13458891443214044424.Spec : Prop :=
  ∀ n, P13458891443214044424.a n = A021454 n

theorem P13458891443214044424.correct : P13458891443214044424.Spec := by
  intro n
  simp only [A021454]

end A021454

/-! ## A021454.P7649168580883639555

`(3*9^(n+2)-2*5^(n+3)+8*3^(n+2)-1)/64`
-/

namespace A021454.P7649168580883639555
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 9 ^ (n + 2) : ℤ) - (2 * 5 ^ (n + 3) : ℤ) + (8 * 3 ^ (n + 2) : ℤ) - 1 : ℚ) / 64

end

end A021454.P7649168580883639555

namespace A021454

/-- `(3*9^(n+2)-2*5^(n+3)+8*3^(n+2)-1)/64` -/
def P7649168580883639555.Spec : Prop :=
  ∀ n, P7649168580883639555.a n = (A021454 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7649168580883639555.correct : P7649168580883639555.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021454, Nat.add_sub_cancel, A021454.P7649168580883639555.a, A021454.P13458891443214044424.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021454

/-! ## A021454.P11866134519438862415

`∑[A017897(n)]`
-/

namespace A021454.P11866134519438862415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017897 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021454.P11866134519438862415

namespace A021454

/-- `∑[A017897(n)]` -/
def P11866134519438862415.Spec : Prop :=
  ∀ n, P11866134519438862415.a n = A021454 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11866134519438862415.correct : P11866134519438862415.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021454, Nat.add_sub_cancel, A021454.P11866134519438862415.f1, A021454.P11866134519438862415.a, A021454.P13458891443214044424.a, A017897, A017897.P2525584108871972668.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 104, -222, 135] [1] [1, -18, 104, -222, 135] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 87, -135] [1] [1, -17, 87, -135] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021454

/-! ## A021454.P5462862700600569253

`A016234(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021454.P5462862700600569253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016234 n + 3 * a (n - 1)

end

end A021454.P5462862700600569253

namespace A021454

/-- `A016234(n)+3*a(n-1)` -/
def P5462862700600569253.Spec : Prop :=
  ∀ n, P5462862700600569253.a n = A021454 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5462862700600569253.correct : P5462862700600569253.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021454] [A021454.P5462862700600569253.a, A021454.P13458891443214044424.a] [A016234, A016234.P12440857085412846442.a]

end A021454

/-! ## A021454.P4335598733325512496

`A016209(n)+9*a(n-1)` with `a(0)=1`
-/

namespace A021454.P4335598733325512496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016209 n + 9 * a (n - 1)

end

end A021454.P4335598733325512496

namespace A021454

/-- `A016209(n)+9*a(n-1)` -/
def P4335598733325512496.Spec : Prop :=
  ∀ n, P4335598733325512496.a n = A021454 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4335598733325512496.correct : P4335598733325512496.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021454] [A021454.P4335598733325512496.a, A021454.P13458891443214044424.a] [A016209, A016209.P3978607685772921139.a]

end A021454

/-! ## A021454.P14382114550416085248

`2*A021594(n)-A022453(n)`
-/

namespace A021454.P14382114550416085248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021594 n - A022453 n

end

end A021454.P14382114550416085248

namespace A021454

/-- `2*A021594(n)-A022453(n)` -/
def P14382114550416085248.Spec : Prop :=
  ∀ n, P14382114550416085248.a n = A021454 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14382114550416085248.correct : P14382114550416085248.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021454, Nat.add_sub_cancel, A021454.P14382114550416085248.a, A021454.P13458891443214044424.a, A021594, A021594.P12796524301981661009.a, A022453, A022453.P16160188502226434084.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 104, -222, 135] [1, -20, 130, -300, 189] [1, -38, 594, -4942, 23684, -66162, 103806, -82458, 25515] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 164, -458, 315] [1, -16, 78, -144, 81] [1, -38, 594, -4942, 23684, -66162, 103806, -82458, 25515] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 130, -300, 189] [1, -18, 104, -222, 135] [1, -38, 594, -4942, 23684, -66162, 103806, -82458, 25515] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021454

/-!
# A021459: Decimal expansion of 1/455.

The programs for A021459, the canonical program `A021459.P16745886634847154653` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021459 has offset 0).

The definition of A021459 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021459.anchor (n : ℕ) : A021459 n = ((10 ^ (n + 1) / 455 % 10 : ℕ) : ℤ)` in `Proof.A021.A021459`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021459.P16745886634847154653

`9-a(n-3)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021459

/-- `9-a(n-3)` -/
def P16745886634847154653.Spec : Prop :=
  ∀ n, P16745886634847154653.a n = A021459 n

theorem P16745886634847154653.correct : P16745886634847154653.Spec := by
  intro n
  simp only [A021459]

end A021459

/-!
# A021464: Expansion of 1/((1-x)(1-3x)(1-5x)(1-10x)).

The programs for A021464, the canonical program `A021464.P15147923074116986162` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021464 has offset 0).

The definition of A021464 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+113x^2-245x^3+150x^4))` (program `A021464.P15147923074116986162`, by `A021464.P15147923074116986162.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021464.P15147923074116986162

`ogf(1/(1-19x+113x^2-245x^3+150x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021464

/-- `ogf(1/(1-19x+113x^2-245x^3+150x^4))` -/
def P15147923074116986162.Spec : Prop :=
  ∀ n, P15147923074116986162.a n = A021464 n

theorem P15147923074116986162.correct : P15147923074116986162.Spec := by
  intro n
  simp only [A021464]

end A021464

/-! ## A021464.P1889180395666986606

`∑[A017916(n)]`
-/

namespace A021464.P1889180395666986606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017916 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021464.P1889180395666986606

namespace A021464

/-- `∑[A017916(n)]` -/
def P1889180395666986606.Spec : Prop :=
  ∀ n, P1889180395666986606.a n = A021464 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1889180395666986606.correct : P1889180395666986606.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021464, Nat.add_sub_cancel, A021464.P1889180395666986606.f1, A021464.P1889180395666986606.a, A021464.P15147923074116986162.a, A017916, A017916.P17752855849960324387.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 113, -245, 150] [1] [1, -19, 113, -245, 150] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 95, -150] [1] [1, -18, 95, -150] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021464

/-! ## A021464.P6635081563674672341

`A016237(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021464.P6635081563674672341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016237 n + 3 * a (n - 1)

end

end A021464.P6635081563674672341

namespace A021464

/-- `A016237(n)+3*a(n-1)` -/
def P6635081563674672341.Spec : Prop :=
  ∀ n, P6635081563674672341.a n = A021464 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6635081563674672341.correct : P6635081563674672341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021464] [A021464.P6635081563674672341.a, A021464.P15147923074116986162.a] [A016237, A016237.P9737765176583576882.a]

end A021464

/-! ## A021464.P15804384456938094916

`2*A016215(n)-A016209(n)`
-/

namespace A021464.P15804384456938094916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016215 n - A016209 n

end

end A021464.P15804384456938094916

namespace A021464

/-- `2*A016215(n)-A016209(n)` -/
def P15804384456938094916.Spec : Prop :=
  ∀ n, P15804384456938094916.a n = A021464 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15804384456938094916.correct : P15804384456938094916.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021464, Nat.add_sub_cancel, A021464.P15804384456938094916.a, A021464.P15147923074116986162.a, A016209, A016209.P3978607685772921139.a, A016215, A016215.P9365550559352683158.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 113, -245, 150] [1] [1, -19, 113, -245, 150] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 43, -30] [1, -5] [1, -19, 113, -245, 150] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -9, 23, -15] [1, -10] [1, -19, 113, -245, 150] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021464

/-! ## A021464.P16942222428024867971

`(A025934(n)+A021144(n))/2`
-/

namespace A021464.P16942222428024867971
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025934 n + A021144 n : ℚ) / 2

end

end A021464.P16942222428024867971

namespace A021464

/-- `(A025934(n)+A021144(n))/2` -/
def P16942222428024867971.Spec : Prop :=
  ∀ n, P16942222428024867971.a n = (A021464 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16942222428024867971.correct : P16942222428024867971.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021464, Nat.add_sub_cancel, A021464.P16942222428024867971.a, A021464.P15147923074116986162.a, A021144, A021144.P1040866349038426301.a, A025934, A025934.P7806361068706034674.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -245, 150] [1, -18, 97, -180, 100] [1, -37, 552, -4302, 19041, -48705, 69950, -51500, 15000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 131, -340, 300] [1, -17, 81, -115, 50] [1, -37, 552, -4302, 19041, -48705, 69950, -51500, 15000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 97, -180, 100] [1, -19, 113, -245, 150] [1, -37, 552, -4302, 19041, -48705, 69950, -51500, 15000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021464

/-! ## A021464.P3975924397678662679

`A021604(n)+A021604(n)-A022454(n)`
-/

namespace A021464.P3975924397678662679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021604 n + (A021604 n - A022454 n)

end

end A021464.P3975924397678662679

namespace A021464

/-- `A021604(n)+A021604(n)-A022454(n)` -/
def P3975924397678662679.Spec : Prop :=
  ∀ n, P3975924397678662679.a n = A021464 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3975924397678662679.correct : P3975924397678662679.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021464, Nat.add_sub_cancel, A021464.P3975924397678662679.a, A021464.P15147923074116986162.a, A021604, A021604.P1159854803239867497.a, A022454, A022454.P6786139235651833868.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -245, 150] [1, -21, 141, -331, 210] [1, -40, 653, -5628, 27727, -79088, 125975, -101100, 31500] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 177, -505, 350] [1, -17, 85, -159, 90] [1, -40, 653, -5628, 27727, -79088, 125975, -101100, 31500] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 141, -331, 210] [1, -19, 113, -245, 150] [1, -40, 653, -5628, 27727, -79088, 125975, -101100, 31500] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021464

/-! ## A021464.P8715131796226040663

`2*A021604(n)-A022454(n)`
-/

namespace A021464.P8715131796226040663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021604 n - A022454 n

end

end A021464.P8715131796226040663

namespace A021464

/-- `2*A021604(n)-A022454(n)` -/
def P8715131796226040663.Spec : Prop :=
  ∀ n, P8715131796226040663.a n = A021464 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8715131796226040663.correct : P8715131796226040663.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021464, Nat.add_sub_cancel, A021464.P8715131796226040663.a, A021464.P15147923074116986162.a, A021604, A021604.P1159854803239867497.a, A022454, A022454.P6786139235651833868.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -245, 150] [1, -21, 141, -331, 210] [1, -40, 653, -5628, 27727, -79088, 125975, -101100, 31500] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 177, -505, 350] [1, -17, 85, -159, 90] [1, -40, 653, -5628, 27727, -79088, 125975, -101100, 31500] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 141, -331, 210] [1, -19, 113, -245, 150] [1, -40, 653, -5628, 27727, -79088, 125975, -101100, 31500] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021464

/-! ## A021464.P1561303699607814798

`(A016237(n+1)-A016215(n+1))/2`
-/

namespace A021464.P1561303699607814798
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016237 (n + 1) - A016215 (n + 1) : ℚ) / 2

end

end A021464.P1561303699607814798

namespace A021464

/-- `(A016237(n+1)-A016215(n+1))/2` -/
def P1561303699607814798.Spec : Prop :=
  ∀ n, P1561303699607814798.a n = (A021464 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P1561303699607814798.correct : P1561303699607814798.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021464, Nat.add_sub_cancel, A021464.P1561303699607814798.a, A021464.P15147923074116986162.a, A016215, A016215.P9365550559352683158.a, A016237, A016237.P9737765176583576882.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 113, -245, 150] [1] [1, -19, 113, -245, 150] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -16, 65, -50] [1, -3] [1, -19, 113, -245, 150] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -14, 43, -30] [1, -5] [1, -19, 113, -245, 150] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021464

/-!
# A021466: Decimal expansion of 1/462.

The programs for A021466, the canonical program `A021466.P16567478159043571720` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021466 has offset 0).

The definition of A021466 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021466.anchor (n : ℕ) : A021466 n = ((10 ^ (n + 1) / 462 % 10 : ℕ) : ℤ)` in `Proof.A021.A021466`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021466.P14431406729233915954

`ogf((2x^2-x^3+5x^4)/(1-x+x^3-x^4))`
-/

namespace A021466.P14431406729233915954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, -1, 5] [1, -1, 0, 1, -1] n

end

end A021466.P14431406729233915954

namespace A021466

/-- `ogf((2x^2-x^3+5x^4)/(1-x+x^3-x^4))` -/
def P14431406729233915954.Spec : Prop :=
  ∀ n, P14431406729233915954.a n = A021466 n

/-- Found by the tactic `generating_function`. -/
theorem P14431406729233915954.correct : P14431406729233915954.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021466, Nat.add_sub_cancel, A021466.P14431406729233915954.a, A021466.P16567478159043571720.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021466

/-! ## A021466.P16567478159043571720

`a(n-1)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=1, a(4)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021466

/-- `a(n-1)-a(n-3)+a(n-4)` -/
def P16567478159043571720.Spec : Prop :=
  ∀ n, P16567478159043571720.a n = A021466 n

theorem P16567478159043571720.correct : P16567478159043571720.Spec := by
  intro n
  simp only [A021466]

end A021466

/-!
# A021472: Decimal expansion of 1/468.

The programs for A021472, the canonical program `A021472.P8450442023294996895` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021472 has offset 0).

The definition of A021472 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021472.anchor (n : ℕ) : A021472 n = ((10 ^ (n + 1) / 468 % 10 : ℕ) : ℤ)` in `Proof.A021.A021472`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021472.P8450442023294996895

`8-a(n-3)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=1, a(4)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021472

/-- `8-a(n-3)` -/
def P8450442023294996895.Spec : Prop :=
  ∀ n, P8450442023294996895.a n = A021472 n

theorem P8450442023294996895.correct : P8450442023294996895.Spec := by
  intro n
  simp only [A021472]

end A021472

/-!
# A021474: Expansion of 1/((1-x)(1-3x)(1-5x)(1-11x)).

The programs for A021474, the canonical program `A021474.P1153325411045422694` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021474 has offset 0).

The definition of A021474 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+122x^2-268x^3+165x^4))` (program `A021474.P1153325411045422694`, by `A021474.P1153325411045422694.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021474.P1153325411045422694

`ogf(1/(1-20x+122x^2-268x^3+165x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021474

/-- `ogf(1/(1-20x+122x^2-268x^3+165x^4))` -/
def P1153325411045422694.Spec : Prop :=
  ∀ n, P1153325411045422694.a n = A021474 n

theorem P1153325411045422694.correct : P1153325411045422694.Spec := by
  intro n
  simp only [A021474]

end A021474

/-! ## A021474.P10247681984688898676

`(11^(n+3)-10*5^(n+3)+15*3^(n+3)-6)/480`
-/

namespace A021474.P10247681984688898676
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 3) : ℤ) - (10 * 5 ^ (n + 3) : ℤ) + (15 * 3 ^ (n + 3) : ℤ) - 6 : ℚ) / 480

end

end A021474.P10247681984688898676

namespace A021474

/-- `(11^(n+3)-10*5^(n+3)+15*3^(n+3)-6)/480` -/
def P10247681984688898676.Spec : Prop :=
  ∀ n, P10247681984688898676.a n = (A021474 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10247681984688898676.correct : P10247681984688898676.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021474, Nat.add_sub_cancel, A021474.P10247681984688898676.a, A021474.P1153325411045422694.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021474

/-! ## A021474.P10866357241132435523

`∑[A017917(n)]`
-/

namespace A021474.P10866357241132435523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017917 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021474.P10866357241132435523

namespace A021474

/-- `∑[A017917(n)]` -/
def P10866357241132435523.Spec : Prop :=
  ∀ n, P10866357241132435523.a n = A021474 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10866357241132435523.correct : P10866357241132435523.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021474, Nat.add_sub_cancel, A021474.P10866357241132435523.f1, A021474.P10866357241132435523.a, A021474.P1153325411045422694.a, A017917, A017917.P964929443226726715.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 122, -268, 165] [1] [1, -20, 122, -268, 165] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 103, -165] [1] [1, -19, 103, -165] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021474

/-! ## A021474.P2148456092073822763

`A016238(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021474.P2148456092073822763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016238 n + 3 * a (n - 1)

end

end A021474.P2148456092073822763

namespace A021474

/-- `A016238(n)+3*a(n-1)` -/
def P2148456092073822763.Spec : Prop :=
  ∀ n, P2148456092073822763.a n = A021474 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2148456092073822763.correct : P2148456092073822763.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021474] [A021474.P2148456092073822763.a, A021474.P1153325411045422694.a] [A016238, A016238.P9793363074613163596.a]

end A021474

/-! ## A021474.P6983374463146099143

`∑[A016146(n)+5*a(n-1)]` with `a(0)=1`
-/

namespace A021474.P6983374463146099143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A016146 n + 5 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021474.P6983374463146099143

namespace A021474

/-- `∑[A016146(n)+5*a(n-1)]` -/
def P6983374463146099143.Spec : Prop :=
  ∀ n, P6983374463146099143.a n = A021474 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6983374463146099143.correct : P6983374463146099143.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021474] [A021474.P6983374463146099143.f1, A021474.P6983374463146099143.a, A021474.P1153325411045422694.a] [A016146, A016146.P3732498993138726248.a]

end A021474

/-! ## A021474.P12247472981721526036

`2*A021614(n)-A022455(n)`
-/

namespace A021474.P12247472981721526036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021614 n - A022455 n

end

end A021474.P12247472981721526036

namespace A021474

/-- `2*A021614(n)-A022455(n)` -/
def P12247472981721526036.Spec : Prop :=
  ∀ n, P12247472981721526036.a n = A021474 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12247472981721526036.correct : P12247472981721526036.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021474, Nat.add_sub_cancel, A021474.P12247472981721526036.a, A021474.P1153325411045422694.a, A021614, A021614.P2490740901977754450.a, A022455, A022455.P11848920243247946223.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 122, -268, 165] [1, -22, 152, -362, 231] [1, -42, 714, -6354, 32076, -93150, 150278, -121638, 38115] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 190, -552, 385] [1, -18, 92, -174, 99] [1, -42, 714, -6354, 32076, -93150, 150278, -121638, 38115] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 152, -362, 231] [1, -20, 122, -268, 165] [1, -42, 714, -6354, 32076, -93150, 150278, -121638, 38115] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021474

/-!
# A021479: Decimal expansion of 1/475.

The programs for A021479, the canonical program `A021479.P978030710406224319` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021479 has offset 0).

The definition of A021479 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021479.anchor (n : ℕ) : A021479 n = ((10 ^ (n + 1) / 475 % 10 : ℕ) : ℤ)` in `Proof.A021.A021479`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021479.P978030710406224319

`ogf((2x^2-x^3-x^4+5x^5-3x^6+4x^7-3x^8-2x^9+4x^10+4x^11)/(1-x+x^9-x^10))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021479

/-- `ogf((2x^2-x^3-x^4+5x^5-3x^6+4x^7-3x^8-2x^9+4x^10+4x^11)/(1-x+x^9-x^10))` -/
def P978030710406224319.Spec : Prop :=
  ∀ n, P978030710406224319.a n = A021479 n

theorem P978030710406224319.correct : P978030710406224319.Spec := by
  intro n
  simp only [A021479]

end A021479

/-!
# A021482: Decimal expansion of 1/478.

The programs for A021482, the canonical program `A021482.P15172944435135842843` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021482 has offset 0).

The definition of A021482 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021482.anchor (n : ℕ) : A021482 n = ((10 ^ (n + 1) / 478 % 10 : ℕ) : ℤ)` in `Proof.A021.A021482`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021482.P15172944435135842843

`a(n-7)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=0, a(4)=9, a(5)=2, a(6)=0, a(7)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021482

/-- `a(n-7)` -/
def P15172944435135842843.Spec : Prop :=
  ∀ n, (P15172944435135842843.a n : ℤ) = A021482 n

theorem P15172944435135842843.correct : P15172944435135842843.Spec := by
  intro n
  simp only [A021482]

end A021482

/-!
# A021484: Expansion of 1/((1-x)*(1-3*x)*(1-5*x)*(1-12*x)).

The programs for A021484, the canonical program `A021484.P16377536325579660163` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021484 has offset 0).

The definition of A021484 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+131x^2-291x^3+180x^4))` (program `A021484.P16377536325579660163`, by `A021484.P16377536325579660163.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021484.P16377536325579660163

`ogf(1/(1-21x+131x^2-291x^3+180x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021484

/-- `ogf(1/(1-21x+131x^2-291x^3+180x^4))` -/
def P16377536325579660163.Spec : Prop :=
  ∀ n, P16377536325579660163.a n = A021484 n

theorem P16377536325579660163.correct : P16377536325579660163.Spec := by
  intro n
  simp only [A021484]

end A021484

/-! ## A021484.P13156263562719336084

`∑[A017918(n)]`
-/

namespace A021484.P13156263562719336084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021484.P13156263562719336084

namespace A021484

/-- `∑[A017918(n)]` -/
def P13156263562719336084.Spec : Prop :=
  ∀ n, P13156263562719336084.a n = A021484 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13156263562719336084.correct : P13156263562719336084.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021484, Nat.add_sub_cancel, A021484.P13156263562719336084.f1, A021484.P13156263562719336084.a, A021484.P16377536325579660163.a, A017918, A017918.P5913994207407769961.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 131, -291, 180] [1] [1, -21, 131, -291, 180] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 111, -180] [1] [1, -20, 111, -180] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021484

/-! ## A021484.P8745683864508064683

`A016239(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A021484.P8745683864508064683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016239 n + 3 * a (n - 1)

end

end A021484.P8745683864508064683

namespace A021484

/-- `A016239(n)+3*a(n-1)` -/
def P8745683864508064683.Spec : Prop :=
  ∀ n, P8745683864508064683.a n = A021484 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8745683864508064683.correct : P8745683864508064683.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021484] [A021484.P8745683864508064683.a, A021484.P16377536325579660163.a] [A016239, A016239.P12542780581874675155.a]

end A021484

/-! ## A021484.P1559059113849298665

`A016217(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A021484.P1559059113849298665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016217 n + 5 * a (n - 1)

end

end A021484.P1559059113849298665

namespace A021484

/-- `A016217(n)+5*a(n-1)` -/
def P1559059113849298665.Spec : Prop :=
  ∀ n, P1559059113849298665.a n = A021484 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1559059113849298665.correct : P1559059113849298665.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021484] [A021484.P1559059113849298665.a, A021484.P16377536325579660163.a] [A016217, A016217.P16398442337173217841.a]

end A021484

/-! ## A021484.P18036724905558004535

`A016209(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A021484.P18036724905558004535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016209 n + 12 * a (n - 1)

end

end A021484.P18036724905558004535

namespace A021484

/-- `A016209(n)+12*a(n-1)` -/
def P18036724905558004535.Spec : Prop :=
  ∀ n, P18036724905558004535.a n = A021484 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18036724905558004535.correct : P18036724905558004535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021484] [A021484.P18036724905558004535.a, A021484.P16377536325579660163.a] [A016209, A016209.P3978607685772921139.a]

end A021484

/-! ## A021484.P13643493094318402673

`A017918(or(n, char[1]))+a(n-1)` with `a(0)=1`
-/

namespace A021484.P13643493094318402673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017918 (Nat.lor n (if ∃ j, f1 j = n then 1 else 0)) + a (n - 1)

end

end A021484.P13643493094318402673

namespace A021484

/-- `A017918(or(n, char[1]))+a(n-1)` -/
def P13643493094318402673.Spec : Prop :=
  ∀ n, P13643493094318402673.a n = A021484 n

end A021484

/-! ## A021484.P7070960259148872256

`A017918(n%(n+1))+a(n-1)` with `a(0)=1`
-/

namespace A021484.P7070960259148872256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017918 (n % (n + 1)) + a (n - 1)

end

end A021484.P7070960259148872256

namespace A021484

/-- `A017918(n%(n+1))+a(n-1)` -/
def P7070960259148872256.Spec : Prop :=
  ∀ n, P7070960259148872256.a n = A021484 n

end A021484

/-! ## A021484.P7620632981576121829

`A017918(gcd(n, 2*n))+a(n-1)` with `a(0)=1`
-/

namespace A021484.P7620632981576121829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017918 (Nat.gcd n (2 * n)) + a (n - 1)

end

end A021484.P7620632981576121829

namespace A021484

/-- `A017918(gcd(n, 2*n))+a(n-1)` -/
def P7620632981576121829.Spec : Prop :=
  ∀ n, P7620632981576121829.a n = A021484 n

end A021484

/-! ## A021484.P12133313715809204560

`(A021794(n)+A021404(n))/2`
-/

namespace A021484.P12133313715809204560
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021794 n + A021404 n : ℚ) / 2

end

end A021484.P12133313715809204560

namespace A021484

/-- `(A021794(n)+A021404(n))/2` -/
def P12133313715809204560.Spec : Prop :=
  ∀ n, P12133313715809204560.a n = (A021484 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12133313715809204560.correct : P12133313715809204560.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021484, Nat.add_sub_cancel, A021484.P12133313715809204560.a, A021484.P16377536325579660163.a, A021404, A021404.P3032887642216013212.a, A021794, A021794.P8477416988508594353.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 131, -291, 180] [1, -20, 115, -240, 144] [1, -41, 666, -5566, 26249, -71529, 109404, -85104, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 149, -368, 240] [1, -19, 99, -189, 108] [1, -41, 666, -5566, 26249, -71529, 109404, -85104, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 115, -240, 144] [1, -21, 131, -291, 180] [1, -41, 666, -5566, 26249, -71529, 109404, -85104, 25920] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021484

/-! ## A021484.P12436147470277637232

`(A025936(n)+A021164(n))/2`
-/

namespace A021484.P12436147470277637232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025936 n + A021164 n : ℚ) / 2

end

end A021484.P12436147470277637232

namespace A021484

/-- `(A025936(n)+A021164(n))/2` -/
def P12436147470277637232.Spec : Prop :=
  ∀ n, P12436147470277637232.a n = (A021484 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12436147470277637232.correct : P12436147470277637232.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021484, Nat.add_sub_cancel, A021484.P12436147470277637232.a, A021484.P16377536325579660163.a, A021164, A021164.P11643823099446317434.a, A025936, A025936.P16454778568757350075.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 131, -291, 180] [1, -20, 113, -214, 120] [1, -41, 664, -5498, 25417, -67037, 98334, -73440, 21600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 151, -402, 360] [1, -19, 95, -137, 60] [1, -41, 664, -5498, 25417, -67037, 98334, -73440, 21600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 113, -214, 120] [1, -21, 131, -291, 180] [1, -41, 664, -5498, 25417, -67037, 98334, -73440, 21600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021484

/-!
# A021485: Decimal expansion of 1/481.

The programs for A021485, the canonical program `A021485.P11290872009575663822` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021485 has offset 0).

The definition of A021485 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021485.anchor (n : ℕ) : A021485 n = ((10 ^ (n + 1) / 481 % 10 : ℕ) : ℤ)` in `Proof.A021.A021485`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021485.P15668060645254028594

`ogf((2x^2-2x^3+9x^4)/(1-x+x^2-x^3+x^4-x^5))`
-/

namespace A021485.P15668060645254028594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, -2, 9] [1, -1, 1, -1, 1, -1] n

end

end A021485.P15668060645254028594

namespace A021485

/-- `ogf((2x^2-2x^3+9x^4)/(1-x+x^2-x^3+x^4-x^5))` -/
def P15668060645254028594.Spec : Prop :=
  ∀ n, P15668060645254028594.a n = A021485 n

/-- Found by the tactic `generating_function`. -/
theorem P15668060645254028594.correct : P15668060645254028594.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021485, Nat.add_sub_cancel, A021485.P15668060645254028594.a, A021485.P11290872009575663822.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021485

/-! ## A021485.P11290872009575663822

`a(n-1)-a(n-2)+a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=0, a(4)=7`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021485

/-- `a(n-1)-a(n-2)+a(n-3)-a(n-4)+a(n-5)` -/
def P11290872009575663822.Spec : Prop :=
  ∀ n, P11290872009575663822.a n = A021485 n

theorem P11290872009575663822.correct : P11290872009575663822.Spec := by
  intro n
  simp only [A021485]

end A021485

/-!
# A021488: Decimal expansion of 1/484.

The programs for A021488, the canonical program `A021488.P13725636520657301767` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021488 has offset 0).

The definition of A021488 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021488.anchor (n : ℕ) : A021488 n = ((10 ^ (n + 1) / 484 % 10 : ℕ) : ℤ)` in `Proof.A021.A021488`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021488.P13725636520657301767

`ogf((2x^2-2x^3+6x^4-5x^6+4x^8+2x^9-7x^10+2x^11+2x^12+5x^13)/(1-x+x^11-x^12))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021488

/-- `ogf((2x^2-2x^3+6x^4-5x^6+4x^8+2x^9-7x^10+2x^11+2x^12+5x^13)/(1-x+x^11-x^12))` -/
def P13725636520657301767.Spec : Prop :=
  ∀ n, P13725636520657301767.a n = A021488 n

theorem P13725636520657301767.correct : P13725636520657301767.Spec := by
  intro n
  simp only [A021488]

end A021488

/-!
# A021494: Expansion of 1/((1-x)(1-3x)(1-6x)(1-7x)).

The programs for A021494, the canonical program `A021494.P11943266353281723206` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021494 has offset 0).

The definition of A021494 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+97x^2-207x^3+126x^4))` (program `A021494.P11943266353281723206`, by `A021494.P11943266353281723206.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021494.P11943266353281723206

`ogf(1/(1-17x+97x^2-207x^3+126x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021494

/-- `ogf(1/(1-17x+97x^2-207x^3+126x^4))` -/
def P11943266353281723206.Spec : Prop :=
  ∀ n, P11943266353281723206.a n = A021494 n

theorem P11943266353281723206.correct : P11943266353281723206.Spec := by
  intro n
  simp only [A021494]

end A021494

/-! ## A021494.P1676618742672963756

`(5*7^(n+3)-8*6^(n+3)+5*3^(n+3)-2)/120`
-/

namespace A021494.P1676618742672963756
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 7 ^ (n + 3) : ℤ) - (8 * 6 ^ (n + 3) : ℤ) + (5 * 3 ^ (n + 3) : ℤ) - 2 : ℚ) / 120

end

end A021494.P1676618742672963756

namespace A021494

/-- `(5*7^(n+3)-8*6^(n+3)+5*3^(n+3)-2)/120` -/
def P1676618742672963756.Spec : Prop :=
  ∀ n, P1676618742672963756.a n = (A021494 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1676618742672963756.correct : P1676618742672963756.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021494, Nat.add_sub_cancel, A021494.P1676618742672963756.a, A021494.P11943266353281723206.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021494

/-! ## A021494.P7823736241759113314

`∑[A017931(n)]`
-/

namespace A021494.P7823736241759113314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017931 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021494.P7823736241759113314

namespace A021494

/-- `∑[A017931(n)]` -/
def P7823736241759113314.Spec : Prop :=
  ∀ n, P7823736241759113314.a n = A021494 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7823736241759113314.correct : P7823736241759113314.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021494, Nat.add_sub_cancel, A021494.P7823736241759113314.f1, A021494.P7823736241759113314.a, A021494.P11943266353281723206.a, A017931, A017931.P12225333675931654244.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 97, -207, 126] [1] [1, -17, 97, -207, 126] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 81, -126] [1] [1, -16, 81, -126] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021494

/-! ## A021494.P2203359953515586384

`2*A021424(n)-A021414(n)`
-/

namespace A021494.P2203359953515586384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021424 n - A021414 n

end

end A021494.P2203359953515586384

namespace A021494

/-- `2*A021424(n)-A021414(n)` -/
def P2203359953515586384.Spec : Prop :=
  ∀ n, P2203359953515586384.a n = A021494 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2203359953515586384.correct : P2203359953515586384.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021494, Nat.add_sub_cancel, A021494.P2203359953515586384.a, A021494.P11943266353281723206.a, A021414, A021414.P12530873902836268994.a, A021424, A021424.P102650957123181650.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 97, -207, 126] [1, -15, 77, -153, 90] [1, -32, 429, -3124, 13391, -34200, 50103, -37908, 11340] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 86, -176, 105] [1, -16, 87, -180, 108] [1, -32, 429, -3124, 13391, -34200, 50103, -37908, 11340] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 77, -153, 90] [1, -17, 97, -207, 126] [1, -32, 429, -3124, 13391, -34200, 50103, -37908, 11340] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021494

/-! ## A021494.P9430806374382228949

`A016212(n+1)-A016211(n+1)`
-/

namespace A021494.P9430806374382228949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016212 (n + 1) - A016211 (n + 1)

end

end A021494.P9430806374382228949

namespace A021494

/-- `A016212(n+1)-A016211(n+1)` -/
def P9430806374382228949.Spec : Prop :=
  ∀ n, P9430806374382228949.a n = A021494 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9430806374382228949.correct : P9430806374382228949.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021494, Nat.add_sub_cancel, A021494.P9430806374382228949.a, A021494.P11943266353281723206.a, A016211, A016211.P5068018464670714855.a, A016212, A016212.P2905293140480455599.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 97, -207, 126] [1] [1, -17, 97, -207, 126] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -11, 31, -21] [1, -6] [1, -17, 97, -207, 126] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 27, -18] [1, -7] [1, -17, 97, -207, 126] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021494

/-! ## A021494.P5950727159212932954

`2*A021503(n)-A021544(n)`
-/

namespace A021494.P5950727159212932954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021503 n - A021544 n

end

end A021494.P5950727159212932954

namespace A021494

/-- `2*A021503(n)-A021544(n)` -/
def P5950727159212932954.Spec : Prop :=
  ∀ n, P5950727159212932954.a n = A021494 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5950727159212932954.correct : P5950727159212932954.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021494, Nat.add_sub_cancel, A021494.P5950727159212932954.a, A021494.P11943266353281723206.a, A021503, A021503.P17777882166042042487.a, A021544, A021544.P1947391946574971869.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 97, -207, 126] [1, -18, 107, -234, 144] [1, -35, 510, -4006, 18353, -49563, 75888, -59292, 18144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -269, 168] [1, -16, 87, -180, 108] [1, -35, 510, -4006, 18353, -49563, 75888, -59292, 18144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 107, -234, 144] [1, -17, 97, -207, 126] [1, -35, 510, -4006, 18353, -49563, 75888, -59292, 18144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021494

/-! ## A021494.P1752380965698693690

`2*A021824(n)-A028039(n)`
-/

namespace A021494.P1752380965698693690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021824 n - A028039 n

end

end A021494.P1752380965698693690

namespace A021494

/-- `2*A021824(n)-A028039(n)` -/
def P1752380965698693690.Spec : Prop :=
  ∀ n, P1752380965698693690.a n = A021494 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1752380965698693690.correct : P1752380965698693690.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021494, Nat.add_sub_cancel, A021494.P1752380965698693690.a, A021494.P11943266353281723206.a, A021824, A021824.P16481986653914597002.a, A028039, A028039.P11649914112226270183.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 97, -207, 126] [1, -20, 133, -330, 216] [1, -37, 570, -4738, 22993, -65733, 106020, -86292, 27216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 187, -633, 756] [1, -14, 61, -84, 36] [1, -37, 570, -4738, 22993, -65733, 106020, -86292, 27216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 133, -330, 216] [1, -17, 97, -207, 126] [1, -37, 570, -4738, 22993, -65733, 106020, -86292, 27216] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021494

/-!
# A021496: Decimal expansion of 1/492.

The programs for A021496, the canonical program `A021496.P12985417915601624047` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021496 has offset 0).

The definition of A021496 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021496.anchor (n : ℕ) : A021496 n = ((10 ^ (n + 1) / 492 % 10 : ℕ) : ℤ)` in `Proof.A021.A021496`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021496.P12985417915601624047

`a(n-5)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=0, a(4)=3, a(5)=2, a(6)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021496

/-- `a(n-5)` -/
def P12985417915601624047.Spec : Prop :=
  ∀ n, (P12985417915601624047.a n : ℤ) = A021496 n

theorem P12985417915601624047.correct : P12985417915601624047.Spec := by
  intro n
  simp only [A021496]

end A021496

/-!
# A021498: Decimal expansion of 1/494.

The programs for A021498, the canonical program `A021498.P4501955409773343724` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021498 has offset 0).

The definition of A021498 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021498.anchor (n : ℕ) : A021498 n = ((10 ^ (n + 1) / 494 % 10 : ℕ) : ℤ)` in `Proof.A021.A021498`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021498.P4501955409773343724

`ogf((2x^2-2x^3+2x^4+2x^5-2x^6+7x^7-8x^8+3x^9+5x^10)/(1-x+x^9-x^10))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021498

/-- `ogf((2x^2-2x^3+2x^4+2x^5-2x^6+7x^7-8x^8+3x^9+5x^10)/(1-x+x^9-x^10))` -/
def P4501955409773343724.Spec : Prop :=
  ∀ n, P4501955409773343724.a n = A021498 n

theorem P4501955409773343724.correct : P4501955409773343724.Spec := by
  intro n
  simp only [A021498]

end A021498

/-!
# A021499: Decimal expansion of 1/495.

The programs for A021499, the canonical program `A021499.P10174911172368032323` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021499 has offset 0).

The definition of A021499 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021499.anchor (n : ℕ) : A021499 n = ((10 ^ (n + 1) / 495 % 10 : ℕ) : ℤ)` in `Proof.A021.A021499`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021499.P10174911172368032323

`ogf(2x^2/(1-x^2))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021499

/-- `ogf(2x^2/(1-x^2))` -/
def P10174911172368032323.Spec : Prop :=
  ∀ n, P10174911172368032323.a n = A021499 n

theorem P10174911172368032323.correct : P10174911172368032323.Spec := by
  intro n
  simp only [A021499]

end A021499

